module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppm of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmmppmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (44869645311) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-23270584663) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-16835285477) 100000000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 4, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .line ⟨0, 6, 9, .quad (3, 7, 8, 4), 4, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨6, 0, 1, 3, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 3, 8, 9⟩ ((6, 8, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (410373) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (189421607373) 200000000000))),
    (.floor (0, 3, 8) true, ((mkRat (488358209683) 1000000000000))),
    (.floor (0, 4, 7) false, ((mkRat (127621758179) 200000000000))),
    (.cost (0, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 9) false, ((mkRat (16835285477) 100000000000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (10940837993) 50000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15468474559) 15625000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (66521404349) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (59332811023) 62500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (60785937631) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (93999396997) 125000000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (383371778687) 500000000000))),
    (.cap (0, 8, 9) true .box, ((mkRat (92706262827) 200000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (26360338397) 40000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (24719772363) 40000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (33609508979) 50000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (80752424081) 125000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (257743011129) 500000000000)))], #[⟨.relation (.fan (0, 4, 8) 9), [29, 22, 10], ⟨areaIndex (0, 4, 9), false, ((mkRat (94999) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 8, 9⟩), [6, 9, 7, 8, 31], ⟨areaIndex (0, 4, 6), true, ((mkRat (173017) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [14, 3, 16, 2, 34], ⟨areaIndex (0, 3, 7), true, ((mkRat (71951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [17, 39, 19, 3, 27], ⟨areaIndex (3, 4, 7), true, ((mkRat (67537) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [40, 7, 21, 3, 28], ⟨areaIndex (3, 4, 9), true, ((mkRat (56973) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [41, 6, 22, 3, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (219949) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [41, 6, 22, 3, 35], ⟨areaIndex (0, 4, 9), true, ((mkRat (258753) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [35, 37, 22, 3, 6], ⟨areaIndex (3, 4, 9), false, ((mkRat (226807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [21, 6, 22, 5, 37], ⟨areaIndex (4, 7, 8), true, ((mkRat (326019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 3, 6, 7, 8⟩), [40, 20, 15, 45, 35], ⟨areaIndex (4, 6, 7), true, ((mkRat (26317) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [19, 6, 45, 4, 35], ⟨areaIndex (0, 7, 8), true, ((mkRat (346361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [45, 10, 22, 47, 29], ⟨areaIndex (7, 8, 9), true, ((mkRat (10237) 62500))⟩⟩,
    ⟨.relation (.six 0 3 1 4 6 7), [11, 39, 46, 0, 13, 3, 33], ⟨areaIndex (0, 3, 6), true, ((mkRat (58521) 250000))⟩⟩,
    ⟨.relation (.six 3 7 0 4 8 9), [22, 39, 10, 40, 43, 19, 29], ⟨areaIndex (3, 7, 9), true, ((mkRat (9991) 100000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [39, 22, 19, 43, 4, 21, 44], ⟨areaIndex (0, 7, 8), true, ((mkRat (365351) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 46, 3, 13, 1, 18, 32], ⟨areaIndex (0, 6, 7), true, ((mkRat (53083) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 48, 6, 50, 4, 21, 35], ⟨areaIndex (0, 7, 9), true, ((mkRat (417763) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [35, 25, 6], ⟨areaIndex (0, 3, 8), false, ((mkRat (471001) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [42, 3, 29], ⟨areaIndex (0, 3, 8), true, ((mkRat (63501) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [41, 3, 37], ⟨areaIndex (0, 3, 9), true, ((mkRat (340529) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [36, 28, 6], ⟨areaIndex (0, 7, 8), false, ((mkRat (397031) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [22, 29, 43], ⟨areaIndex (0, 8, 9), false, ((mkRat (400243) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [46, 11, 13], ⟨areaIndex (1, 4, 7), true, ((mkRat (72817) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [21, 22, 48], ⟨areaIndex (4, 7, 8), true, ((mkRat (10931) 31250))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 6, 3, 7, 8) true)) ⟨areaIndex (4, 6, 8), areaIndex (4, 7, 8), areaIndex (4, 6, 7), (mkRat (1023) 1000)⟩, [20, 36], ⟨areaIndex (4, 6, 7), true, ((mkRat (34603) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [25, 15, 38, 49, 53, 50, 21], ⟨areaIndex (6, 7, 9), true, ((mkRat (31179) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [29, 22, 10, 43, 3, 35], ⟨areaIndex (3, 4, 9), false, ((mkRat (41863) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [29, 22, 10, 43, 39, 40, 19], ⟨areaIndex (3, 7, 9), true, ((mkRat (22981) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [29, 22, 10, 43, 55, 42], ⟨areaIndex (3, 8, 9), true, ((mkRat (12087) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [29, 22, 10, 43, 51, 60], ⟨areaIndex (7, 8, 9), true, ((mkRat (2187) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 1, 4, true⟩, [30, 62, 9, 52, 1, 59, 12], ⟨areaIndex (1, 4, 6), true, ((mkRat (14631) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 0, 4, true⟩, [58, 23, 9, 8, 6, 43], ⟨areaIndex (0, 4, 6), true, ((mkRat (11069) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [33, 61, 13, 67, 0, 3, 39], ⟨areaIndex (0, 3, 6), true, ((mkRat (64891) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 7, true⟩, [36, 66, 22, 21, 28, 57], ⟨areaIndex (0, 7, 9), false, ((mkRat (152981) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [61, 67, 13], ⟨areaIndex (1, 4, 7), true, ((mkRat (17423) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 65, 22], ⟨areaIndex (3, 4, 8), true, ((mkRat (224343) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [21, 22, 66], ⟨areaIndex (4, 7, 8), true, ((mkRat (1128) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [14, 3, 40, 2, 34], ⟨areaIndex (0, 3, 7), true, ((mkRat (149723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [72, 74, 19, 3, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (82409) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [35, 28, 73, 3, 6], ⟨areaIndex (3, 4, 7), false, ((mkRat (41273) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [75, 43, 21, 3, 28], ⟨areaIndex (3, 4, 9), true, ((mkRat (67207) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [77, 6, 22, 3, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (477279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [77, 6, 22, 3, 35], ⟨areaIndex (0, 4, 9), true, ((mkRat (280741) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [19, 6, 73, 55, 35], ⟨areaIndex (0, 7, 8), true, ((mkRat (90943) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [73, 10, 22, 80, 29], ⟨areaIndex (7, 8, 9), true, ((mkRat (38031) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [77, 10, 22, 56, 37], ⟨areaIndex (3, 8, 9), true, ((mkRat (26537) 100000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [75, 8, 73, 69, 19, 68, 35], ⟨areaIndex (0, 6, 7), true, ((mkRat (59221) 250000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [74, 22, 19, 79, 55, 21, 63], ⟨areaIndex (0, 7, 8), true, ((mkRat (118349) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 81, 6, 64, 55, 21, 35], ⟨areaIndex (0, 7, 9), true, ((mkRat (246817) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [78, 3, 29], ⟨areaIndex (0, 3, 8), true, ((mkRat (672391) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [77, 3, 37], ⟨areaIndex (0, 3, 9), true, ((mkRat (350763) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [22, 29, 79], ⟨areaIndex (0, 8, 9), false, ((mkRat (75651) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [77, 82, 22], ⟨areaIndex (3, 4, 8), true, ((mkRat (30799) 62500))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [21, 22, 81], ⟨areaIndex (4, 7, 8), true, ((mkRat (75231) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [25, 15, 68, 69, 85, 64, 21], ⟨areaIndex (6, 7, 9), true, ((mkRat (67767) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [29, 22, 10, 79, 74, 75, 19], ⟨areaIndex (3, 7, 9), true, ((mkRat (6333) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [29, 22, 10, 79, 86, 89], ⟨areaIndex (3, 8, 9), true, ((mkRat (4156) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [29, 22, 10, 79, 84, 90], ⟨areaIndex (7, 8, 9), true, ((mkRat (198103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 1, 4, true⟩, [70, 91, 9, 83, 1, 71, 12], ⟨areaIndex (1, 4, 6), true, ((mkRat (124059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 0, 3, false⟩, [88, 23, 9, 8, 86, 87], ⟨areaIndex (0, 3, 6), true, ((mkRat (337799) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 0, 4, true⟩, [88, 23, 9, 8, 6, 79], ⟨areaIndex (0, 4, 6), true, ((mkRat (47931) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [61, 95, 13], ⟨areaIndex (1, 4, 7), true, ((mkRat (355471) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [77, 93, 22], ⟨areaIndex (3, 4, 8), true, ((mkRat (246699) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [21, 22, 94], ⟨areaIndex (4, 7, 8), true, ((mkRat (384103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [14, 3, 75, 2, 26], ⟨areaIndex (2, 3, 4), true, ((mkRat (38863) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [14, 3, 75, 2, 34], ⟨areaIndex (0, 3, 7), true, ((mkRat (153839) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [99, 102, 19, 3, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (174081) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [101, 19, 14, 99, 76], ⟨areaIndex (2, 3, 8), true, ((mkRat (154961) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [103, 6, 100, 3, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (62283) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [35, 28, 100, 3, 6], ⟨areaIndex (3, 4, 7), false, ((mkRat (190573) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [103, 79, 21, 3, 28], ⟨areaIndex (3, 4, 9), true, ((mkRat (70407) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [107, 6, 22, 3, 35], ⟨areaIndex (0, 4, 9), true, ((mkRat (4494) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [19, 6, 100, 86, 35], ⟨areaIndex (0, 7, 8), true, ((mkRat (499689) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [100, 10, 22, 109, 29], ⟨areaIndex (7, 8, 9), true, ((mkRat (12769) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [107, 10, 22, 87, 37], ⟨areaIndex (3, 8, 9), true, ((mkRat (275079) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [103, 8, 100, 96, 19, 97, 35], ⟨areaIndex (0, 6, 7), true, ((mkRat (52081) 200000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 7 8), [103, 10, 100, 87, 19, 108, 35], ⟨areaIndex (0, 7, 9), true, ((mkRat (533691) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [105, 3, 29], ⟨areaIndex (0, 3, 8), true, ((mkRat (10834) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [107, 3, 37], ⟨areaIndex (0, 3, 9), true, ((mkRat (353963) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [22, 29, 108], ⟨areaIndex (0, 8, 9), false, ((mkRat (18569) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [107, 111, 22], ⟨areaIndex (3, 4, 8), true, ((mkRat (508893) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [21, 22, 110], ⟨areaIndex (4, 7, 8), true, ((mkRat (12197) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [25, 15, 97, 96, 113, 92, 21], ⟨areaIndex (6, 7, 9), true, ((mkRat (142547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [29, 22, 10, 108, 102, 103, 19], ⟨areaIndex (3, 7, 9), true, ((mkRat (65303) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [29, 22, 10, 108, 109, 118], ⟨areaIndex (7, 8, 9), true, ((mkRat (51651) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 1, 4, true⟩, [70, 119, 9, 112, 1, 98, 12], ⟨areaIndex (1, 4, 6), true, ((mkRat (7807) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 0, 3, false⟩, [116, 23, 9, 8, 114, 115], ⟨areaIndex (0, 3, 6), true, ((mkRat (35091) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 0, 4, true⟩, [116, 23, 9, 8, 6, 108], ⟨areaIndex (0, 4, 6), true, ((mkRat (245813) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [61, 122, 13], ⟨areaIndex (1, 4, 7), true, ((mkRat (89081) 250000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [21, 22, 121], ⟨areaIndex (4, 7, 8), true, ((mkRat (98151) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [14, 3, 103, 2, 34], ⟨areaIndex (0, 3, 7), true, ((mkRat (1939) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [104, 3, 117, 2, 54], ⟨areaIndex (2, 3, 4), true, ((mkRat (206041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [117, 127, 19, 3, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (177303) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [128, 19, 14, 117, 106], ⟨areaIndex (2, 3, 8), true, ((mkRat (43611) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [35, 28, 126, 3, 6], ⟨areaIndex (3, 4, 7), false, ((mkRat (73909) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [129, 108, 21, 3, 28], ⟨areaIndex (3, 4, 9), true, ((mkRat (142997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [132, 6, 22, 3, 35], ⟨areaIndex (0, 4, 9), true, ((mkRat (289961) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [19, 6, 126, 114, 35], ⟨areaIndex (0, 7, 8), true, ((mkRat (521291) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [126, 10, 22, 134, 29], ⟨areaIndex (7, 8, 9), true, ((mkRat (210129) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [132, 10, 22, 115, 37], ⟨areaIndex (3, 8, 9), true, ((mkRat (34781) 125000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [129, 8, 126, 123, 19, 124, 35], ⟨areaIndex (0, 6, 7), true, ((mkRat (34271) 125000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 7 8), [129, 10, 126, 115, 19, 133, 35], ⟨areaIndex (0, 7, 9), true, ((mkRat (548541) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [117, 3, 29], ⟨areaIndex (0, 3, 8), true, ((mkRat (140801) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [132, 3, 37], ⟨areaIndex (0, 3, 9), true, ((mkRat (710109) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [22, 29, 133], ⟨areaIndex (0, 8, 9), false, ((mkRat (73807) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [132, 136, 22], ⟨areaIndex (3, 4, 8), true, ((mkRat (102849) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [21, 22, 135], ⟨areaIndex (4, 7, 8), true, ((mkRat (396129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [25, 15, 124, 123, 138, 120, 21], ⟨areaIndex (6, 7, 9), true, ((mkRat (145131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [29, 22, 10, 133, 127, 129, 19], ⟨areaIndex (3, 7, 9), true, ((mkRat (131959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [29, 22, 10, 133, 134, 143], ⟨areaIndex (7, 8, 9), true, ((mkRat (211437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 1, 4, true⟩, [70, 144, 9, 137, 1, 125, 12], ⟨areaIndex (1, 4, 6), true, ((mkRat (25003) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 0, 3, false⟩, [141, 23, 9, 8, 139, 140], ⟨areaIndex (0, 3, 6), true, ((mkRat (22273) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 0, 4, true⟩, [141, 23, 9, 8, 6, 133], ⟨areaIndex (0, 4, 6), true, ((mkRat (123983) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [61, 147, 13], ⟨areaIndex (1, 4, 7), true, ((mkRat (356427) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [21, 22, 146], ⟨areaIndex (4, 7, 8), true, ((mkRat (397437) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [14, 3, 129, 2, 34], ⟨areaIndex (0, 3, 7), true, ((mkRat (77783) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [130, 3, 142, 2, 54], ⟨areaIndex (2, 3, 4), true, ((mkRat (113079) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [142, 152, 19, 3, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (44607) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [153, 19, 14, 142, 131], ⟨areaIndex (2, 3, 8), true, ((mkRat (18633) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [154, 6, 151, 3, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (10287) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [35, 28, 151, 3, 6], ⟨areaIndex (3, 4, 7), false, ((mkRat (362949) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [154, 133, 21, 3, 28], ⟨areaIndex (3, 4, 9), true, ((mkRat (1797) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [158, 6, 22, 3, 35], ⟨areaIndex (0, 4, 9), true, ((mkRat (290781) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [19, 6, 151, 139, 35], ⟨areaIndex (0, 7, 8), true, ((mkRat (533017) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [151, 10, 22, 160, 29], ⟨areaIndex (7, 8, 9), true, ((mkRat (213373) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [158, 10, 22, 140, 37], ⟨areaIndex (3, 8, 9), true, ((mkRat (139671) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [154, 8, 151, 148, 19, 149, 35], ⟨areaIndex (0, 6, 7), true, ((mkRat (280623) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 161, 6, 145, 139, 21, 35], ⟨areaIndex (0, 7, 9), true, ((mkRat (277963) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [156, 3, 29], ⟨areaIndex (0, 3, 8), true, ((mkRat (354731) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [158, 3, 37], ⟨areaIndex (0, 3, 9), true, ((mkRat (88859) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [22, 29, 159], ⟨areaIndex (0, 8, 9), false, ((mkRat (73643) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [158, 162, 22], ⟨areaIndex (3, 4, 8), true, ((mkRat (258051) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [21, 22, 161], ⟨areaIndex (4, 7, 8), true, ((mkRat (399373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [25, 15, 149, 148, 164, 145, 21], ⟨areaIndex (6, 7, 9), true, ((mkRat (73123) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [29, 22, 10, 159, 152, 154, 19], ⟨areaIndex (3, 7, 9), true, ((mkRat (8277) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [29, 22, 10, 159, 160, 169], ⟨areaIndex (7, 8, 9), true, ((mkRat (214091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 1, 4, true⟩, [70, 170, 9, 163, 1, 150, 12], ⟨areaIndex (1, 4, 6), true, ((mkRat (31257) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 0, 3, false⟩, [167, 23, 9, 8, 165, 166], ⟨areaIndex (0, 3, 6), true, ((mkRat (358733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 0, 4, true⟩, [167, 23, 9, 8, 6, 159], ⟨areaIndex (0, 4, 6), true, ((mkRat (9949) 40000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [61, 173, 13], ⟨areaIndex (1, 4, 7), true, ((mkRat (8911) 25000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [21, 22, 172], ⟨areaIndex (4, 7, 8), true, ((mkRat (400091) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [14, 3, 154, 2, 34], ⟨areaIndex (0, 3, 7), true, ((mkRat (77861) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [155, 3, 168, 2, 54], ⟨areaIndex (2, 3, 4), true, ((mkRat (59573) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [168, 178, 19, 3, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (8941) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [179, 19, 14, 168, 157], ⟨areaIndex (2, 3, 8), true, ((mkRat (193301) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [180, 6, 177, 3, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (103443) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [35, 28, 177, 3, 6], ⟨areaIndex (3, 4, 7), false, ((mkRat (359327) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [180, 159, 21, 3, 28], ⟨areaIndex (3, 4, 9), true, ((mkRat (36007) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [184, 6, 22, 3, 35], ⟨areaIndex (0, 4, 9), true, ((mkRat (291069) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [19, 6, 177, 165, 35], ⟨areaIndex (0, 7, 8), true, ((mkRat (539289) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [177, 10, 22, 186, 29], ⟨areaIndex (7, 8, 9), true, ((mkRat (215133) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [180, 8, 177, 174, 19, 175, 35], ⟨areaIndex (0, 6, 7), true, ((mkRat (141859) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 187, 6, 171, 165, 21, 35], ⟨areaIndex (0, 7, 9), true, ((mkRat (2799) 5000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [182, 3, 29], ⟨areaIndex (0, 3, 8), true, ((mkRat (712327) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [21, 22, 187], ⟨areaIndex (4, 7, 8), true, ((mkRat (401133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [25, 15, 175, 174, 189, 171, 21], ⟨areaIndex (6, 7, 9), true, ((mkRat (73379) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [29, 22, 10, 185, 186, 191], ⟨areaIndex (7, 8, 9), true, ((mkRat (215519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 1, 4, true⟩, [70, 192, 9, 188, 1, 176, 12], ⟨areaIndex (1, 4, 6), true, ((mkRat (12503) 100000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [61, 194, 13], ⟨areaIndex (1, 4, 7), true, ((mkRat (178221) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [21, 22, 193], ⟨areaIndex (4, 7, 8), true, ((mkRat (401519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [14, 3, 180, 2, 34], ⟨areaIndex (0, 3, 7), true, ((mkRat (2434) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [181, 3, 182, 2, 54], ⟨areaIndex (2, 3, 4), true, ((mkRat (245411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [182, 197, 19, 3, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (89517) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [198, 19, 14, 182, 183], ⟨areaIndex (2, 3, 8), true, ((mkRat (9869) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [199, 6, 196, 3, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (259379) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [35, 28, 196, 3, 6], ⟨areaIndex (3, 4, 7), false, ((mkRat (357379) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [199, 185, 21, 3, 28], ⟨areaIndex (3, 4, 9), true, ((mkRat (28829) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [203, 6, 22, 3, 35], ⟨areaIndex (0, 4, 9), true, ((mkRat (58239) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [19, 6, 196, 190, 35], ⟨areaIndex (0, 7, 8), true, ((mkRat (271319) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [196, 10, 22, 205, 29], ⟨areaIndex (7, 8, 9), true, ((mkRat (216077) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [201, 3, 29], ⟨areaIndex (0, 3, 8), true, ((mkRat (71387) 100000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [21, 22, 206], ⟨areaIndex (4, 7, 8), true, ((mkRat (402077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [29, 22, 10, 204, 205, 208], ⟨areaIndex (7, 8, 9), true, ((mkRat (54071) 250000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [21, 22, 209], ⟨areaIndex (4, 7, 8), true, ((mkRat (100571) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [14, 3, 199, 2, 34], ⟨areaIndex (0, 3, 7), true, ((mkRat (31161) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [200, 3, 201, 2, 54], ⟨areaIndex (2, 3, 4), true, ((mkRat (3901) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [201, 211, 19, 3, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (35861) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [212, 19, 14, 201, 202], ⟨areaIndex (2, 3, 8), true, ((mkRat (49991) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [213, 6, 210, 3, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (32481) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [35, 28, 210, 3, 6], ⟨areaIndex (3, 4, 7), false, ((mkRat (71267) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [213, 204, 21, 3, 28], ⟨areaIndex (3, 4, 9), true, ((mkRat (144249) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [217, 6, 22, 3, 35], ⟨areaIndex (0, 4, 9), true, ((mkRat (145653) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [19, 6, 210, 207, 35], ⟨areaIndex (0, 7, 8), true, ((mkRat (272221) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [210, 10, 22, 219, 29], ⟨areaIndex (7, 8, 9), true, ((mkRat (27073) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [215, 3, 29], ⟨areaIndex (0, 3, 8), true, ((mkRat (89351) 125000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [21, 22, 220], ⟨areaIndex (4, 7, 8), true, ((mkRat (50323) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [29, 22, 10, 218, 219, 222], ⟨areaIndex (7, 8, 9), true, ((mkRat (43339) 200000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [21, 22, 223], ⟨areaIndex (4, 7, 8), true, ((mkRat (80539) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [14, 3, 213, 2, 34], ⟨areaIndex (0, 3, 7), true, ((mkRat (155843) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [214, 3, 215, 2, 54], ⟨areaIndex (2, 3, 4), true, ((mkRat (50471) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [215, 225, 19, 3, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (179481) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [226, 19, 14, 215, 216], ⟨areaIndex (2, 3, 8), true, ((mkRat (201497) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [227, 6, 224, 3, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (260111) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [35, 28, 224, 3, 6], ⟨areaIndex (3, 4, 7), false, ((mkRat (177887) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [227, 218, 21, 3, 28], ⟨areaIndex (3, 4, 9), true, ((mkRat (72161) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [231, 6, 22, 3, 35], ⟨areaIndex (0, 4, 9), true, ((mkRat (58277) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [19, 6, 224, 221, 35], ⟨areaIndex (0, 7, 8), true, ((mkRat (545481) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [224, 10, 22, 233, 29], ⟨areaIndex (7, 8, 9), true, ((mkRat (43373) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [229, 3, 29], ⟨areaIndex (0, 3, 8), true, ((mkRat (357667) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [21, 22, 234], ⟨areaIndex (4, 7, 8), true, ((mkRat (80573) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [29, 22, 10, 232, 233, 236], ⟨areaIndex (7, 8, 9), true, ((mkRat (6779) 31250))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [21, 22, 237], ⟨areaIndex (4, 7, 8), true, ((mkRat (25183) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [235, 1, 6, 0, 25], ⟨areaIndex (0, 1, 8), true, ((mkRat (354879) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [14, 3, 227, 2, 34], ⟨areaIndex (0, 3, 7), true, ((mkRat (155867) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [228, 3, 229, 2, 54], ⟨areaIndex (2, 3, 4), true, ((mkRat (63487) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [229, 240, 19, 3, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (179581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 7, 8⟩), [241, 19, 14, 229, 230], ⟨areaIndex (2, 3, 8), true, ((mkRat (202369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [242, 1, 195, 3, 28], ⟨areaIndex (1, 3, 4), true, ((mkRat (9107) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [242, 6, 238, 3, 28], ⟨areaIndex (3, 4, 8), true, ((mkRat (13013) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [242, 6, 238, 3, 35], ⟨areaIndex (0, 4, 7), true, ((mkRat (391819) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [19, 6, 238, 235, 35], ⟨areaIndex (0, 7, 8), true, ((mkRat (546067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [238, 10, 22, 247, 29], ⟨areaIndex (7, 8, 9), true, ((mkRat (3391) 15625))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [244, 25, 24], ⟨areaIndex (0, 1, 3), false, ((mkRat (21113) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [245, 3, 29], ⟨areaIndex (0, 3, 8), true, ((mkRat (44727) 62500))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [21, 22, 248], ⟨areaIndex (4, 7, 8), true, ((mkRat (25189) 62500))⟩⟩]⟩,
   ⟨[⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 250 (0, 3, 8) true, [((mkRat (-44727) 62500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 249 (0, 1, 3) false, [((mkRat (21113) 25000), []), (-1, [0])]⟩,
    ⟨.endpoint 246 (0, 4, 7) false, [((mkRat (-391819) 500000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 6 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 239 (0, 1, 8) false, [((mkRat (-354879) 1000000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 14 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 243 (2, 3, 8) true, [((mkRat (-202369) 1000000), []), (1, [1, 2]), (-1, [1, 11]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 19 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 245 (3, 4, 8) false, [((mkRat (-38013) 25000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 244 (1, 3, 4) true, [((mkRat (15893) 25000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 251 (4, 7, 8) true, [((mkRat (-25189) 62500), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩],
    [⟨0, 1, true, ((mkRat (99601) 250000))⟩,
    ⟨0, 2, true, ((mkRat (104233) 1000000))⟩,
    ⟨1, 11, true, ((mkRat (383169) 500000))⟩,
    ⟨2, 0, false, ((mkRat (21113) 25000))⟩,
    ⟨3, 8, true, ((mkRat (405531) 500000))⟩,
    ⟨4, 3, false, ((mkRat (32181) 200000))⟩,
    ⟨4, 10, true, ((mkRat (767697) 1000000))⟩,
    ⟨5, 0, true, ((mkRat (86841) 200000))⟩,
    ⟨6, 0, true, ((mkRat (28899) 50000))⟩,
    ⟨6, 3, true, ((mkRat (110121) 1000000))⟩,
    ⟨7, 1, false, ((mkRat (871219) 1000000))⟩,
    ⟨8, 1, false, ((mkRat (806747) 1000000))⟩,
    ⟨9, 2, false, ((mkRat (106387) 500000))⟩,
    ⟨9, 8, true, ((mkRat (961917) 1000000))⟩,
    ⟨9, 9, true, ((mkRat (126143) 250000))⟩,
    ⟨9, 10, false, ((mkRat (408623) 500000))⟩,
    ⟨10, 11, true, ((mkRat (873129) 1000000))⟩,
    ⟨11, 0, false, ((mkRat (737639) 1000000))⟩],
    [((mkRat (28899) 50000), (mkRat (737639) 1000000)), ((mkRat (99601) 250000), (mkRat (806747) 1000000)), ((mkRat (104233) 1000000), (mkRat (106387) 500000)), ((mkRat (110121) 1000000), (mkRat (32181) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (961917) 1000000), 1), ((mkRat (126143) 250000), (mkRat (613113) 1000000)), ((mkRat (767697) 1000000), (mkRat (408623) 500000)), ((mkRat (873129) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]⟩⟩

def ppmp_node_rmmppmEnd : CoordinateLeaf := ⟨ppmp_node_rmmppmStage0, 12⟩

def ppmp_node_rmmppmStage0Input : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]

def ppmp_node_rmmppmStage0Facts0 : List SFact := (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))

def ppmp_node_rmmppmStage0SignData1 : List SignStep := (ppmp_node_rmmppmStage0.signs.drop 0).take 8
def ppmp_node_rmmppmStage0Facts1 : List SFact := ppmp_node_rmmppmStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmmppmStage0Facts0
theorem ppmp_node_rmmppmStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts0 ppmp_node_rmmppmStage0SignData1 = some ppmp_node_rmmppmStage0Facts1 := by
  decide +kernel

def ppmp_node_rmmppmStage0SignData2 : List SignStep := (ppmp_node_rmmppmStage0.signs.drop 8).take 8
def ppmp_node_rmmppmStage0Facts2 : List SFact := ppmp_node_rmmppmStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmmppmStage0Facts1
theorem ppmp_node_rmmppmStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts1 ppmp_node_rmmppmStage0SignData2 = some ppmp_node_rmmppmStage0Facts2 := by
  decide +kernel

def ppmp_node_rmmppmStage0SignData3 : List SignStep := (ppmp_node_rmmppmStage0.signs.drop 16).take 5
def ppmp_node_rmmppmStage0Facts3 : List SFact := ppmp_node_rmmppmStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmmppmStage0Facts2
theorem ppmp_node_rmmppmStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts2 ppmp_node_rmmppmStage0SignData3 = some ppmp_node_rmmppmStage0Facts3 := by
  decide +kernel

theorem ppmp_node_rmmppmStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts0 ppmp_node_rmmppmStage0.signs = some ppmp_node_rmmppmStage0Facts3 := by
  let chunks := ppmp_node_rmmppmStage0SignData1 ++ (ppmp_node_rmmppmStage0SignData2 ++ (ppmp_node_rmmppmStage0SignData3))
  have hSteps : chunks = ppmp_node_rmmppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts0 steps = some ppmp_node_rmmppmStage0Facts3)
    hSteps (replaySigns_compose ppmp_node_rmmppmStage0Signs1_checked (replaySigns_compose ppmp_node_rmmppmStage0Signs2_checked (ppmp_node_rmmppmStage0Signs3_checked)))

theorem ppmp_node_rmmppmStage0Seeds0_checked :
    (listSlice ppmp_node_rmmppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmppmStage0Seeds1_checked :
    (listSlice ppmp_node_rmmppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmppmStage0Seeds2_checked :
    (listSlice ppmp_node_rmmppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmppmStage0Seeds3_checked :
    (listSlice ppmp_node_rmmppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmppmStage0Seeds4_checked :
    (listSlice ppmp_node_rmmppmStage0.area.seeds (32,5)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmppmStage0Seeds_checked : ppmp_node_rmmppmStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmppmStage0Seeds0_checked, ppmp_node_rmmppmStage0Seeds1_checked, ppmp_node_rmmppmStage0Seeds2_checked, ppmp_node_rmmppmStage0Seeds3_checked, ppmp_node_rmmppmStage0Seeds4_checked]

def ppmp_node_rmmppmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (410373) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (189421607373) 200000000000))⟩,
    ⟨38, true, ((mkRat (488358209683) 1000000000000))⟩,
    ⟨47, true, ((mkRat (127621758179) 200000000000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (16835285477) 100000000000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (10940837993) 50000000000))⟩,
    ⟨34, false, ((mkRat (15468474559) 15625000000))⟩,
    ⟨37, false, ((mkRat (66521404349) 125000000000))⟩,
    ⟨38, false, ((mkRat (59332811023) 62500000000))⟩,
    ⟨47, false, ((mkRat (60785937631) 62500000000))⟩,
    ⟨48, false, ((mkRat (93999396997) 125000000000))⟩,
    ⟨79, false, ((mkRat (383371778687) 500000000000))⟩,
    ⟨89, false, ((mkRat (92706262827) 200000000000))⟩,
    ⟨134, false, ((mkRat (26360338397) 40000000000))⟩,
    ⟨147, false, ((mkRat (24719772363) 40000000000))⟩,
    ⟨234, false, ((mkRat (33609508979) 50000000000))⟩,
    ⟨348, false, ((mkRat (80752424081) 125000000000))⟩,
    ⟨478, false, ((mkRat (257743011129) 500000000000))⟩,
    ⟨49, false, ((mkRat (94999) 250000))⟩,
    ⟨46, true, ((mkRat (173017) 1000000))⟩,
    ⟨37, true, ((mkRat (71951) 500000))⟩,
    ⟨347, true, ((mkRat (67537) 500000))⟩,
    ⟨349, true, ((mkRat (56973) 500000))⟩,
    ⟨348, true, ((mkRat (219949) 500000))⟩,
    ⟨49, true, ((mkRat (258753) 1000000))⟩,
    ⟨349, false, ((mkRat (226807) 1000000))⟩,
    ⟨478, true, ((mkRat (326019) 1000000))⟩,
    ⟨467, true, ((mkRat (26317) 250000))⟩,
    ⟨78, true, ((mkRat (346361) 1000000))⟩,
    ⟨789, true, ((mkRat (10237) 62500))⟩,
    ⟨36, true, ((mkRat (58521) 250000))⟩,
    ⟨379, true, ((mkRat (9991) 100000))⟩,
    ⟨78, true, ((mkRat (365351) 1000000))⟩,
    ⟨67, true, ((mkRat (53083) 250000))⟩,
    ⟨79, true, ((mkRat (417763) 1000000))⟩,
    ⟨38, false, ((mkRat (471001) 500000))⟩,
    ⟨38, true, ((mkRat (63501) 100000))⟩,
    ⟨39, true, ((mkRat (340529) 500000))⟩,
    ⟨78, false, ((mkRat (397031) 500000))⟩,
    ⟨89, false, ((mkRat (400243) 1000000))⟩,
    ⟨147, true, ((mkRat (72817) 250000))⟩,
    ⟨478, true, ((mkRat (10931) 31250))⟩,
    ⟨467, true, ((mkRat (34603) 250000))⟩,
    ⟨679, true, ((mkRat (31179) 250000))⟩,
    ⟨349, false, ((mkRat (41863) 200000))⟩,
    ⟨379, true, ((mkRat (22981) 200000))⟩,
    ⟨389, true, ((mkRat (12087) 50000))⟩,
    ⟨789, true, ((mkRat (2187) 12500))⟩,
    ⟨146, true, ((mkRat (14631) 125000))⟩,
    ⟨46, true, ((mkRat (11069) 50000))⟩,
    ⟨36, true, ((mkRat (64891) 200000))⟩,
    ⟨79, false, ((mkRat (152981) 200000))⟩,
    ⟨147, true, ((mkRat (17423) 50000))⟩,
    ⟨348, true, ((mkRat (224343) 500000))⟩,
    ⟨478, true, ((mkRat (1128) 3125))⟩,
    ⟨37, true, ((mkRat (149723) 1000000))⟩,
    ⟨347, true, ((mkRat (82409) 500000))⟩,
    ⟨347, false, ((mkRat (41273) 100000))⟩,
    ⟨349, true, ((mkRat (67207) 500000))⟩,
    ⟨348, true, ((mkRat (477279) 1000000))⟩,
    ⟨49, true, ((mkRat (280741) 1000000))⟩,
    ⟨78, true, ((mkRat (90943) 200000))⟩,
    ⟨789, true, ((mkRat (38031) 200000))⟩,
    ⟨389, true, ((mkRat (26537) 100000))⟩,
    ⟨67, true, ((mkRat (59221) 250000))⟩,
    ⟨78, true, ((mkRat (118349) 250000))⟩,
    ⟨79, true, ((mkRat (246817) 500000))⟩,
    ⟨38, true, ((mkRat (672391) 1000000))⟩,
    ⟨39, true, ((mkRat (350763) 500000))⟩,
    ⟨89, false, ((mkRat (75651) 200000))⟩,
    ⟨348, true, ((mkRat (30799) 62500))⟩,
    ⟨478, true, ((mkRat (75231) 200000))⟩,
    ⟨679, true, ((mkRat (67767) 500000))⟩,
    ⟨379, true, ((mkRat (6333) 50000))⟩,
    ⟨389, true, ((mkRat (4156) 15625))⟩,
    ⟨789, true, ((mkRat (198103) 1000000))⟩,
    ⟨146, true, ((mkRat (124059) 1000000))⟩,
    ⟨36, true, ((mkRat (337799) 1000000))⟩,
    ⟨46, true, ((mkRat (47931) 200000))⟩,
    ⟨147, true, ((mkRat (355471) 1000000))⟩,
    ⟨348, true, ((mkRat (246699) 500000))⟩,
    ⟨478, true, ((mkRat (384103) 1000000))⟩,
    ⟨234, true, ((mkRat (38863) 200000))⟩,
    ⟨37, true, ((mkRat (153839) 1000000))⟩,
    ⟨347, true, ((mkRat (174081) 1000000))⟩,
    ⟨238, true, ((mkRat (154961) 1000000))⟩,
    ⟨348, true, ((mkRat (62283) 125000))⟩,
    ⟨347, false, ((mkRat (190573) 500000))⟩,
    ⟨349, true, ((mkRat (70407) 500000))⟩,
    ⟨49, true, ((mkRat (4494) 15625))⟩,
    ⟨78, true, ((mkRat (499689) 1000000))⟩,
    ⟨789, true, ((mkRat (12769) 62500))⟩,
    ⟨389, true, ((mkRat (275079) 1000000))⟩,
    ⟨67, true, ((mkRat (52081) 200000))⟩,
    ⟨79, true, ((mkRat (533691) 1000000))⟩,
    ⟨38, true, ((mkRat (10834) 15625))⟩,
    ⟨39, true, ((mkRat (353963) 500000))⟩,
    ⟨89, false, ((mkRat (18569) 50000))⟩,
    ⟨348, true, ((mkRat (508893) 1000000))⟩,
    ⟨478, true, ((mkRat (12197) 31250))⟩,
    ⟨679, true, ((mkRat (142547) 1000000))⟩,
    ⟨379, true, ((mkRat (65303) 500000))⟩,
    ⟨789, true, ((mkRat (51651) 250000))⟩,
    ⟨146, true, ((mkRat (7807) 62500))⟩,
    ⟨36, true, ((mkRat (35091) 100000))⟩,
    ⟨46, true, ((mkRat (245813) 1000000))⟩,
    ⟨147, true, ((mkRat (89081) 250000))⟩,
    ⟨478, true, ((mkRat (98151) 250000))⟩,
    ⟨37, true, ((mkRat (1939) 12500))⟩,
    ⟨234, true, ((mkRat (206041) 1000000))⟩,
    ⟨347, true, ((mkRat (177303) 1000000))⟩,
    ⟨238, true, ((mkRat (43611) 250000))⟩,
    ⟨347, false, ((mkRat (73909) 200000))⟩,
    ⟨349, true, ((mkRat (142997) 1000000))⟩,
    ⟨49, true, ((mkRat (289961) 1000000))⟩,
    ⟨78, true, ((mkRat (521291) 1000000))⟩,
    ⟨789, true, ((mkRat (210129) 1000000))⟩,
    ⟨389, true, ((mkRat (34781) 125000))⟩,
    ⟨67, true, ((mkRat (34271) 125000))⟩,
    ⟨79, true, ((mkRat (548541) 1000000))⟩,
    ⟨38, true, ((mkRat (140801) 200000))⟩,
    ⟨39, true, ((mkRat (710109) 1000000))⟩,
    ⟨89, false, ((mkRat (73807) 200000))⟩,
    ⟨348, true, ((mkRat (102849) 200000))⟩,
    ⟨478, true, ((mkRat (396129) 1000000))⟩,
    ⟨679, true, ((mkRat (145131) 1000000))⟩,
    ⟨379, true, ((mkRat (131959) 1000000))⟩,
    ⟨789, true, ((mkRat (211437) 1000000))⟩,
    ⟨146, true, ((mkRat (25003) 200000))⟩,
    ⟨36, true, ((mkRat (22273) 62500))⟩,
    ⟨46, true, ((mkRat (123983) 500000))⟩,
    ⟨147, true, ((mkRat (356427) 1000000))⟩,
    ⟨478, true, ((mkRat (397437) 1000000))⟩,
    ⟨37, true, ((mkRat (77783) 500000))⟩,
    ⟨234, true, ((mkRat (113079) 500000))⟩,
    ⟨347, true, ((mkRat (44607) 250000))⟩,
    ⟨238, true, ((mkRat (18633) 100000))⟩,
    ⟨348, true, ((mkRat (10287) 20000))⟩,
    ⟨347, false, ((mkRat (362949) 1000000))⟩,
    ⟨349, true, ((mkRat (1797) 12500))⟩,
    ⟨49, true, ((mkRat (290781) 1000000))⟩,
    ⟨78, true, ((mkRat (533017) 1000000))⟩,
    ⟨789, true, ((mkRat (213373) 1000000))⟩,
    ⟨389, true, ((mkRat (139671) 500000))⟩,
    ⟨67, true, ((mkRat (280623) 1000000))⟩,
    ⟨79, true, ((mkRat (277963) 500000))⟩,
    ⟨38, true, ((mkRat (354731) 500000))⟩,
    ⟨39, true, ((mkRat (88859) 125000))⟩,
    ⟨89, false, ((mkRat (73643) 200000))⟩,
    ⟨348, true, ((mkRat (258051) 500000))⟩,
    ⟨478, true, ((mkRat (399373) 1000000))⟩,
    ⟨679, true, ((mkRat (73123) 500000))⟩,
    ⟨379, true, ((mkRat (8277) 62500))⟩,
    ⟨789, true, ((mkRat (214091) 1000000))⟩,
    ⟨146, true, ((mkRat (31257) 250000))⟩,
    ⟨36, true, ((mkRat (358733) 1000000))⟩,
    ⟨46, true, ((mkRat (9949) 40000))⟩,
    ⟨147, true, ((mkRat (8911) 25000))⟩,
    ⟨478, true, ((mkRat (400091) 1000000))⟩,
    ⟨37, true, ((mkRat (77861) 500000))⟩,
    ⟨234, true, ((mkRat (59573) 250000))⟩,
    ⟨347, true, ((mkRat (8941) 50000))⟩,
    ⟨238, true, ((mkRat (193301) 1000000))⟩,
    ⟨348, true, ((mkRat (103443) 200000))⟩,
    ⟨347, false, ((mkRat (359327) 1000000))⟩,
    ⟨349, true, ((mkRat (36007) 250000))⟩,
    ⟨49, true, ((mkRat (291069) 1000000))⟩,
    ⟨78, true, ((mkRat (539289) 1000000))⟩,
    ⟨789, true, ((mkRat (215133) 1000000))⟩,
    ⟨67, true, ((mkRat (141859) 500000))⟩,
    ⟨79, true, ((mkRat (2799) 5000))⟩,
    ⟨38, true, ((mkRat (712327) 1000000))⟩,
    ⟨478, true, ((mkRat (401133) 1000000))⟩,
    ⟨679, true, ((mkRat (73379) 500000))⟩,
    ⟨789, true, ((mkRat (215519) 1000000))⟩,
    ⟨146, true, ((mkRat (12503) 100000))⟩,
    ⟨147, true, ((mkRat (178221) 500000))⟩,
    ⟨478, true, ((mkRat (401519) 1000000))⟩,
    ⟨37, true, ((mkRat (2434) 15625))⟩,
    ⟨234, true, ((mkRat (245411) 1000000))⟩,
    ⟨347, true, ((mkRat (89517) 500000))⟩,
    ⟨238, true, ((mkRat (9869) 50000))⟩,
    ⟨348, true, ((mkRat (259379) 500000))⟩,
    ⟨347, false, ((mkRat (357379) 1000000))⟩,
    ⟨349, true, ((mkRat (28829) 200000))⟩,
    ⟨49, true, ((mkRat (58239) 200000))⟩,
    ⟨78, true, ((mkRat (271319) 500000))⟩,
    ⟨789, true, ((mkRat (216077) 1000000))⟩,
    ⟨38, true, ((mkRat (71387) 100000))⟩,
    ⟨478, true, ((mkRat (402077) 1000000))⟩,
    ⟨789, true, ((mkRat (54071) 250000))⟩,
    ⟨478, true, ((mkRat (100571) 250000))⟩,
    ⟨37, true, ((mkRat (31161) 200000))⟩,
    ⟨234, true, ((mkRat (3901) 15625))⟩,
    ⟨347, true, ((mkRat (35861) 200000))⟩,
    ⟨238, true, ((mkRat (49991) 250000))⟩,
    ⟨348, true, ((mkRat (32481) 62500))⟩,
    ⟨347, false, ((mkRat (71267) 200000))⟩,
    ⟨349, true, ((mkRat (144249) 1000000))⟩,
    ⟨49, true, ((mkRat (145653) 500000))⟩,
    ⟨78, true, ((mkRat (272221) 500000))⟩,
    ⟨789, true, ((mkRat (27073) 125000))⟩,
    ⟨38, true, ((mkRat (89351) 125000))⟩,
    ⟨478, true, ((mkRat (50323) 125000))⟩,
    ⟨789, true, ((mkRat (43339) 200000))⟩,
    ⟨478, true, ((mkRat (80539) 200000))⟩,
    ⟨37, true, ((mkRat (155843) 1000000))⟩,
    ⟨234, true, ((mkRat (50471) 200000))⟩,
    ⟨347, true, ((mkRat (179481) 1000000))⟩,
    ⟨238, true, ((mkRat (201497) 1000000))⟩,
    ⟨348, true, ((mkRat (260111) 500000))⟩,
    ⟨347, false, ((mkRat (177887) 500000))⟩,
    ⟨349, true, ((mkRat (72161) 500000))⟩,
    ⟨49, true, ((mkRat (58277) 200000))⟩,
    ⟨78, true, ((mkRat (545481) 1000000))⟩,
    ⟨789, true, ((mkRat (43373) 200000))⟩,
    ⟨38, true, ((mkRat (357667) 500000))⟩,
    ⟨478, true, ((mkRat (80573) 200000))⟩,
    ⟨789, true, ((mkRat (6779) 31250))⟩,
    ⟨478, true, ((mkRat (25183) 62500))⟩,
    ⟨18, true, ((mkRat (354879) 1000000))⟩,
    ⟨37, true, ((mkRat (155867) 1000000))⟩,
    ⟨234, true, ((mkRat (63487) 250000))⟩,
    ⟨347, true, ((mkRat (179581) 1000000))⟩,
    ⟨238, true, ((mkRat (202369) 1000000))⟩,
    ⟨134, true, ((mkRat (9107) 25000))⟩,
    ⟨348, true, ((mkRat (13013) 25000))⟩,
    ⟨47, true, ((mkRat (391819) 500000))⟩,
    ⟨78, true, ((mkRat (546067) 1000000))⟩,
    ⟨789, true, ((mkRat (3391) 15625))⟩,
    ⟨13, false, ((mkRat (21113) 25000))⟩,
    ⟨38, true, ((mkRat (44727) 62500))⟩,
    ⟨478, true, ((mkRat (25189) 62500))⟩]
theorem ppmp_node_rmmppmStage0Records_eq : ppmp_node_rmmppmStage0Records = ppmp_node_rmmppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmmppmStage0Area0_checked :
    ppmp_node_rmmppmStage0.area.checkSlice .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts3 ppmp_node_rmmppmStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmmppmStage0Area1_checked :
    ppmp_node_rmmppmStage0.area.checkSlice .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts3 ppmp_node_rmmppmStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmmppmStage0Area2_checked :
    ppmp_node_rmmppmStage0.area.checkSlice .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts3 ppmp_node_rmmppmStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmmppmStage0Area3_checked :
    ppmp_node_rmmppmStage0.area.checkSlice .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts3 ppmp_node_rmmppmStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmmppmStage0Area4_checked :
    ppmp_node_rmmppmStage0.area.checkSlice .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts3 ppmp_node_rmmppmStage0Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmmppmStage0Area5_checked :
    ppmp_node_rmmppmStage0.area.checkSlice .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts3 ppmp_node_rmmppmStage0Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmmppmStage0Area6_checked :
    ppmp_node_rmmppmStage0.area.checkSlice .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts3 ppmp_node_rmmppmStage0Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmmppmStage0Area7_checked :
    ppmp_node_rmmppmStage0.area.checkSlice .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts3 ppmp_node_rmmppmStage0Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmmppmStage0Area8_checked :
    ppmp_node_rmmppmStage0.area.checkSlice .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts3 ppmp_node_rmmppmStage0Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmmppmStage0Area9_checked :
    ppmp_node_rmmppmStage0.area.checkSlice .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts3 ppmp_node_rmmppmStage0Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmmppmStage0Area10_checked :
    ppmp_node_rmmppmStage0.area.checkSlice .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts3 ppmp_node_rmmppmStage0Records (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmmppmStage0Area11_checked :
    ppmp_node_rmmppmStage0.area.checkSlice .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts3 ppmp_node_rmmppmStage0Records (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmmppmStage0Area12_checked :
    ppmp_node_rmmppmStage0.area.checkSlice .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts3 ppmp_node_rmmppmStage0Records (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmmppmStage0Area13_checked :
    ppmp_node_rmmppmStage0.area.checkSlice .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts3 ppmp_node_rmmppmStage0Records (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmmppmStage0Area14_checked :
    ppmp_node_rmmppmStage0.area.checkSlice .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts3 ppmp_node_rmmppmStage0Records (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmmppmStage0Area15_checked :
    ppmp_node_rmmppmStage0.area.checkSlice .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts3 ppmp_node_rmmppmStage0Records (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmmppmStage0Area16_checked :
    ppmp_node_rmmppmStage0.area.checkSlice .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts3 ppmp_node_rmmppmStage0Records (192,12) = true := by
  decide +kernel

theorem ppmp_node_rmmppmStage0Area17_checked :
    ppmp_node_rmmppmStage0.area.checkSlice .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts3 ppmp_node_rmmppmStage0Records (204,11) = true := by
  decide +kernel

theorem ppmp_node_rmmppmStage0Area_checked :
    ppmp_node_rmmppmStage0.area.check .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmmppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 11)] ppmp_node_rmmppmStage0Records_eq (by decide +kernel) ppmp_node_rmmppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmppmStage0Area0_checked, ppmp_node_rmmppmStage0Area1_checked, ppmp_node_rmmppmStage0Area2_checked, ppmp_node_rmmppmStage0Area3_checked, ppmp_node_rmmppmStage0Area4_checked, ppmp_node_rmmppmStage0Area5_checked, ppmp_node_rmmppmStage0Area6_checked, ppmp_node_rmmppmStage0Area7_checked, ppmp_node_rmmppmStage0Area8_checked, ppmp_node_rmmppmStage0Area9_checked, ppmp_node_rmmppmStage0Area10_checked, ppmp_node_rmmppmStage0Area11_checked, ppmp_node_rmmppmStage0Area12_checked, ppmp_node_rmmppmStage0Area13_checked, ppmp_node_rmmppmStage0Area14_checked, ppmp_node_rmmppmStage0Area15_checked, ppmp_node_rmmppmStage0Area16_checked, ppmp_node_rmmppmStage0Area17_checked]

theorem ppmp_node_rmmppmStage0Factors0_checked :
    (listSlice ppmp_node_rmmppmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts3 ppmp_node_rmmppmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmppmStage0Factors1_checked :
    (listSlice ppmp_node_rmmppmStage0.coordinate.factors (8,5)).all (CoordinateFactor.check .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts3 ppmp_node_rmmppmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmppmStage0Factors_checked : ppmp_node_rmmppmStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts3 ppmp_node_rmmppmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmppmStage0Factors0_checked, ppmp_node_rmmppmStage0Factors1_checked]

def ppmp_node_rmmppmStage0CutData1 : List Cut := (ppmp_node_rmmppmStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rmmppmStage0CutBox1 : Box := [((mkRat (410373) 1000000), (mkRat (21113) 25000)), ((mkRat (99601) 250000), (mkRat (892231) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (405531) 500000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (383169) 500000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rmmppmStage0Cut1_checked : fastRefineBox (ppmp_node_rmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0CutData1 = some ppmp_node_rmmppmStage0CutBox1 := by
  decide +kernel

def ppmp_node_rmmppmStage0CutData2 : List Cut := (ppmp_node_rmmppmStage0.coordinate.updates.drop 5).take 5
def ppmp_node_rmmppmStage0CutBox2 : Box := [((mkRat (28899) 50000), (mkRat (21113) 25000)), ((mkRat (99601) 250000), (mkRat (892231) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (110121) 1000000), (mkRat (32181) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (405531) 500000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (767697) 1000000), (mkRat (817307) 1000000)), ((mkRat (383169) 500000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rmmppmStage0Cut2_checked : fastRefineBox (ppmp_node_rmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmppmStage0CutBox1 ppmp_node_rmmppmStage0CutData2 = some ppmp_node_rmmppmStage0CutBox2 := by
  decide +kernel

def ppmp_node_rmmppmStage0CutData3 : List Cut := (ppmp_node_rmmppmStage0.coordinate.updates.drop 10).take 5
def ppmp_node_rmmppmStage0CutBox3 : Box := [((mkRat (28899) 50000), (mkRat (21113) 25000)), ((mkRat (99601) 250000), (mkRat (806747) 1000000)), ((mkRat (104233) 1000000), (mkRat (106387) 500000)), ((mkRat (110121) 1000000), (mkRat (32181) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (961917) 1000000), 1), ((mkRat (126143) 250000), (mkRat (613113) 1000000)), ((mkRat (767697) 1000000), (mkRat (817307) 1000000)), ((mkRat (383169) 500000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rmmppmStage0Cut3_checked : fastRefineBox (ppmp_node_rmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmppmStage0CutBox2 ppmp_node_rmmppmStage0CutData3 = some ppmp_node_rmmppmStage0CutBox3 := by
  decide +kernel

def ppmp_node_rmmppmStage0CutData4 : List Cut := (ppmp_node_rmmppmStage0.coordinate.updates.drop 15).take 3
def ppmp_node_rmmppmStage0CutBox4 : Box := [((mkRat (28899) 50000), (mkRat (737639) 1000000)), ((mkRat (99601) 250000), (mkRat (806747) 1000000)), ((mkRat (104233) 1000000), (mkRat (106387) 500000)), ((mkRat (110121) 1000000), (mkRat (32181) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (961917) 1000000), 1), ((mkRat (126143) 250000), (mkRat (613113) 1000000)), ((mkRat (767697) 1000000), (mkRat (408623) 500000)), ((mkRat (873129) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rmmppmStage0Cut4_checked : fastRefineBox (ppmp_node_rmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmppmStage0CutBox3 ppmp_node_rmmppmStage0CutData4 = some ppmp_node_rmmppmStage0CutBox4 := by
  decide +kernel

theorem ppmp_node_rmmppmStage0Cuts_checked :
    fastRefineBox (ppmp_node_rmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0.coordinate.updates = some ppmp_node_rmmppmStage0.coordinate.final := by
  let chunks := ppmp_node_rmmppmStage0CutData1 ++ (ppmp_node_rmmppmStage0CutData2 ++ (ppmp_node_rmmppmStage0CutData3 ++ (ppmp_node_rmmppmStage0CutData4)))
  have hUpdates : chunks = ppmp_node_rmmppmStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmmppmStage0CutBox4 = ppmp_node_rmmppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmppmStage0Input updates = some ppmp_node_rmmppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmmppmStage0Cut1_checked (fastRefineBox_compose ppmp_node_rmmppmStage0Cut2_checked (fastRefineBox_compose ppmp_node_rmmppmStage0Cut3_checked (ppmp_node_rmmppmStage0Cut4_checked)))))

theorem ppmp_node_rmmppmStage0Coordinate_checked :
    ppmp_node_rmmppmStage0.coordinate.check .ppmp ppmp_node_rmmppmStage0Input ppmp_node_rmmppmStage0Facts3 ppmp_node_rmmppmStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmmppmStage0Factors_checked ppmp_node_rmmppmStage0Cuts_checked

theorem ppmp_node_rmmppmStage0_checked : ppmp_node_rmmppmStage0.check .ppmp ppmp_node_rmmppmStage0Input (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmmppmStage0Signs_checked ppmp_node_rmmppmStage0Area_checked (ppmp_node_rmmppmStage0Records_eq ▸ ppmp_node_rmmppmStage0Coordinate_checked)

theorem ppmp_node_rmmppmEnd_checked : ppmp_node_rmmppmEnd.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))) = true := by
  apply CoordinateLeaf.check_of_parts ppmp_node_rmmppmStage0_checked
  decide +kernel

def ppmp_node_rmmppm : Branch :=
  .coordinateEnd ppmp_node_rmmppmEnd

theorem ppmp_node_rmmppm_checked : ppmp_node_rmmppm.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))) = true := by
  change ppmp_node_rmmppmEnd.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))) = true
  rw [ppmp_node_rmmppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
