module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpmp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmpmpEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (44869645311) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-23270584663) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-16835285477) 100000000000)),
    .support ⟨(0, 1, 6), [], 8, ((1, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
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
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 3, 8, 9⟩ ((6, 8, 9), false),
    .plucker ⟨8, 0, 1, 3, 9⟩ ((1, 8, 9), false),
    .capacity ⟨(1, 7, 8), [9], 6, ((1, 6, 7), true)⟩ true ((mkRat (138389949973) 200000000000)),
    .plucker ⟨1, 0, 6, 7, 9⟩ ((1, 6, 9), true)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (410373) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 8) false, ((mkRat (99817897401) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (189421607373) 200000000000))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 9) true, ((mkRat (23270584663) 100000000000))),
    (.floor (0, 4, 8) false, ((mkRat (259889) 1000000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 8, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (10940837993) 50000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (241429) 250000))),
    (.cap (0, 1, 9) false .box, ((mkRat (19731267883) 25000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15468474559) 15625000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (59332811023) 62500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (60785937631) 62500000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (215317079407) 250000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (101789) 200000))),
    (.cap (1, 3, 8) true .box, ((mkRat (167978097987) 200000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (138389949973) 200000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (33609508979) 50000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (80752424081) 125000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (257743011129) 500000000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [37, 26, 11], ⟨areaIndex (0, 3, 9), false, ((mkRat (23093) 40000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 9), [39, 11, 32], ⟨areaIndex (0, 7, 9), false, ((mkRat (489269) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [40, 13, 17], ⟨areaIndex (3, 6, 7), false, ((mkRat (64589) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [41, 23, 13], ⟨areaIndex (1, 6, 8), false, ((mkRat (467891) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [41, 26, 15], ⟨areaIndex (1, 8, 9), false, ((mkRat (467891) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [45, 28, 32], ⟨areaIndex (4, 8, 9), false, ((mkRat (329487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 7, 8⟩), [5, 2, 0, 10, 37], ⟨areaIndex (0, 1, 7), true, ((mkRat (159779) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [4, 10, 5, 7, 38], ⟨areaIndex (0, 3, 8), true, ((mkRat (350339) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [4, 10, 5, 7, 37], ⟨areaIndex (0, 4, 7), true, ((mkRat (717839) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 8, 9⟩), [4, 11, 6, 7, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (171027) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 7⟩), [13, 52, 17, 0, 40], ⟨areaIndex (0, 1, 6), true, ((mkRat (6669) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 4, 21, 3, 43], ⟨areaIndex (0, 3, 7), true, ((mkRat (71951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [22, 57, 25, 4, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (43937) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [58, 55, 28, 4, 38], ⟨areaIndex (3, 4, 9), true, ((mkRat (1219) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 7, 8⟩), [23, 17, 13, 29, 49], ⟨areaIndex (3, 6, 7), true, ((mkRat (11091) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 9⟩), [26, 2, 14, 11, 37], ⟨areaIndex (1, 8, 9), true, ((mkRat (111759) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [24, 11, 26, 10, 37], ⟨areaIndex (7, 8, 9), true, ((mkRat (95319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [59, 11, 26, 55, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (128737) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 4 7 8 9), [62, 4, 63, 57, 28, 53, 46], ⟨areaIndex (4, 7, 8), true, ((mkRat (301331) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 4 7 8 9), [62, 4, 63, 57, 28, 53, 45], ⟨areaIndex (0, 3, 9), true, ((mkRat (337479) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [13, 54, 17, 4, 48, 33, 40], ⟨areaIndex (0, 4, 6), true, ((mkRat (165389) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 8 9), [14, 9, 26, 56, 15, 8, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (54977) 250000))⟩⟩,
    ⟨.relation (.six 0 6 4 7 8 9), [64, 9, 62, 66, 28, 8, 51], ⟨areaIndex (0, 6, 7), true, ((mkRat (39787) 250000))⟩⟩,
    ⟨.relation (.six 1 4 0 3 8 9), [26, 1, 11, 12, 65, 16, 37], ⟨areaIndex (1, 4, 9), true, ((mkRat (124167) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 3 4 7 9), [58, 61, 28, 14, 25, 16, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (81273) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [53, 28, 26, 54, 11, 58, 45], ⟨areaIndex (0, 3, 9), true, ((mkRat (351039) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [4, 30, 58, 9, 57, 27, 38], ⟨areaIndex (3, 6, 9), true, ((mkRat (12113) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 62, 7, 25, 53, 28, 47], ⟨areaIndex (3, 4, 8), true, ((mkRat (183549) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 62, 7, 25, 53, 28, 44], ⟨areaIndex (0, 7, 9), true, ((mkRat (11121) 40000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [12, 62, 16, 25, 14, 28, 44], ⟨areaIndex (1, 7, 9), true, ((mkRat (154461) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [17, 56, 68], ⟨areaIndex (0, 1, 7), true, ((mkRat (48191) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [58, 4, 38], ⟨areaIndex (0, 3, 7), true, ((mkRat (150281) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [73, 4, 37], ⟨areaIndex (0, 4, 8), true, ((mkRat (364881) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [70, 4, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (532329) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [26, 71, 11], ⟨areaIndex (0, 3, 8), true, ((mkRat (723039) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [60, 13, 17], ⟨areaIndex (1, 3, 7), true, ((mkRat (29691) 100000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [75, 61, 62], ⟨areaIndex (1, 7, 8), true, ((mkRat (236649) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [70, 26, 63], ⟨areaIndex (3, 4, 8), true, ((mkRat (384283) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [26, 72, 31], ⟨areaIndex (3, 6, 8), true, ((mkRat (30713) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [34, 17, 68, 56, 79, 69, 28], ⟨areaIndex (4, 6, 9), true, ((mkRat (35111) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 7, false⟩, [35, 18, 9, 56, 77, 81, 25], ⟨areaIndex (3, 6, 7), true, ((mkRat (1934) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [36, 20, 66, 67, 74, 25, 28], ⟨areaIndex (6, 7, 9), true, ((mkRat (110381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [37, 84, 8, 67, 1, 12, 16], ⟨areaIndex (1, 4, 6), true, ((mkRat (111221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 7, true⟩, [37, 26, 11, 71, 77, 39], ⟨areaIndex (0, 7, 9), false, ((mkRat (59951) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 3, true⟩, [37, 26, 11, 71, 0, 41], ⟨areaIndex (1, 3, 9), false, ((mkRat (117643) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 26, 11, 71, 1, 12, 16], ⟨areaIndex (1, 4, 9), true, ((mkRat (9229) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 4, false⟩, [37, 26, 11, 71, 4, 44], ⟨areaIndex (3, 4, 9), false, ((mkRat (30009) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [37, 26, 11, 71, 78, 83], ⟨areaIndex (4, 8, 9), true, ((mkRat (148683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 1, true⟩, [40, 86, 17, 13, 0, 76], ⟨areaIndex (0, 1, 6), true, ((mkRat (29087) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 8, true⟩, [40, 86, 17, 13, 14, 82], ⟨areaIndex (1, 6, 8), true, ((mkRat (213301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 8, false⟩, [41, 84, 95, 13, 41], ⟨areaIndex (1, 6, 8), false, ((mkRat (439761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [45, 62, 93, 28, 4, 77, 80], ⟨areaIndex (0, 3, 9), true, ((mkRat (80191) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [45, 62, 93, 28, 12, 81, 14], ⟨areaIndex (1, 3, 9), true, ((mkRat (89759) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [45, 62, 93, 28, 88, 17, 95], ⟨areaIndex (1, 6, 9), true, ((mkRat (118073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [45, 62, 93, 28, 20, 86, 84], ⟨areaIndex (3, 6, 9), true, ((mkRat (35127) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [99, 94, 9], ⟨areaIndex (0, 1, 9), true, ((mkRat (89127) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [26, 97, 11], ⟨areaIndex (0, 3, 8), true, ((mkRat (154591) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [20, 13, 88], ⟨areaIndex (1, 3, 4), true, ((mkRat (297221) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [41, 26, 98], ⟨areaIndex (1, 8, 9), false, ((mkRat (77571) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [90, 13, 99], ⟨areaIndex (3, 6, 9), false, ((mkRat (259499) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [26, 100, 31], ⟨areaIndex (3, 6, 8), true, ((mkRat (81627) 250000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [62, 87, 31], ⟨areaIndex (6, 7, 8), true, ((mkRat (2987) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [13, 101, 99, 0, 90], ⟨areaIndex (0, 1, 6), true, ((mkRat (6937) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [19, 4, 58, 3, 43], ⟨areaIndex (0, 3, 7), true, ((mkRat (155351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [70, 109, 25, 4, 46], ⟨areaIndex (3, 4, 7), true, ((mkRat (98153) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [110, 79, 28, 4, 38], ⟨areaIndex (3, 4, 9), true, ((mkRat (19801) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 7, 8⟩), [106, 17, 13, 107, 96], ⟨areaIndex (3, 6, 7), true, ((mkRat (66109) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 8⟩), [26, 101, 98, 11, 46], ⟨areaIndex (1, 8, 9), true, ((mkRat (115469) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [111, 11, 26, 79, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (90721) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 9), [13, 79, 99, 4, 105, 33, 90], ⟨areaIndex (0, 4, 6), true, ((mkRat (11109) 50000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 8 9), [14, 9, 26, 108, 98, 8, 104], ⟨areaIndex (0, 3, 6), true, ((mkRat (294081) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [110, 9, 28, 116, 25, 115, 92], ⟨areaIndex (0, 6, 7), true, ((mkRat (220829) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [102, 99, 26, 108, 11, 13, 46], ⟨areaIndex (1, 6, 8), true, ((mkRat (115481) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [4, 87, 110, 9, 109, 85, 38], ⟨areaIndex (3, 6, 9), true, ((mkRat (29739) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 62, 78, 25, 102, 28, 89], ⟨areaIndex (3, 4, 8), true, ((mkRat (408867) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 62, 78, 25, 102, 28, 44], ⟨areaIndex (0, 7, 9), true, ((mkRat (60709) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [99, 108, 9], ⟨areaIndex (0, 1, 9), true, ((mkRat (192249) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [110, 4, 38], ⟨areaIndex (0, 3, 7), true, ((mkRat (170839) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [120, 4, 37], ⟨areaIndex (0, 4, 8), true, ((mkRat (8133) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [111, 4, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (567793) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [112, 13, 17], ⟨areaIndex (1, 3, 7), true, ((mkRat (159109) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [111, 26, 114], ⟨areaIndex (3, 4, 8), true, ((mkRat (118113) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [26, 119, 31], ⟨areaIndex (3, 6, 8), true, ((mkRat (66939) 200000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [28, 114, 62], ⟨areaIndex (4, 7, 8), true, ((mkRat (369761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [34, 17, 117, 108, 125, 91, 28], ⟨areaIndex (4, 6, 9), true, ((mkRat (151223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [36, 20, 115, 116, 121, 25, 28], ⟨areaIndex (6, 7, 9), true, ((mkRat (56389) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [37, 128, 8, 116, 1, 103, 16], ⟨areaIndex (1, 4, 6), true, ((mkRat (56503) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 26, 11, 97, 1, 103, 16], ⟨areaIndex (1, 4, 9), true, ((mkRat (153019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 8, false⟩, [41, 128, 118, 13, 41], ⟨areaIndex (1, 6, 8), false, ((mkRat (103049) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 7, false⟩, [41, 128, 118, 13, 126, 24], ⟨areaIndex (3, 6, 7), true, ((mkRat (137107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [90, 119, 99, 13, 0, 122], ⟨areaIndex (0, 1, 6), true, ((mkRat (178957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [45, 62, 114, 28, 4, 123, 102], ⟨areaIndex (0, 3, 9), true, ((mkRat (13219) 31250))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [45, 62, 114, 28, 103, 126, 14], ⟨areaIndex (1, 3, 9), true, ((mkRat (75239) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [45, 62, 114, 28, 132, 17, 118], ⟨areaIndex (1, 6, 9), true, ((mkRat (121589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [45, 62, 114, 28, 20, 135, 128], ⟨areaIndex (3, 6, 9), true, ((mkRat (152129) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [17, 136, 117], ⟨areaIndex (0, 1, 7), true, ((mkRat (246393) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [139, 136, 9], ⟨areaIndex (0, 1, 9), true, ((mkRat (196773) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [26, 137, 11], ⟨areaIndex (0, 3, 8), true, ((mkRat (12422) 15625))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [20, 13, 132], ⟨areaIndex (1, 3, 4), true, ((mkRat (149503) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [135, 13, 17], ⟨areaIndex (1, 3, 7), true, ((mkRat (323107) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [26, 138, 113], ⟨areaIndex (1, 3, 8), true, ((mkRat (700133) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [41, 26, 138], ⟨areaIndex (1, 8, 9), false, ((mkRat (46337) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [90, 13, 139], ⟨areaIndex (3, 6, 9), false, ((mkRat (255983) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [26, 140, 31], ⟨areaIndex (3, 6, 8), true, ((mkRat (338129) 1000000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [62, 131, 31], ⟨areaIndex (6, 7, 8), true, ((mkRat (301097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 7, 8⟩), [124, 141, 1, 10, 38], ⟨areaIndex (0, 1, 8), true, ((mkRat (68101) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [13, 142, 139, 0, 90], ⟨areaIndex (0, 1, 6), true, ((mkRat (183811) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [127, 145, 24, 144, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (214861) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [153, 125, 28, 4, 38], ⟨areaIndex (3, 4, 9), true, ((mkRat (216001) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [92, 38, 28, 4, 125], ⟨areaIndex (3, 4, 7), false, ((mkRat (358897) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 7, 8⟩), [149, 17, 13, 150, 134], ⟨areaIndex (3, 6, 7), true, ((mkRat (72111) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 8⟩), [26, 142, 138, 11, 46], ⟨areaIndex (1, 8, 9), true, ((mkRat (61299) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [154, 11, 26, 125, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (195849) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 9), [13, 125, 139, 4, 148, 33, 90], ⟨areaIndex (0, 4, 6), true, ((mkRat (2379) 10000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 8 9), [146, 9, 26, 152, 138, 8, 147], ⟨areaIndex (0, 3, 6), true, ((mkRat (158071) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [153, 9, 28, 160, 25, 159, 92], ⟨areaIndex (0, 6, 7), true, ((mkRat (14893) 62500))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [129, 13, 24, 132, 127, 17, 134], ⟨areaIndex (3, 4, 7), true, ((mkRat (215517) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [129, 13, 24, 132, 127, 17, 155], ⟨areaIndex (1, 6, 8), true, ((mkRat (247523) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 1 3 4 8), [144, 150, 127, 17, 16, 156, 41], ⟨areaIndex (4, 6, 7), true, ((mkRat (7019) 40000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [4, 131, 162, 9, 123, 130, 38], ⟨areaIndex (3, 6, 9), true, ((mkRat (39249) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 62, 124, 25, 143, 28, 44], ⟨areaIndex (0, 7, 9), true, ((mkRat (312733) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [139, 152, 9], ⟨areaIndex (0, 1, 9), true, ((mkRat (249) 625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [162, 4, 38], ⟨areaIndex (0, 3, 7), true, ((mkRat (3801) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [127, 4, 37], ⟨areaIndex (0, 4, 8), true, ((mkRat (94047) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [154, 4, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (73223) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [156, 13, 17], ⟨areaIndex (1, 3, 7), true, ((mkRat (165111) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [26, 138, 157], ⟨areaIndex (1, 3, 8), true, ((mkRat (714391) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [154, 26, 158], ⟨areaIndex (3, 4, 8), true, ((mkRat (10097) 20000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [26, 165, 31], ⟨areaIndex (3, 6, 8), true, ((mkRat (85749) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [28, 158, 62], ⟨areaIndex (4, 7, 8), true, ((mkRat (48021) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [34, 17, 161, 152, 170, 133, 28], ⟨areaIndex (4, 6, 9), true, ((mkRat (31053) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [36, 20, 159, 160, 166, 25, 28], ⟨areaIndex (6, 7, 9), true, ((mkRat (113641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [37, 174, 8, 160, 1, 144, 16], ⟨areaIndex (1, 4, 6), true, ((mkRat (113181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 7, true⟩, [37, 26, 11, 137, 168, 39], ⟨areaIndex (0, 7, 9), false, ((mkRat (5849) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 26, 11, 137, 1, 144, 16], ⟨areaIndex (1, 4, 9), true, ((mkRat (153543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 8, false⟩, [41, 174, 163, 13, 41], ⟨areaIndex (1, 6, 8), false, ((mkRat (80779) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 7, false⟩, [41, 174, 163, 13, 171, 24], ⟨areaIndex (3, 6, 7), true, ((mkRat (72577) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 8, false⟩, [41, 26, 157, 138, 151, 37], ⟨areaIndex (0, 8, 9), false, ((mkRat (388833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [90, 165, 139, 13, 0, 167], ⟨areaIndex (0, 1, 6), true, ((mkRat (18477) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 8, 9, false⟩, [90, 165, 139, 13, 147, 26], ⟨areaIndex (6, 8, 9), false, ((mkRat (177623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [45, 62, 158, 28, 4, 168, 143], ⟨areaIndex (0, 3, 9), true, ((mkRat (21959) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [45, 62, 158, 28, 144, 171, 172], ⟨areaIndex (1, 3, 9), true, ((mkRat (192903) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [45, 62, 158, 28, 178, 17, 163], ⟨areaIndex (1, 6, 9), true, ((mkRat (124609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [45, 62, 158, 28, 20, 182, 174], ⟨areaIndex (3, 6, 9), true, ((mkRat (157917) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [17, 184, 161], ⟨areaIndex (0, 1, 7), true, ((mkRat (258029) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [188, 184, 9], ⟨areaIndex (0, 1, 9), true, ((mkRat (402379) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [26, 186, 11], ⟨areaIndex (0, 3, 8), true, ((mkRat (40559) 50000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [20, 13, 178], ⟨areaIndex (1, 3, 4), true, ((mkRat (299181) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [182, 13, 17], ⟨areaIndex (1, 3, 7), true, ((mkRat (165577) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [26, 187, 157], ⟨areaIndex (1, 3, 8), true, ((mkRat (362001) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [41, 26, 187], ⟨areaIndex (1, 8, 9), false, ((mkRat (72217) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [26, 189, 31], ⟨areaIndex (3, 6, 8), true, ((mkRat (343917) 1000000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [62, 177, 31], ⟨areaIndex (6, 7, 8), true, ((mkRat (7549) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 7, 8⟩), [169, 190, 1, 10, 38], ⟨areaIndex (0, 1, 8), true, ((mkRat (315873) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 8, 9⟩), [169, 9, 170, 8, 183], ⟨areaIndex (0, 4, 6), true, ((mkRat (10103) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [173, 194, 24, 193, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (232181) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [201, 170, 28, 4, 38], ⟨areaIndex (3, 4, 9), true, ((mkRat (230407) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [92, 38, 28, 4, 170], ⟨areaIndex (3, 4, 7), false, ((mkRat (173937) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 8, 9⟩), [163, 9, 188, 8, 185], ⟨areaIndex (0, 1, 6), true, ((mkRat (194841) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 7, 8⟩), [197, 17, 13, 198, 181], ⟨areaIndex (3, 6, 7), true, ((mkRat (74359) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 8⟩), [26, 191, 187, 11, 46], ⟨areaIndex (1, 8, 9), true, ((mkRat (3926) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [25, 170, 28, 186, 92], ⟨areaIndex (0, 7, 9), true, ((mkRat (317643) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [92, 179, 28, 186, 170], ⟨areaIndex (3, 7, 9), false, ((mkRat (33997) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [202, 11, 26, 170, 46], ⟨areaIndex (4, 8, 9), true, ((mkRat (205709) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 7, 8⟩), [25, 11, 26, 207, 46], ⟨areaIndex (7, 8, 9), true, ((mkRat (96111) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 8 9), [195, 9, 26, 204, 187, 8, 196], ⟨areaIndex (0, 3, 6), true, ((mkRat (336021) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [201, 9, 28, 211, 25, 200, 92], ⟨areaIndex (0, 6, 7), true, ((mkRat (63591) 250000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [175, 13, 24, 178, 173, 17, 203], ⟨areaIndex (1, 6, 8), true, ((mkRat (133963) 500000))⟩⟩,
    ⟨.relation (.six 4 7 0 6 8 9), [8, 28, 11, 164, 9, 175, 38], ⟨areaIndex (6, 8, 9), true, ((mkRat (47983) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [4, 177, 201, 9, 168, 176, 38], ⟨areaIndex (3, 6, 9), true, ((mkRat (163207) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 210, 169, 25, 192, 28, 44], ⟨areaIndex (0, 7, 9), true, ((mkRat (2603) 8000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [17, 204, 212], ⟨areaIndex (0, 1, 7), true, ((mkRat (108441) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [201, 4, 38], ⟨areaIndex (0, 3, 7), true, ((mkRat (103357) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [173, 4, 37], ⟨areaIndex (0, 4, 8), true, ((mkRat (502633) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [202, 4, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (60019) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [208, 46, 216], ⟨areaIndex (0, 3, 7), false, ((mkRat (84387) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [8, 9, 214], ⟨areaIndex (0, 8, 9), true, ((mkRat (140983) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [216, 222, 210], ⟨areaIndex (0, 7, 8), true, ((mkRat (175863) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [205, 13, 17], ⟨areaIndex (1, 3, 7), true, ((mkRat (167359) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [26, 187, 206], ⟨areaIndex (1, 3, 8), true, ((mkRat (73007) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [202, 26, 209], ⟨areaIndex (3, 4, 8), true, ((mkRat (132279) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [26, 215, 214], ⟨areaIndex (3, 6, 8), true, ((mkRat (352173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [34, 17, 212, 204, 220, 180, 28], ⟨areaIndex (4, 6, 9), true, ((mkRat (157789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [36, 20, 200, 211, 216, 25, 28], ⟨areaIndex (6, 7, 9), true, ((mkRat (114829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [37, 227, 8, 211, 1, 193, 16], ⟨areaIndex (1, 4, 6), true, ((mkRat (56599) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 26, 222, 186, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (574359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 3, true⟩, [37, 26, 222, 186, 0, 41], ⟨areaIndex (1, 3, 9), false, ((mkRat (116987) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 26, 222, 186, 1, 193, 16], ⟨areaIndex (1, 4, 9), true, ((mkRat (154239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 4, false⟩, [37, 26, 222, 186, 4, 44], ⟨areaIndex (3, 4, 9), false, ((mkRat (298071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [37, 26, 222, 186, 219, 226], ⟨areaIndex (4, 8, 9), true, ((mkRat (51599) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 7, 8, false⟩, [37, 26, 222, 186, 223, 24], ⟨areaIndex (7, 8, 9), true, ((mkRat (19307) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 8, false⟩, [41, 227, 213, 13, 41], ⟨areaIndex (1, 6, 8), false, ((mkRat (197359) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 7, false⟩, [41, 227, 213, 13, 224, 24], ⟨areaIndex (3, 6, 7), true, ((mkRat (150647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 8, false⟩, [41, 26, 206, 187, 199, 37], ⟨areaIndex (0, 8, 9), false, ((mkRat (373157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 8, 9, false⟩, [232, 215, 188, 13, 196, 26], ⟨areaIndex (6, 8, 9), false, ((mkRat (84203) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [45, 236, 235, 28, 4, 218, 192], ⟨areaIndex (0, 3, 9), true, ((mkRat (22721) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [45, 236, 235, 28, 193, 224, 225], ⟨areaIndex (1, 3, 9), true, ((mkRat (391147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [45, 236, 235, 28, 230, 17, 213], ⟨areaIndex (1, 6, 9), true, ((mkRat (128341) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [243, 204, 9], ⟨areaIndex (0, 1, 9), true, ((mkRat (208091) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [26, 241, 222], ⟨areaIndex (0, 3, 8), true, ((mkRat (414693) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 9), [216, 222, 236], ⟨areaIndex (0, 7, 8), true, ((mkRat (175969) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [20, 13, 230], ⟨areaIndex (1, 3, 4), true, ((mkRat (149599) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [238, 13, 17], ⟨areaIndex (1, 3, 7), true, ((mkRat (336647) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [26, 242, 206], ⟨areaIndex (1, 3, 8), true, ((mkRat (735411) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [41, 26, 242], ⟨areaIndex (1, 8, 9), false, ((mkRat (11117) 31250))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [202, 26, 235], ⟨areaIndex (3, 4, 8), true, ((mkRat (529803) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [28, 235, 236], ⟨areaIndex (4, 7, 8), true, ((mkRat (395931) 1000000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [236, 229, 214], ⟨areaIndex (6, 7, 8), true, ((mkRat (30733) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [4, 217, 221, 33, 38], ⟨areaIndex (0, 1, 3), true, ((mkRat (433077) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 7, 8⟩), [219, 217, 1, 246, 38], ⟨areaIndex (0, 1, 8), true, ((mkRat (347521) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 8, 9⟩), [219, 9, 220, 8, 239], ⟨areaIndex (0, 4, 6), true, ((mkRat (5497) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [251, 248, 24, 247, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (122743) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [257, 220, 28, 4, 38], ⟨areaIndex (3, 4, 9), true, ((mkRat (242057) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [234, 38, 28, 4, 220], ⟨areaIndex (3, 4, 7), false, ((mkRat (336253) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 8, 9⟩), [213, 9, 243, 8, 240], ⟨areaIndex (0, 1, 6), true, ((mkRat (218833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 7, 8⟩), [227, 17, 13, 253, 237], ⟨areaIndex (3, 6, 7), true, ((mkRat (77693) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 8⟩), [26, 244, 242, 222, 231], ⟨areaIndex (1, 8, 9), true, ((mkRat (259411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [25, 220, 28, 241, 234], ⟨areaIndex (0, 7, 9), true, ((mkRat (82261) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [258, 222, 26, 220, 231], ⟨areaIndex (4, 8, 9), true, ((mkRat (216013) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 7, 8⟩), [25, 222, 26, 263, 231], ⟨areaIndex (7, 8, 9), true, ((mkRat (49467) 500000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 8 9), [249, 9, 26, 260, 242, 8, 250], ⟨areaIndex (0, 3, 6), true, ((mkRat (351717) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [257, 9, 28, 266, 25, 256, 234], ⟨areaIndex (0, 6, 7), true, ((mkRat (54417) 200000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [252, 13, 24, 230, 251, 17, 259], ⟨areaIndex (1, 6, 8), true, ((mkRat (57469) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [8, 258, 222, 20, 9, 251, 36], ⟨areaIndex (6, 8, 9), true, ((mkRat (98997) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [4, 229, 257, 9, 218, 228, 38], ⟨areaIndex (3, 6, 9), true, ((mkRat (168833) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 265, 219, 25, 245, 28, 44], ⟨areaIndex (0, 7, 9), true, ((mkRat (336799) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [17, 260, 267], ⟨areaIndex (0, 1, 7), true, ((mkRat (291959) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [257, 4, 38], ⟨areaIndex (0, 3, 7), true, ((mkRat (220019) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [251, 4, 37], ⟨areaIndex (0, 4, 8), true, ((mkRat (263793) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [258, 4, 231], ⟨areaIndex (0, 4, 9), true, ((mkRat (307403) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [8, 9, 269], ⟨areaIndex (0, 8, 9), true, ((mkRat (284997) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [271, 276, 265], ⟨areaIndex (0, 7, 8), true, ((mkRat (72073) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [261, 13, 17], ⟨areaIndex (1, 3, 7), true, ((mkRat (170693) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [26, 242, 262], ⟨areaIndex (1, 3, 8), true, ((mkRat (371779) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [258, 26, 264], ⟨areaIndex (3, 4, 8), true, ((mkRat (55107) 100000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [26, 270, 269], ⟨areaIndex (3, 6, 8), true, ((mkRat (36083) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [34, 17, 267, 260, 275, 233, 28], ⟨areaIndex (4, 6, 9), true, ((mkRat (20063) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [36, 20, 256, 266, 271, 25, 28], ⟨areaIndex (6, 7, 9), true, ((mkRat (57951) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 26, 276, 241, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (8927) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 3, true⟩, [37, 26, 276, 241, 254, 41], ⟨areaIndex (1, 3, 9), false, ((mkRat (231521) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 26, 276, 241, 1, 247, 16], ⟨areaIndex (1, 4, 9), true, ((mkRat (77451) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 4, false⟩, [37, 26, 276, 241, 4, 44], ⟨areaIndex (3, 4, 9), false, ((mkRat (296009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [37, 26, 276, 241, 274, 280], ⟨areaIndex (4, 8, 9), true, ((mkRat (217121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 8, false⟩, [41, 281, 268, 13, 41], ⟨areaIndex (1, 6, 8), false, ((mkRat (386061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 7, false⟩, [41, 281, 268, 13, 278, 24], ⟨areaIndex (3, 6, 7), true, ((mkRat (78481) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 8, false⟩, [41, 26, 262, 242, 255, 37], ⟨areaIndex (0, 8, 9), false, ((mkRat (72723) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 4, true⟩, [285, 270, 243, 13, 247, 286], ⟨areaIndex (1, 4, 6), true, ((mkRat (114039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 8, 9, false⟩, [285, 270, 243, 13, 250, 26], ⟨areaIndex (6, 8, 9), false, ((mkRat (159917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [45, 265, 288, 28, 4, 273, 245], ⟨areaIndex (0, 3, 9), true, ((mkRat (469501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [45, 265, 288, 28, 247, 278, 279], ⟨areaIndex (1, 3, 9), true, ((mkRat (79427) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [45, 265, 288, 28, 292, 17, 268], ⟨areaIndex (1, 6, 9), true, ((mkRat (1321) 10000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [296, 260, 9], ⟨areaIndex (0, 1, 9), true, ((mkRat (443933) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [26, 294, 276], ⟨areaIndex (0, 3, 8), true, ((mkRat (423749) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [20, 13, 292], ⟨areaIndex (1, 3, 4), true, ((mkRat (300039) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [290, 13, 17], ⟨areaIndex (1, 3, 7), true, ((mkRat (171481) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [26, 295, 262], ⟨areaIndex (1, 3, 8), true, ((mkRat (374773) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [41, 26, 295], ⟨areaIndex (1, 8, 9), false, ((mkRat (87439) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [258, 26, 288], ⟨areaIndex (3, 4, 8), true, ((mkRat (276089) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [28, 288, 265], ⟨areaIndex (4, 7, 8), true, ((mkRat (81811) 200000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [265, 283, 269], ⟨areaIndex (6, 7, 8), true, ((mkRat (313833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 7, 8⟩), [274, 272, 1, 277, 38], ⟨areaIndex (0, 1, 8), true, ((mkRat (385671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 8, 9⟩), [274, 9, 275, 8, 291], ⟨areaIndex (0, 4, 6), true, ((mkRat (292183) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [303, 300, 24, 299, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (2587) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [308, 275, 28, 4, 38], ⟨areaIndex (3, 4, 9), true, ((mkRat (2541) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [287, 38, 28, 4, 275], ⟨areaIndex (3, 4, 7), false, ((mkRat (324997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 8, 9⟩), [268, 9, 296, 8, 293], ⟨areaIndex (0, 1, 6), true, ((mkRat (30491) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 7, 8⟩), [281, 17, 13, 305, 289], ⟨areaIndex (3, 6, 7), true, ((mkRat (81261) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 8⟩), [26, 297, 295, 276, 284], ⟨areaIndex (1, 8, 9), true, ((mkRat (135183) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [25, 275, 28, 294, 287], ⟨areaIndex (0, 7, 9), true, ((mkRat (340667) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [309, 276, 26, 275, 284], ⟨areaIndex (4, 8, 9), true, ((mkRat (22683) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 7, 8⟩), [25, 276, 26, 314, 284], ⟨areaIndex (7, 8, 9), true, ((mkRat (25461) 250000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 8 9), [301, 9, 26, 311, 295, 8, 302], ⟨areaIndex (0, 3, 6), true, ((mkRat (184881) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [308, 9, 28, 317, 25, 307, 287], ⟨areaIndex (0, 6, 7), true, ((mkRat (289247) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [299, 8, 20, 306, 13, 274, 37], ⟨areaIndex (1, 4, 6), true, ((mkRat (118859) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [20, 277, 312, 274, 308, 8, 37], ⟨areaIndex (4, 6, 7), true, ((mkRat (18627) 100000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [304, 13, 24, 319, 303, 17, 289], ⟨areaIndex (3, 4, 7), true, ((mkRat (65047) 250000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [304, 13, 24, 319, 303, 17, 310], ⟨areaIndex (1, 6, 8), true, ((mkRat (12363) 40000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 9), [28, 13, 25, 319, 309, 17, 310], ⟨areaIndex (1, 6, 9), true, ((mkRat (133337) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 6 8 9), [8, 28, 276, 320, 9, 304, 38], ⟨areaIndex (6, 8, 9), true, ((mkRat (102591) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [4, 283, 321, 9, 273, 282, 38], ⟨areaIndex (3, 6, 9), true, ((mkRat (21757) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 316, 274, 25, 298, 28, 44], ⟨areaIndex (0, 7, 9), true, ((mkRat (69453) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [17, 311, 318], ⟨areaIndex (0, 1, 7), true, ((mkRat (25047) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [321, 4, 38], ⟨areaIndex (0, 3, 7), true, ((mkRat (234721) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [303, 4, 37], ⟨areaIndex (0, 4, 8), true, ((mkRat (549961) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [309, 4, 284], ⟨areaIndex (0, 4, 9), true, ((mkRat (15747) 25000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [8, 9, 324], ⟨areaIndex (0, 8, 9), true, ((mkRat (288591) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [326, 331, 316], ⟨areaIndex (0, 7, 8), true, ((mkRat (7377) 10000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [20, 13, 319], ⟨areaIndex (1, 3, 4), true, ((mkRat (304859) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [312, 13, 17], ⟨areaIndex (1, 3, 7), true, ((mkRat (174261) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [325, 13, 323], ⟨areaIndex (1, 3, 9), true, ((mkRat (400393) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [26, 335, 313], ⟨areaIndex (1, 3, 8), true, ((mkRat (763759) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [26, 41, 335], ⟨areaIndex (1, 8, 9), false, ((mkRat (173249) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [309, 26, 315], ⟨areaIndex (3, 4, 8), true, ((mkRat (57393) 100000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [26, 325, 324], ⟨areaIndex (3, 6, 8), true, ((mkRat (369647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [36, 20, 307, 317, 326, 25, 28], ⟨areaIndex (6, 7, 9), true, ((mkRat (23377) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 26, 331, 294, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (283867) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 26, 331, 294, 1, 333, 16], ⟨areaIndex (1, 4, 9), true, ((mkRat (39351) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 4, false⟩, [37, 26, 331, 294, 4, 44], ⟨areaIndex (3, 4, 9), false, ((mkRat (293563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [37, 26, 331, 294, 329, 338], ⟨areaIndex (4, 8, 9), true, ((mkRat (57087) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 4, true⟩, [41, 339, 322, 13, 333, 16], ⟨areaIndex (1, 4, 6), true, ((mkRat (30621) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 8, false⟩, [41, 339, 322, 13, 41], ⟨areaIndex (1, 6, 8), false, ((mkRat (94311) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 7, false⟩, [41, 339, 322, 13, 334, 24], ⟨areaIndex (3, 6, 7), true, ((mkRat (81843) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 8, 9, false⟩, [41, 339, 322, 13, 337, 26], ⟨areaIndex (6, 8, 9), false, ((mkRat (73199) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 8, false⟩, [41, 26, 313, 335, 306, 37], ⟨areaIndex (0, 8, 9), false, ((mkRat (17447) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [45, 316, 344, 28, 4, 328, 298], ⟨areaIndex (0, 3, 9), true, ((mkRat (243009) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [45, 316, 344, 28, 333, 334, 336], ⟨areaIndex (1, 3, 9), true, ((mkRat (406991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [45, 316, 344, 28, 345, 17, 322], ⟨areaIndex (1, 6, 9), true, ((mkRat (137807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [45, 316, 344, 28, 20, 347, 339], ⟨areaIndex (3, 6, 9), true, ((mkRat (87111) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [352, 311, 9], ⟨areaIndex (0, 1, 9), true, ((mkRat (94947) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [26, 350, 331], ⟨areaIndex (0, 3, 8), true, ((mkRat (867609) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [20, 13, 345], ⟨areaIndex (1, 3, 4), true, ((mkRat (77121) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [347, 13, 17], ⟨areaIndex (1, 3, 7), true, ((mkRat (174843) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 6), [339, 13, 322], ⟨areaIndex (1, 3, 8), true, ((mkRat (385861) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [41, 26, 351], ⟨areaIndex (1, 8, 9), false, ((mkRat (3399) 10000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [309, 26, 344], ⟨areaIndex (3, 4, 8), true, ((mkRat (71931) 125000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [26, 353, 324], ⟨areaIndex (3, 6, 8), true, ((mkRat (369813) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [28, 344, 316], ⟨areaIndex (4, 7, 8), true, ((mkRat (52899) 125000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [316, 340, 324], ⟨areaIndex (6, 7, 8), true, ((mkRat (8033) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 7, 8⟩), [329, 327, 1, 332, 38], ⟨areaIndex (0, 1, 8), true, ((mkRat (424623) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [4, 326, 328, 330, 38], ⟨areaIndex (0, 3, 9), true, ((mkRat (245093) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [341, 38, 328, 330, 4], ⟨areaIndex (0, 7, 9), false, ((mkRat (213449) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 8, 9⟩), [329, 9, 330, 8, 349], ⟨areaIndex (0, 4, 6), true, ((mkRat (78613) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [360, 357, 24, 356, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (17109) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [44, 38, 368, 329, 4], ⟨areaIndex (4, 7, 8), false, ((mkRat (100887) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [368, 330, 28, 4, 38], ⟨areaIndex (3, 4, 9), true, ((mkRat (66963) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [368, 330, 28, 4, 343], ⟨areaIndex (0, 4, 7), true, ((mkRat (221849) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [343, 38, 28, 4, 330], ⟨areaIndex (3, 4, 7), false, ((mkRat (313443) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [343, 38, 28, 4, 368], ⟨areaIndex (0, 4, 9), false, ((mkRat (28849) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 8, 9⟩), [322, 9, 352, 8, 348], ⟨areaIndex (0, 1, 6), true, ((mkRat (283883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 7, 8⟩), [361, 17, 13, 363, 346], ⟨areaIndex (3, 6, 7), true, ((mkRat (170381) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 9⟩), [372, 366, 28, 328, 371], ⟨areaIndex (3, 7, 9), false, ((mkRat (126189) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 8⟩), [26, 354, 351, 331, 341], ⟨areaIndex (1, 8, 9), true, ((mkRat (284647) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [25, 330, 28, 365, 343], ⟨areaIndex (0, 7, 9), true, ((mkRat (177417) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [370, 331, 26, 330, 341], ⟨areaIndex (4, 8, 9), true, ((mkRat (119667) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 7, 8⟩), [25, 331, 26, 378, 341], ⟨areaIndex (7, 8, 9), true, ((mkRat (52699) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 7⟩), [25, 342, 28, 351, 343], ⟨areaIndex (1, 7, 9), true, ((mkRat (89399) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 9), [357, 330, 25, 1, 381, 4, 38], ⟨areaIndex (1, 3, 9), true, ((mkRat (10237) 25000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 8 9), [358, 9, 26, 374, 382, 8, 359], ⟨areaIndex (0, 3, 6), true, ((mkRat (400861) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 9), [368, 9, 28, 383, 25, 367, 343], ⟨areaIndex (0, 6, 7), true, ((mkRat (31333) 100000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [356, 8, 20, 364, 13, 329, 37], ⟨areaIndex (1, 4, 6), true, ((mkRat (62847) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [20, 332, 375, 329, 368, 8, 37], ⟨areaIndex (4, 6, 7), true, ((mkRat (19779) 100000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [362, 13, 24, 385, 360, 17, 346], ⟨areaIndex (3, 4, 7), true, ((mkRat (34647) 125000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [362, 13, 24, 385, 360, 17, 372], ⟨areaIndex (1, 6, 8), true, ((mkRat (66719) 200000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 8), [372, 346, 24, 385, 360, 17, 362], ⟨areaIndex (1, 3, 6), false, ((mkRat (12533) 100000))⟩⟩,
    ⟨.relation (.six 1 6 3 4 7 9), [28, 13, 25, 385, 370, 17, 372], ⟨areaIndex (1, 6, 9), true, ((mkRat (3609) 25000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 9), [28, 383, 378, 20, 330, 375, 38], ⟨areaIndex (3, 6, 9), true, ((mkRat (182607) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 3 8 9), [355, 28, 26, 371, 331, 387, 341], ⟨areaIndex (4, 7, 8), true, ((mkRat (21419) 50000))⟩⟩,
    ⟨.relation (.six 4 7 0 6 8 9), [8, 28, 331, 386, 9, 392, 38], ⟨areaIndex (6, 8, 9), true, ((mkRat (21709) 200000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 7 8), [357, 379, 24, 342, 358, 28, 343], ⟨areaIndex (1, 7, 8), true, ((mkRat (289717) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 380, 329, 25, 355, 28, 44], ⟨areaIndex (0, 7, 9), true, ((mkRat (358591) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [389, 383, 374], ⟨areaIndex (0, 1, 3), true, ((mkRat (279707) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [390, 374, 9], ⟨areaIndex (0, 1, 9), true, ((mkRat (521243) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [387, 4, 38], ⟨areaIndex (0, 3, 7), true, ((mkRat (251709) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [360, 4, 37], ⟨areaIndex (0, 4, 8), true, ((mkRat (573231) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [370, 4, 341], ⟨areaIndex (0, 4, 9), true, ((mkRat (323613) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [370, 4, 373], ⟨areaIndex (0, 3, 9), true, ((mkRat (98747) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [376, 341, 395], ⟨areaIndex (0, 3, 7), false, ((mkRat (83833) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [26, 401, 331], ⟨areaIndex (0, 3, 8), true, ((mkRat (437663) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [8, 9, 393], ⟨areaIndex (0, 8, 9), true, ((mkRat (58909) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [20, 13, 385], ⟨areaIndex (1, 3, 4), true, ((mkRat (155847) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [375, 13, 17], ⟨areaIndex (1, 3, 7), true, ((mkRat (356381) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [391, 13, 390], ⟨areaIndex (1, 3, 9), true, ((mkRat (419967) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 8)), [406, 41, 394], ⟨areaIndex (3, 7, 8), true, ((mkRat (23981) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [26, 407, 377], ⟨areaIndex (1, 3, 8), true, ((mkRat (398807) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [26, 41, 407], ⟨areaIndex (1, 8, 9), false, ((mkRat (81731) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [370, 26, 379], ⟨areaIndex (3, 4, 8), true, ((mkRat (300093) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [26, 391, 393], ⟨areaIndex (3, 6, 8), true, ((mkRat (48019) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 3, true⟩, [37, 26, 404, 401, 37], ⟨areaIndex (0, 3, 9), false, ((mkRat (28089) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 3, true⟩, [37, 26, 404, 401, 396, 41], ⟨areaIndex (1, 3, 9), false, ((mkRat (221109) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [37, 26, 404, 401, 1, 405, 16], ⟨areaIndex (1, 4, 9), true, ((mkRat (160853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 4, false⟩, [37, 26, 404, 401, 4, 44], ⟨areaIndex (3, 4, 9), false, ((mkRat (289511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [37, 26, 404, 401, 399, 411], ⟨areaIndex (4, 8, 9), true, ((mkRat (121187) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 3, 7, false⟩, [41, 412, 388, 13, 406, 408], ⟨areaIndex (3, 6, 7), true, ((mkRat (21703) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [414, 391, 390, 13, 396, 397], ⟨areaIndex (0, 1, 6), true, ((mkRat (292237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 4, true⟩, [414, 391, 390, 13, 405, 415], ⟨areaIndex (1, 4, 6), true, ((mkRat (135579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 8, 9, false⟩, [414, 391, 390, 13, 410, 26], ⟨areaIndex (6, 8, 9), false, ((mkRat (121089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [369, 380, 417, 28, 4, 398, 403], ⟨areaIndex (0, 3, 9), true, ((mkRat (25599) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [369, 380, 417, 28, 405, 406, 409], ⟨areaIndex (1, 3, 9), true, ((mkRat (422751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [369, 380, 417, 28, 420, 17, 388], ⟨areaIndex (1, 6, 9), true, ((mkRat (146253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [369, 380, 417, 28, 20, 418, 412], ⟨areaIndex (3, 6, 9), true, ((mkRat (23177) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [17, 419, 384], ⟨areaIndex (0, 1, 7), true, ((mkRat (698567) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [26, 422, 404], ⟨areaIndex (0, 3, 8), true, ((mkRat (35981) 40000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [20, 13, 420], ⟨areaIndex (1, 3, 4), true, ((mkRat (321579) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [418, 13, 17], ⟨areaIndex (1, 3, 7), true, ((mkRat (44953) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [41, 26, 423], ⟨areaIndex (1, 8, 9), false, ((mkRat (16207) 50000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [425, 13, 424], ⟨areaIndex (1, 3, 9), true, ((mkRat (424669) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 9) 6), [414, 13, 424], ⟨areaIndex (3, 6, 9), false, ((mkRat (40593) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [370, 26, 417], ⟨areaIndex (3, 4, 8), true, ((mkRat (301613) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [4, 426, 402, 33, 38], ⟨areaIndex (0, 1, 3), true, ((mkRat (604829) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 8, 9⟩), [26, 434, 431, 427, 41], ⟨areaIndex (0, 3, 9), true, ((mkRat (521793) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 7, 8⟩), [433, 429, 408, 428, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (36877) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [416, 38, 28, 4, 400], ⟨areaIndex (3, 4, 7), false, ((mkRat (298953) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [436, 415, 28, 428, 416], ⟨areaIndex (1, 4, 7), true, ((mkRat (66803) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [25, 438, 28, 429, 437], ⟨areaIndex (1, 7, 9), true, ((mkRat (194999) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 6⟩), [431, 9, 424, 435, 432], ⟨areaIndex (0, 1, 9), true, ((mkRat (570581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 8⟩), [26, 440, 431, 404, 413], ⟨areaIndex (1, 8, 9), true, ((mkRat (317113) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 8⟩), [430, 413, 431, 404, 26], ⟨areaIndex (0, 1, 9), false, ((mkRat (24521) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 6, 8⟩), [441, 9, 424, 404, 442], ⟨areaIndex (6, 8, 9), true, ((mkRat (118379) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 6, 8⟩), [413, 421, 26, 9, 404], ⟨areaIndex (3, 6, 9), false, ((mkRat (201587) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 6, 8⟩), [444, 430, 26, 424, 443], ⟨areaIndex (1, 3, 9), false, ((mkRat (437079) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 9), [445, 38, 25, 1, 439, 4, 400], ⟨areaIndex (1, 3, 7), false, ((mkRat (358079) 1000000))⟩⟩]⟩, .interval 429 446⟩

def ppmp_node_rmpmpEndInput : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]

def ppmp_node_rmpmpEndFacts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))

def ppmp_node_rmpmpEndSignData1 : List SignStep := (ppmp_node_rmpmpEnd.signs.drop 0).take 8
def ppmp_node_rmpmpEndFacts1 : List SFact := ppmp_node_rmpmpEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmpmpEndFacts0
theorem ppmp_node_rmpmpEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts0 ppmp_node_rmpmpEndSignData1 = some ppmp_node_rmpmpEndFacts1 := by
  decide +kernel

def ppmp_node_rmpmpEndSignData2 : List SignStep := (ppmp_node_rmpmpEnd.signs.drop 8).take 8
def ppmp_node_rmpmpEndFacts2 : List SFact := ppmp_node_rmpmpEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmpmpEndFacts1
theorem ppmp_node_rmpmpEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts1 ppmp_node_rmpmpEndSignData2 = some ppmp_node_rmpmpEndFacts2 := by
  decide +kernel

def ppmp_node_rmpmpEndSignData3 : List SignStep := (ppmp_node_rmpmpEnd.signs.drop 16).take 7
def ppmp_node_rmpmpEndFacts3 : List SFact := ppmp_node_rmpmpEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmpmpEndFacts2
theorem ppmp_node_rmpmpEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts2 ppmp_node_rmpmpEndSignData3 = some ppmp_node_rmpmpEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmpmpEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts0 ppmp_node_rmpmpEnd.signs = some ppmp_node_rmpmpEndFacts3 := by
  let chunks := ppmp_node_rmpmpEndSignData1 ++ (ppmp_node_rmpmpEndSignData2 ++ (ppmp_node_rmpmpEndSignData3))
  have hSteps : chunks = ppmp_node_rmpmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts0 steps = some ppmp_node_rmpmpEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmpmpEndSigns1_checked (replaySigns_compose ppmp_node_rmpmpEndSigns2_checked (ppmp_node_rmpmpEndSigns3_checked)))

theorem ppmp_node_rmpmpEndSeeds0_checked :
    (listSlice ppmp_node_rmpmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndSeeds1_checked :
    (listSlice ppmp_node_rmpmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndSeeds2_checked :
    (listSlice ppmp_node_rmpmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndSeeds3_checked :
    (listSlice ppmp_node_rmpmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndSeeds4_checked :
    (listSlice ppmp_node_rmpmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndSeeds5_checked :
    (listSlice ppmp_node_rmpmpEnd.area.seeds (40,6)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndSeeds_checked : ppmp_node_rmpmpEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpmpEndSeeds0_checked, ppmp_node_rmpmpEndSeeds1_checked, ppmp_node_rmpmpEndSeeds2_checked, ppmp_node_rmpmpEndSeeds3_checked, ppmp_node_rmpmpEndSeeds4_checked, ppmp_node_rmpmpEndSeeds5_checked]

def ppmp_node_rmpmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (410373) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (99817897401) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (189421607373) 200000000000))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨39, true, ((mkRat (23270584663) 100000000000))⟩,
    ⟨48, true, ((mkRat (259889) 1000000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (347) 500))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (279) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (10940837993) 50000000000))⟩,
    ⟨17, false, ((mkRat (241429) 250000))⟩,
    ⟨19, false, ((mkRat (19731267883) 25000000000))⟩,
    ⟨34, false, ((mkRat (15468474559) 15625000000))⟩,
    ⟨38, false, ((mkRat (59332811023) 62500000000))⟩,
    ⟨47, false, ((mkRat (60785937631) 62500000000))⟩,
    ⟨78, false, ((mkRat (215317079407) 250000000000))⟩,
    ⟨137, false, ((mkRat (101789) 200000))⟩,
    ⟨138, false, ((mkRat (167978097987) 200000000000))⟩,
    ⟨178, false, ((mkRat (138389949973) 200000000000))⟩,
    ⟨234, false, ((mkRat (33609508979) 50000000000))⟩,
    ⟨348, false, ((mkRat (80752424081) 125000000000))⟩,
    ⟨478, false, ((mkRat (257743011129) 500000000000))⟩,
    ⟨39, false, ((mkRat (23093) 40000))⟩,
    ⟨79, false, ((mkRat (489269) 1000000))⟩,
    ⟨367, false, ((mkRat (64589) 200000))⟩,
    ⟨168, false, ((mkRat (467891) 1000000))⟩,
    ⟨189, false, ((mkRat (467891) 1000000))⟩,
    ⟨489, false, ((mkRat (329487) 1000000))⟩,
    ⟨17, true, ((mkRat (159779) 500000))⟩,
    ⟨38, true, ((mkRat (350339) 500000))⟩,
    ⟨47, true, ((mkRat (717839) 1000000))⟩,
    ⟨49, true, ((mkRat (171027) 500000))⟩,
    ⟨16, true, ((mkRat (6669) 50000))⟩,
    ⟨37, true, ((mkRat (71951) 500000))⟩,
    ⟨347, true, ((mkRat (43937) 250000))⟩,
    ⟨349, true, ((mkRat (1219) 8000))⟩,
    ⟨367, true, ((mkRat (11091) 100000))⟩,
    ⟨189, true, ((mkRat (111759) 500000))⟩,
    ⟨789, true, ((mkRat (95319) 1000000))⟩,
    ⟨489, true, ((mkRat (128737) 1000000))⟩,
    ⟨478, true, ((mkRat (301331) 1000000))⟩,
    ⟨39, true, ((mkRat (337479) 1000000))⟩,
    ⟨46, true, ((mkRat (165389) 1000000))⟩,
    ⟨36, true, ((mkRat (54977) 250000))⟩,
    ⟨67, true, ((mkRat (39787) 250000))⟩,
    ⟨149, true, ((mkRat (124167) 1000000))⟩,
    ⟨349, true, ((mkRat (81273) 500000))⟩,
    ⟨39, true, ((mkRat (351039) 1000000))⟩,
    ⟨369, true, ((mkRat (12113) 100000))⟩,
    ⟨348, true, ((mkRat (183549) 500000))⟩,
    ⟨79, true, ((mkRat (11121) 40000))⟩,
    ⟨179, true, ((mkRat (154461) 1000000))⟩,
    ⟨17, true, ((mkRat (48191) 125000))⟩,
    ⟨37, true, ((mkRat (150281) 1000000))⟩,
    ⟨48, true, ((mkRat (364881) 1000000))⟩,
    ⟨49, true, ((mkRat (532329) 1000000))⟩,
    ⟨38, true, ((mkRat (723039) 1000000))⟩,
    ⟨137, true, ((mkRat (29691) 100000))⟩,
    ⟨178, true, ((mkRat (236649) 500000))⟩,
    ⟨348, true, ((mkRat (384283) 1000000))⟩,
    ⟨368, true, ((mkRat (30713) 100000))⟩,
    ⟨469, true, ((mkRat (35111) 250000))⟩,
    ⟨367, true, ((mkRat (1934) 15625))⟩,
    ⟨679, true, ((mkRat (110381) 1000000))⟩,
    ⟨146, true, ((mkRat (111221) 1000000))⟩,
    ⟨79, false, ((mkRat (59951) 125000))⟩,
    ⟨139, false, ((mkRat (117643) 250000))⟩,
    ⟨149, true, ((mkRat (9229) 62500))⟩,
    ⟨349, false, ((mkRat (30009) 100000))⟩,
    ⟨489, true, ((mkRat (148683) 1000000))⟩,
    ⟨16, true, ((mkRat (29087) 200000))⟩,
    ⟨168, true, ((mkRat (213301) 1000000))⟩,
    ⟨168, false, ((mkRat (439761) 1000000))⟩,
    ⟨39, true, ((mkRat (80191) 200000))⟩,
    ⟨139, true, ((mkRat (89759) 250000))⟩,
    ⟨169, true, ((mkRat (118073) 1000000))⟩,
    ⟨369, true, ((mkRat (35127) 250000))⟩,
    ⟨19, true, ((mkRat (89127) 250000))⟩,
    ⟨38, true, ((mkRat (154591) 200000))⟩,
    ⟨134, true, ((mkRat (297221) 1000000))⟩,
    ⟨189, false, ((mkRat (77571) 200000))⟩,
    ⟨369, false, ((mkRat (259499) 1000000))⟩,
    ⟨368, true, ((mkRat (81627) 250000))⟩,
    ⟨678, true, ((mkRat (2987) 10000))⟩,
    ⟨16, true, ((mkRat (6937) 40000))⟩,
    ⟨37, true, ((mkRat (155351) 1000000))⟩,
    ⟨347, true, ((mkRat (98153) 500000))⟩,
    ⟨349, true, ((mkRat (19801) 100000))⟩,
    ⟨367, true, ((mkRat (66109) 500000))⟩,
    ⟨189, true, ((mkRat (115469) 500000))⟩,
    ⟨489, true, ((mkRat (90721) 500000))⟩,
    ⟨46, true, ((mkRat (11109) 50000))⟩,
    ⟨36, true, ((mkRat (294081) 1000000))⟩,
    ⟨67, true, ((mkRat (220829) 1000000))⟩,
    ⟨168, true, ((mkRat (115481) 500000))⟩,
    ⟨369, true, ((mkRat (29739) 200000))⟩,
    ⟨348, true, ((mkRat (408867) 1000000))⟩,
    ⟨79, true, ((mkRat (60709) 200000))⟩,
    ⟨19, true, ((mkRat (192249) 500000))⟩,
    ⟨37, true, ((mkRat (170839) 1000000))⟩,
    ⟨48, true, ((mkRat (8133) 20000))⟩,
    ⟨49, true, ((mkRat (567793) 1000000))⟩,
    ⟨137, true, ((mkRat (159109) 500000))⟩,
    ⟨348, true, ((mkRat (118113) 250000))⟩,
    ⟨368, true, ((mkRat (66939) 200000))⟩,
    ⟨478, true, ((mkRat (369761) 1000000))⟩,
    ⟨469, true, ((mkRat (151223) 1000000))⟩,
    ⟨679, true, ((mkRat (56389) 500000))⟩,
    ⟨146, true, ((mkRat (56503) 500000))⟩,
    ⟨149, true, ((mkRat (153019) 1000000))⟩,
    ⟨168, false, ((mkRat (103049) 250000))⟩,
    ⟨367, true, ((mkRat (137107) 1000000))⟩,
    ⟨16, true, ((mkRat (178957) 1000000))⟩,
    ⟨39, true, ((mkRat (13219) 31250))⟩,
    ⟨139, true, ((mkRat (75239) 200000))⟩,
    ⟨169, true, ((mkRat (121589) 1000000))⟩,
    ⟨369, true, ((mkRat (152129) 1000000))⟩,
    ⟨17, true, ((mkRat (246393) 500000))⟩,
    ⟨19, true, ((mkRat (196773) 500000))⟩,
    ⟨38, true, ((mkRat (12422) 15625))⟩,
    ⟨134, true, ((mkRat (149503) 500000))⟩,
    ⟨137, true, ((mkRat (323107) 1000000))⟩,
    ⟨138, true, ((mkRat (700133) 1000000))⟩,
    ⟨189, false, ((mkRat (46337) 125000))⟩,
    ⟨369, false, ((mkRat (255983) 1000000))⟩,
    ⟨368, true, ((mkRat (338129) 1000000))⟩,
    ⟨678, true, ((mkRat (301097) 1000000))⟩,
    ⟨18, true, ((mkRat (68101) 250000))⟩,
    ⟨16, true, ((mkRat (183811) 1000000))⟩,
    ⟨347, true, ((mkRat (214861) 1000000))⟩,
    ⟨349, true, ((mkRat (216001) 1000000))⟩,
    ⟨347, false, ((mkRat (358897) 1000000))⟩,
    ⟨367, true, ((mkRat (72111) 500000))⟩,
    ⟨189, true, ((mkRat (61299) 250000))⟩,
    ⟨489, true, ((mkRat (195849) 1000000))⟩,
    ⟨46, true, ((mkRat (2379) 10000))⟩,
    ⟨36, true, ((mkRat (158071) 500000))⟩,
    ⟨67, true, ((mkRat (14893) 62500))⟩,
    ⟨347, true, ((mkRat (215517) 1000000))⟩,
    ⟨168, true, ((mkRat (247523) 1000000))⟩,
    ⟨467, true, ((mkRat (7019) 40000))⟩,
    ⟨369, true, ((mkRat (39249) 250000))⟩,
    ⟨79, true, ((mkRat (312733) 1000000))⟩,
    ⟨19, true, ((mkRat (249) 625))⟩,
    ⟨37, true, ((mkRat (3801) 20000))⟩,
    ⟨48, true, ((mkRat (94047) 200000))⟩,
    ⟨49, true, ((mkRat (73223) 125000))⟩,
    ⟨137, true, ((mkRat (165111) 500000))⟩,
    ⟨138, true, ((mkRat (714391) 1000000))⟩,
    ⟨348, true, ((mkRat (10097) 20000))⟩,
    ⟨368, true, ((mkRat (85749) 250000))⟩,
    ⟨478, true, ((mkRat (48021) 125000))⟩,
    ⟨469, true, ((mkRat (31053) 200000))⟩,
    ⟨679, true, ((mkRat (113641) 1000000))⟩,
    ⟨146, true, ((mkRat (113181) 1000000))⟩,
    ⟨79, false, ((mkRat (5849) 12500))⟩,
    ⟨149, true, ((mkRat (153543) 1000000))⟩,
    ⟨168, false, ((mkRat (80779) 200000))⟩,
    ⟨367, true, ((mkRat (72577) 500000))⟩,
    ⟨89, false, ((mkRat (388833) 1000000))⟩,
    ⟨16, true, ((mkRat (18477) 100000))⟩,
    ⟨689, false, ((mkRat (177623) 1000000))⟩,
    ⟨39, true, ((mkRat (21959) 50000))⟩,
    ⟨139, true, ((mkRat (192903) 500000))⟩,
    ⟨169, true, ((mkRat (124609) 1000000))⟩,
    ⟨369, true, ((mkRat (157917) 1000000))⟩,
    ⟨17, true, ((mkRat (258029) 500000))⟩,
    ⟨19, true, ((mkRat (402379) 1000000))⟩,
    ⟨38, true, ((mkRat (40559) 50000))⟩,
    ⟨134, true, ((mkRat (299181) 1000000))⟩,
    ⟨137, true, ((mkRat (165577) 500000))⟩,
    ⟨138, true, ((mkRat (362001) 500000))⟩,
    ⟨189, false, ((mkRat (72217) 200000))⟩,
    ⟨368, true, ((mkRat (343917) 1000000))⟩,
    ⟨678, true, ((mkRat (7549) 25000))⟩,
    ⟨18, true, ((mkRat (315873) 1000000))⟩,
    ⟨46, true, ((mkRat (10103) 40000))⟩,
    ⟨347, true, ((mkRat (232181) 1000000))⟩,
    ⟨349, true, ((mkRat (230407) 1000000))⟩,
    ⟨347, false, ((mkRat (173937) 500000))⟩,
    ⟨16, true, ((mkRat (194841) 1000000))⟩,
    ⟨367, true, ((mkRat (74359) 500000))⟩,
    ⟨189, true, ((mkRat (3926) 15625))⟩,
    ⟨79, true, ((mkRat (317643) 1000000))⟩,
    ⟨379, false, ((mkRat (33997) 200000))⟩,
    ⟨489, true, ((mkRat (205709) 1000000))⟩,
    ⟨789, true, ((mkRat (96111) 1000000))⟩,
    ⟨36, true, ((mkRat (336021) 1000000))⟩,
    ⟨67, true, ((mkRat (63591) 250000))⟩,
    ⟨168, true, ((mkRat (133963) 500000))⟩,
    ⟨689, true, ((mkRat (47983) 500000))⟩,
    ⟨369, true, ((mkRat (163207) 1000000))⟩,
    ⟨79, true, ((mkRat (2603) 8000))⟩,
    ⟨17, true, ((mkRat (108441) 200000))⟩,
    ⟨37, true, ((mkRat (103357) 500000))⟩,
    ⟨48, true, ((mkRat (502633) 1000000))⟩,
    ⟨49, true, ((mkRat (60019) 100000))⟩,
    ⟨37, false, ((mkRat (84387) 200000))⟩,
    ⟨89, true, ((mkRat (140983) 500000))⟩,
    ⟨78, true, ((mkRat (175863) 250000))⟩,
    ⟨137, true, ((mkRat (167359) 500000))⟩,
    ⟨138, true, ((mkRat (73007) 100000))⟩,
    ⟨348, true, ((mkRat (132279) 250000))⟩,
    ⟨368, true, ((mkRat (352173) 1000000))⟩,
    ⟨469, true, ((mkRat (157789) 1000000))⟩,
    ⟨679, true, ((mkRat (114829) 1000000))⟩,
    ⟨146, true, ((mkRat (56599) 500000))⟩,
    ⟨39, false, ((mkRat (574359) 1000000))⟩,
    ⟨139, false, ((mkRat (116987) 250000))⟩,
    ⟨149, true, ((mkRat (154239) 1000000))⟩,
    ⟨349, false, ((mkRat (298071) 1000000))⟩,
    ⟨489, true, ((mkRat (51599) 250000))⟩,
    ⟨789, true, ((mkRat (19307) 200000))⟩,
    ⟨168, false, ((mkRat (197359) 500000))⟩,
    ⟨367, true, ((mkRat (150647) 1000000))⟩,
    ⟨89, false, ((mkRat (373157) 1000000))⟩,
    ⟨689, false, ((mkRat (84203) 500000))⟩,
    ⟨39, true, ((mkRat (22721) 50000))⟩,
    ⟨139, true, ((mkRat (391147) 1000000))⟩,
    ⟨169, true, ((mkRat (128341) 1000000))⟩,
    ⟨19, true, ((mkRat (208091) 500000))⟩,
    ⟨38, true, ((mkRat (414693) 500000))⟩,
    ⟨78, true, ((mkRat (175969) 250000))⟩,
    ⟨134, true, ((mkRat (149599) 500000))⟩,
    ⟨137, true, ((mkRat (336647) 1000000))⟩,
    ⟨138, true, ((mkRat (735411) 1000000))⟩,
    ⟨189, false, ((mkRat (11117) 31250))⟩,
    ⟨348, true, ((mkRat (529803) 1000000))⟩,
    ⟨478, true, ((mkRat (395931) 1000000))⟩,
    ⟨678, true, ((mkRat (30733) 100000))⟩,
    ⟨13, true, ((mkRat (433077) 1000000))⟩,
    ⟨18, true, ((mkRat (347521) 1000000))⟩,
    ⟨46, true, ((mkRat (5497) 20000))⟩,
    ⟨347, true, ((mkRat (122743) 500000))⟩,
    ⟨349, true, ((mkRat (242057) 1000000))⟩,
    ⟨347, false, ((mkRat (336253) 1000000))⟩,
    ⟨16, true, ((mkRat (218833) 1000000))⟩,
    ⟨367, true, ((mkRat (77693) 500000))⟩,
    ⟨189, true, ((mkRat (259411) 1000000))⟩,
    ⟨79, true, ((mkRat (82261) 250000))⟩,
    ⟨489, true, ((mkRat (216013) 1000000))⟩,
    ⟨789, true, ((mkRat (49467) 500000))⟩,
    ⟨36, true, ((mkRat (351717) 1000000))⟩,
    ⟨67, true, ((mkRat (54417) 200000))⟩,
    ⟨168, true, ((mkRat (57469) 200000))⟩,
    ⟨689, true, ((mkRat (98997) 1000000))⟩,
    ⟨369, true, ((mkRat (168833) 1000000))⟩,
    ⟨79, true, ((mkRat (336799) 1000000))⟩,
    ⟨17, true, ((mkRat (291959) 500000))⟩,
    ⟨37, true, ((mkRat (220019) 1000000))⟩,
    ⟨48, true, ((mkRat (263793) 500000))⟩,
    ⟨49, true, ((mkRat (307403) 500000))⟩,
    ⟨89, true, ((mkRat (284997) 1000000))⟩,
    ⟨78, true, ((mkRat (72073) 100000))⟩,
    ⟨137, true, ((mkRat (170693) 500000))⟩,
    ⟨138, true, ((mkRat (371779) 500000))⟩,
    ⟨348, true, ((mkRat (55107) 100000))⟩,
    ⟨368, true, ((mkRat (36083) 100000))⟩,
    ⟨469, true, ((mkRat (20063) 125000))⟩,
    ⟨679, true, ((mkRat (57951) 500000))⟩,
    ⟨39, false, ((mkRat (8927) 15625))⟩,
    ⟨139, false, ((mkRat (231521) 500000))⟩,
    ⟨149, true, ((mkRat (77451) 500000))⟩,
    ⟨349, false, ((mkRat (296009) 1000000))⟩,
    ⟨489, true, ((mkRat (217121) 1000000))⟩,
    ⟨168, false, ((mkRat (386061) 1000000))⟩,
    ⟨367, true, ((mkRat (78481) 500000))⟩,
    ⟨89, false, ((mkRat (72723) 200000))⟩,
    ⟨146, true, ((mkRat (114039) 1000000))⟩,
    ⟨689, false, ((mkRat (159917) 1000000))⟩,
    ⟨39, true, ((mkRat (469501) 1000000))⟩,
    ⟨139, true, ((mkRat (79427) 200000))⟩,
    ⟨169, true, ((mkRat (1321) 10000))⟩,
    ⟨19, true, ((mkRat (443933) 1000000))⟩,
    ⟨38, true, ((mkRat (423749) 500000))⟩,
    ⟨134, true, ((mkRat (300039) 1000000))⟩,
    ⟨137, true, ((mkRat (171481) 500000))⟩,
    ⟨138, true, ((mkRat (374773) 500000))⟩,
    ⟨189, false, ((mkRat (87439) 250000))⟩,
    ⟨348, true, ((mkRat (276089) 500000))⟩,
    ⟨478, true, ((mkRat (81811) 200000))⟩,
    ⟨678, true, ((mkRat (313833) 1000000))⟩,
    ⟨18, true, ((mkRat (385671) 1000000))⟩,
    ⟨46, true, ((mkRat (292183) 1000000))⟩,
    ⟨347, true, ((mkRat (2587) 10000))⟩,
    ⟨349, true, ((mkRat (2541) 10000))⟩,
    ⟨347, false, ((mkRat (324997) 1000000))⟩,
    ⟨16, true, ((mkRat (30491) 125000))⟩,
    ⟨367, true, ((mkRat (81261) 500000))⟩,
    ⟨189, true, ((mkRat (135183) 500000))⟩,
    ⟨79, true, ((mkRat (340667) 1000000))⟩,
    ⟨489, true, ((mkRat (22683) 100000))⟩,
    ⟨789, true, ((mkRat (25461) 250000))⟩,
    ⟨36, true, ((mkRat (184881) 500000))⟩,
    ⟨67, true, ((mkRat (289247) 1000000))⟩,
    ⟨146, true, ((mkRat (118859) 1000000))⟩,
    ⟨467, true, ((mkRat (18627) 100000))⟩,
    ⟨347, true, ((mkRat (65047) 250000))⟩,
    ⟨168, true, ((mkRat (12363) 40000))⟩,
    ⟨169, true, ((mkRat (133337) 1000000))⟩,
    ⟨689, true, ((mkRat (102591) 1000000))⟩,
    ⟨369, true, ((mkRat (21757) 125000))⟩,
    ⟨79, true, ((mkRat (69453) 200000))⟩,
    ⟨17, true, ((mkRat (25047) 40000))⟩,
    ⟨37, true, ((mkRat (234721) 1000000))⟩,
    ⟨48, true, ((mkRat (549961) 1000000))⟩,
    ⟨49, true, ((mkRat (15747) 25000))⟩,
    ⟨89, true, ((mkRat (288591) 1000000))⟩,
    ⟨78, true, ((mkRat (7377) 10000))⟩,
    ⟨134, true, ((mkRat (304859) 1000000))⟩,
    ⟨137, true, ((mkRat (174261) 500000))⟩,
    ⟨139, true, ((mkRat (400393) 1000000))⟩,
    ⟨138, true, ((mkRat (763759) 1000000))⟩,
    ⟨189, false, ((mkRat (173249) 500000))⟩,
    ⟨348, true, ((mkRat (57393) 100000))⟩,
    ⟨368, true, ((mkRat (369647) 1000000))⟩,
    ⟨679, true, ((mkRat (23377) 200000))⟩,
    ⟨39, false, ((mkRat (283867) 500000))⟩,
    ⟨149, true, ((mkRat (39351) 250000))⟩,
    ⟨349, false, ((mkRat (293563) 1000000))⟩,
    ⟨489, true, ((mkRat (57087) 250000))⟩,
    ⟨146, true, ((mkRat (30621) 250000))⟩,
    ⟨168, false, ((mkRat (94311) 250000))⟩,
    ⟨367, true, ((mkRat (81843) 500000))⟩,
    ⟨689, false, ((mkRat (73199) 500000))⟩,
    ⟨89, false, ((mkRat (17447) 50000))⟩,
    ⟨39, true, ((mkRat (243009) 500000))⟩,
    ⟨139, true, ((mkRat (406991) 1000000))⟩,
    ⟨169, true, ((mkRat (137807) 1000000))⟩,
    ⟨369, true, ((mkRat (87111) 500000))⟩,
    ⟨19, true, ((mkRat (94947) 200000))⟩,
    ⟨38, true, ((mkRat (867609) 1000000))⟩,
    ⟨134, true, ((mkRat (77121) 250000))⟩,
    ⟨137, true, ((mkRat (174843) 500000))⟩,
    ⟨138, true, ((mkRat (385861) 500000))⟩,
    ⟨189, false, ((mkRat (3399) 10000))⟩,
    ⟨348, true, ((mkRat (71931) 125000))⟩,
    ⟨368, true, ((mkRat (369813) 1000000))⟩,
    ⟨478, true, ((mkRat (52899) 125000))⟩,
    ⟨678, true, ((mkRat (8033) 25000))⟩,
    ⟨18, true, ((mkRat (424623) 1000000))⟩,
    ⟨39, true, ((mkRat (245093) 500000))⟩,
    ⟨79, false, ((mkRat (213449) 500000))⟩,
    ⟨46, true, ((mkRat (78613) 250000))⟩,
    ⟨347, true, ((mkRat (17109) 62500))⟩,
    ⟨478, false, ((mkRat (100887) 200000))⟩,
    ⟨349, true, ((mkRat (66963) 250000))⟩,
    ⟨47, true, ((mkRat (221849) 250000))⟩,
    ⟨347, false, ((mkRat (313443) 1000000))⟩,
    ⟨49, false, ((mkRat (28849) 40000))⟩,
    ⟨16, true, ((mkRat (283883) 1000000))⟩,
    ⟨367, true, ((mkRat (170381) 1000000))⟩,
    ⟨379, false, ((mkRat (126189) 1000000))⟩,
    ⟨189, true, ((mkRat (284647) 1000000))⟩,
    ⟨79, true, ((mkRat (177417) 500000))⟩,
    ⟨489, true, ((mkRat (119667) 500000))⟩,
    ⟨789, true, ((mkRat (52699) 500000))⟩,
    ⟨179, true, ((mkRat (89399) 500000))⟩,
    ⟨139, true, ((mkRat (10237) 25000))⟩,
    ⟨36, true, ((mkRat (400861) 1000000))⟩,
    ⟨67, true, ((mkRat (31333) 100000))⟩,
    ⟨146, true, ((mkRat (62847) 500000))⟩,
    ⟨467, true, ((mkRat (19779) 100000))⟩,
    ⟨347, true, ((mkRat (34647) 125000))⟩,
    ⟨168, true, ((mkRat (66719) 200000))⟩,
    ⟨136, false, ((mkRat (12533) 100000))⟩,
    ⟨169, true, ((mkRat (3609) 25000))⟩,
    ⟨369, true, ((mkRat (182607) 1000000))⟩,
    ⟨478, true, ((mkRat (21419) 50000))⟩,
    ⟨689, true, ((mkRat (21709) 200000))⟩,
    ⟨178, true, ((mkRat (289717) 500000))⟩,
    ⟨79, true, ((mkRat (358591) 1000000))⟩,
    ⟨13, true, ((mkRat (279707) 500000))⟩,
    ⟨19, true, ((mkRat (521243) 1000000))⟩,
    ⟨37, true, ((mkRat (251709) 1000000))⟩,
    ⟨48, true, ((mkRat (573231) 1000000))⟩,
    ⟨49, true, ((mkRat (323613) 500000))⟩,
    ⟨39, true, ((mkRat (98747) 200000))⟩,
    ⟨37, false, ((mkRat (83833) 250000))⟩,
    ⟨38, true, ((mkRat (437663) 500000))⟩,
    ⟨89, true, ((mkRat (58909) 200000))⟩,
    ⟨134, true, ((mkRat (155847) 500000))⟩,
    ⟨137, true, ((mkRat (356381) 1000000))⟩,
    ⟨139, true, ((mkRat (419967) 1000000))⟩,
    ⟨378, true, ((mkRat (23981) 250000))⟩,
    ⟨138, true, ((mkRat (398807) 500000))⟩,
    ⟨189, false, ((mkRat (81731) 250000))⟩,
    ⟨348, true, ((mkRat (300093) 500000))⟩,
    ⟨368, true, ((mkRat (48019) 125000))⟩,
    ⟨39, false, ((mkRat (28089) 50000))⟩,
    ⟨139, false, ((mkRat (221109) 500000))⟩,
    ⟨149, true, ((mkRat (160853) 1000000))⟩,
    ⟨349, false, ((mkRat (289511) 1000000))⟩,
    ⟨489, true, ((mkRat (121187) 500000))⟩,
    ⟨367, true, ((mkRat (21703) 125000))⟩,
    ⟨16, true, ((mkRat (292237) 1000000))⟩,
    ⟨146, true, ((mkRat (135579) 1000000))⟩,
    ⟨689, false, ((mkRat (121089) 1000000))⟩,
    ⟨39, true, ((mkRat (25599) 50000))⟩,
    ⟨139, true, ((mkRat (422751) 1000000))⟩,
    ⟨169, true, ((mkRat (146253) 1000000))⟩,
    ⟨369, true, ((mkRat (23177) 125000))⟩,
    ⟨17, true, ((mkRat (698567) 1000000))⟩,
    ⟨38, true, ((mkRat (35981) 40000))⟩,
    ⟨134, true, ((mkRat (321579) 1000000))⟩,
    ⟨137, true, ((mkRat (44953) 125000))⟩,
    ⟨189, false, ((mkRat (16207) 50000))⟩,
    ⟨139, true, ((mkRat (424669) 1000000))⟩,
    ⟨369, false, ((mkRat (40593) 200000))⟩,
    ⟨348, true, ((mkRat (301613) 500000))⟩,
    ⟨13, true, ((mkRat (604829) 1000000))⟩,
    ⟨39, true, ((mkRat (521793) 1000000))⟩,
    ⟨347, true, ((mkRat (36877) 125000))⟩,
    ⟨347, false, ((mkRat (298953) 1000000))⟩,
    ⟨147, true, ((mkRat (66803) 250000))⟩,
    ⟨179, true, ((mkRat (194999) 1000000))⟩,
    ⟨19, true, ((mkRat (570581) 1000000))⟩,
    ⟨189, true, ((mkRat (317113) 1000000))⟩,
    ⟨19, false, ((mkRat (24521) 40000))⟩,
    ⟨689, true, ((mkRat (118379) 1000000))⟩,
    ⟨369, false, ((mkRat (201587) 1000000))⟩,
    ⟨139, false, ((mkRat (437079) 1000000))⟩,
    ⟨137, false, ((mkRat (358079) 1000000))⟩]
theorem ppmp_node_rmpmpEndRecords_eq : ppmp_node_rmpmpEndRecords = ppmp_node_rmpmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmpmpEndArea0_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea1_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea2_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea3_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea4_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea5_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea6_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea7_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea8_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea9_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea10_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea11_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea12_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea13_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea14_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea15_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea16_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (192,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea17_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (204,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea18_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (216,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea19_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (228,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea20_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (240,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea21_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (252,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea22_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (264,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea23_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (276,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea24_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (288,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea25_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (300,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea26_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (312,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea27_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (324,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea28_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (336,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea29_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (348,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea30_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (360,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea31_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (372,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea32_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (384,12) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea33_checked :
    ppmp_node_rmpmpEnd.area.checkSlice .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 ppmp_node_rmpmpEndRecords (396,5) = true := by
  decide +kernel

theorem ppmp_node_rmpmpEndArea_checked :
    ppmp_node_rmpmpEnd.area.check .ppmp ppmp_node_rmpmpEndInput ppmp_node_rmpmpEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmpmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 5)] ppmp_node_rmpmpEndRecords_eq (by decide +kernel) ppmp_node_rmpmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmpmpEndArea0_checked, ppmp_node_rmpmpEndArea1_checked, ppmp_node_rmpmpEndArea2_checked, ppmp_node_rmpmpEndArea3_checked, ppmp_node_rmpmpEndArea4_checked, ppmp_node_rmpmpEndArea5_checked, ppmp_node_rmpmpEndArea6_checked, ppmp_node_rmpmpEndArea7_checked, ppmp_node_rmpmpEndArea8_checked, ppmp_node_rmpmpEndArea9_checked, ppmp_node_rmpmpEndArea10_checked, ppmp_node_rmpmpEndArea11_checked, ppmp_node_rmpmpEndArea12_checked, ppmp_node_rmpmpEndArea13_checked, ppmp_node_rmpmpEndArea14_checked, ppmp_node_rmpmpEndArea15_checked, ppmp_node_rmpmpEndArea16_checked, ppmp_node_rmpmpEndArea17_checked, ppmp_node_rmpmpEndArea18_checked, ppmp_node_rmpmpEndArea19_checked, ppmp_node_rmpmpEndArea20_checked, ppmp_node_rmpmpEndArea21_checked, ppmp_node_rmpmpEndArea22_checked, ppmp_node_rmpmpEndArea23_checked, ppmp_node_rmpmpEndArea24_checked, ppmp_node_rmpmpEndArea25_checked, ppmp_node_rmpmpEndArea26_checked, ppmp_node_rmpmpEndArea27_checked, ppmp_node_rmpmpEndArea28_checked, ppmp_node_rmpmpEndArea29_checked, ppmp_node_rmpmpEndArea30_checked, ppmp_node_rmpmpEndArea31_checked, ppmp_node_rmpmpEndArea32_checked, ppmp_node_rmpmpEndArea33_checked]

theorem ppmp_node_rmpmpEnd_checked : ppmp_node_rmpmpEnd.check .ppmp ppmp_node_rmpmpEndInput (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rmpmpEndSigns_checked ppmp_node_rmpmpEndArea_checked
  rw [← ppmp_node_rmpmpEndRecords_eq]
  decide +kernel

def ppmp_node_rmpmp : Branch :=
  .area ppmp_node_rmpmpEnd

theorem ppmp_node_rmpmp_checked : ppmp_node_rmpmp.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))) = true := by
  change ppmp_node_rmpmpEnd.check .ppmp ppmp_node_rmpmpEndInput (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))) = true
  rw [ppmp_node_rmpmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
