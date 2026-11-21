module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmpm of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmmpmEnd : AreaLeaf :=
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
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨0, 6, 9, .quad (3, 7, 8, 4), 4, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨6, 0, 1, 8, 9⟩ ((6, 8, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (410373) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 9) false, ((mkRat (150080382441) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (189421607373) 200000000000))),
    (.floor (0, 3, 8) true, ((mkRat (488358209683) 1000000000000))),
    (.floor (0, 4, 7) false, ((mkRat (127621758179) 200000000000))),
    (.cost (0, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 9) false, ((mkRat (16835285477) 100000000000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (10940837993) 50000000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (197321611703) 250000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15468474559) 15625000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (59332811023) 62500000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (104117748943) 125000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (60785937631) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (93999396997) 125000000000))),
    (.cap (0, 8, 9) true .box, ((mkRat (92706262827) 200000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (33609508979) 50000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (80752424081) 125000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (257743011129) 500000000000)))], #[⟨.relation (.fan (0, 4, 8) 9), [28, 21, 11], ⟨areaIndex (0, 4, 9), false, ((mkRat (94999) 250000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [32, 20, 21], ⟨areaIndex (7, 8, 9), false, ((mkRat (329487) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [5, 1, 7, 0, 24], ⟨areaIndex (0, 1, 8), true, ((mkRat (333557) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 8, 9⟩), [35, 10, 2, 9, 29], ⟨areaIndex (0, 1, 6), true, ((mkRat (97033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 8, 9⟩), [4, 11, 5, 8, 28], ⟨areaIndex (0, 3, 9), true, ((mkRat (5759) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 8, 9⟩), [5, 10, 37, 9, 29], ⟨areaIndex (0, 3, 6), true, ((mkRat (190417) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 8, 9⟩), [7, 10, 8, 9, 29], ⟨areaIndex (0, 4, 6), true, ((mkRat (173017) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [15, 4, 16, 3, 30], ⟨areaIndex (0, 3, 7), true, ((mkRat (71951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [17, 40, 19, 4, 25], ⟨areaIndex (3, 4, 7), true, ((mkRat (67537) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [18, 1, 14, 4, 33], ⟨areaIndex (1, 3, 4), true, ((mkRat (50911) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [41, 8, 20, 4, 27], ⟨areaIndex (3, 4, 9), true, ((mkRat (56973) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [43, 7, 21, 4, 33], ⟨areaIndex (3, 4, 8), true, ((mkRat (219949) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [43, 7, 21, 4, 31], ⟨areaIndex (0, 4, 9), true, ((mkRat (258753) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [31, 33, 21, 4, 7], ⟨areaIndex (3, 4, 9), false, ((mkRat (226807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [20, 7, 21, 6, 33], ⟨areaIndex (4, 7, 8), true, ((mkRat (326019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [19, 7, 47, 5, 31], ⟨areaIndex (0, 7, 8), true, ((mkRat (346361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [47, 11, 21, 48, 28], ⟨areaIndex (7, 8, 9), true, ((mkRat (10237) 62500))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [42, 9, 13, 5, 12, 7, 23], ⟨areaIndex (3, 4, 6), true, ((mkRat (42327) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [44, 36, 7, 12, 5, 13, 24], ⟨areaIndex (1, 6, 8), true, ((mkRat (38547) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [9, 43, 11, 50, 10, 44, 24], ⟨areaIndex (6, 8, 9), true, ((mkRat (99743) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [40, 21, 19, 45, 5, 20, 46], ⟨areaIndex (0, 7, 8), true, ((mkRat (365351) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [42, 24, 22], ⟨areaIndex (0, 1, 3), false, ((mkRat (190849) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [51, 36, 9], ⟨areaIndex (0, 1, 8), true, ((mkRat (344221) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [31, 24, 7], ⟨areaIndex (0, 3, 8), false, ((mkRat (471001) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [44, 4, 28], ⟨areaIndex (0, 3, 8), true, ((mkRat (63501) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [43, 4, 33], ⟨areaIndex (0, 3, 9), true, ((mkRat (340529) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [32, 27, 7], ⟨areaIndex (0, 7, 8), false, ((mkRat (397031) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [21, 28, 45], ⟨areaIndex (0, 8, 9), false, ((mkRat (400243) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [9, 10, 52], ⟨areaIndex (0, 8, 9), true, ((mkRat (285743) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [20, 21, 49], ⟨areaIndex (4, 7, 8), true, ((mkRat (10931) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [54, 12, 38, 36, 45, 14, 43], ⟨areaIndex (4, 6, 9), true, ((mkRat (27821) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [24, 50, 39, 38, 58, 43], ⟨areaIndex (3, 6, 9), true, ((mkRat (17299) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [26, 64, 10, 38, 1, 42, 14], ⟨areaIndex (1, 4, 6), true, ((mkRat (55519) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 1, true⟩, [28, 21, 61, 45, 1, 55], ⟨areaIndex (0, 1, 9), true, ((mkRat (7689) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [28, 21, 61, 45, 28], ⟨areaIndex (0, 4, 9), false, ((mkRat (373253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [28, 21, 61, 45, 4, 31], ⟨areaIndex (3, 4, 9), false, ((mkRat (101761) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [28, 21, 61, 45, 57, 44], ⟨areaIndex (3, 8, 9), true, ((mkRat (61421) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [28, 21, 61, 45, 53, 62], ⟨areaIndex (7, 8, 9), true, ((mkRat (178097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 0, 1, true⟩, [60, 52, 10, 9, 55, 66], ⟨areaIndex (0, 1, 6), true, ((mkRat (57857) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 0, 3, false⟩, [60, 52, 10, 9, 57, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (1529) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 0, 4, true⟩, [60, 52, 10, 9, 7, 45], ⟨areaIndex (0, 4, 6), true, ((mkRat (11069) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 7, true⟩, [32, 70, 21, 20, 27, 59], ⟨areaIndex (0, 7, 9), false, ((mkRat (152981) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 8, true⟩, [32, 70, 21, 20, 31, 19], ⟨areaIndex (3, 8, 9), false, ((mkRat (198071) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [12, 72, 71], ⟨areaIndex (0, 1, 3), true, ((mkRat (257257) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [43, 69, 21], ⟨areaIndex (3, 4, 8), true, ((mkRat (45263) 100000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [20, 21, 70], ⟨areaIndex (4, 7, 8), true, ((mkRat (364097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [72, 1, 73, 76, 24], ⟨areaIndex (0, 1, 6), true, ((mkRat (71891) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [15, 4, 41, 3, 30], ⟨areaIndex (0, 3, 7), true, ((mkRat (149723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [77, 80, 19, 4, 56], ⟨areaIndex (3, 4, 7), true, ((mkRat (33089) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [43, 1, 14, 4, 67], ⟨areaIndex (1, 3, 4), true, ((mkRat (264373) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [81, 45, 20, 4, 27], ⟨areaIndex (3, 4, 9), true, ((mkRat (134581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [83, 7, 21, 4, 67], ⟨areaIndex (3, 4, 8), true, ((mkRat (121553) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [83, 7, 21, 4, 31], ⟨areaIndex (0, 4, 9), true, ((mkRat (7023) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [19, 7, 78, 57, 31], ⟨areaIndex (0, 7, 8), true, ((mkRat (457799) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [78, 61, 21, 86, 28], ⟨areaIndex (7, 8, 9), true, ((mkRat (38993) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [83, 61, 21, 58, 67], ⟨areaIndex (3, 8, 9), true, ((mkRat (272721) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [82, 9, 65, 57, 12, 7, 23], ⟨areaIndex (3, 4, 6), true, ((mkRat (202257) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 9), [89, 61, 63, 57, 83, 9, 28], ⟨areaIndex (3, 6, 9), true, ((mkRat (187469) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [84, 79, 7, 12, 57, 65, 24], ⟨areaIndex (1, 6, 8), true, ((mkRat (103517) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [9, 83, 61, 89, 10, 84, 24], ⟨areaIndex (6, 8, 9), true, ((mkRat (14587) 125000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [80, 21, 19, 85, 57, 20, 68], ⟨areaIndex (0, 7, 8), true, ((mkRat (486953) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [82, 24, 22], ⟨areaIndex (0, 1, 3), false, ((mkRat (944427) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [91, 79, 9], ⟨areaIndex (0, 1, 8), true, ((mkRat (55477) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [84, 4, 28], ⟨areaIndex (0, 3, 8), true, ((mkRat (170331) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [83, 4, 67], ⟨areaIndex (0, 3, 9), true, ((mkRat (177109) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [21, 28, 85], ⟨areaIndex (0, 8, 9), false, ((mkRat (94519) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [9, 10, 92], ⟨areaIndex (0, 8, 9), true, ((mkRat (37837) 125000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [74, 99, 34], ⟨areaIndex (0, 7, 8), false, ((mkRat (49481) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [83, 88, 21], ⟨areaIndex (3, 4, 8), true, ((mkRat (250151) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [20, 21, 87], ⟨areaIndex (4, 7, 8), true, ((mkRat (76193) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [94, 12, 72, 79, 85, 14, 83], ⟨areaIndex (4, 6, 9), true, ((mkRat (23567) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [26, 90, 10, 72, 1, 82, 14], ⟨areaIndex (1, 4, 6), true, ((mkRat (56067) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 1, true⟩, [28, 21, 99, 85, 1, 95], ⟨areaIndex (0, 1, 9), true, ((mkRat (203229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [28, 21, 99, 85, 28], ⟨areaIndex (0, 4, 9), false, ((mkRat (3563) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [28, 21, 99, 85, 4, 31], ⟨areaIndex (3, 4, 9), false, ((mkRat (94479) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [28, 21, 99, 85, 96, 101], ⟨areaIndex (3, 8, 9), true, ((mkRat (285643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [28, 21, 99, 85, 93, 102], ⟨areaIndex (7, 8, 9), true, ((mkRat (213569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 0, 1, true⟩, [98, 92, 10, 9, 95, 105], ⟨areaIndex (0, 1, 6), true, ((mkRat (159161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 0, 3, false⟩, [98, 92, 10, 9, 96, 97], ⟨areaIndex (0, 3, 6), true, ((mkRat (10683) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 0, 4, true⟩, [98, 92, 10, 9, 7, 85], ⟨areaIndex (0, 4, 6), true, ((mkRat (239813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 7, true⟩, [32, 109, 21, 20, 27, 100], ⟨areaIndex (0, 7, 9), false, ((mkRat (382239) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [12, 111, 110], ⟨areaIndex (0, 1, 3), true, ((mkRat (594017) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [83, 108, 21], ⟨areaIndex (3, 4, 8), true, ((mkRat (64153) 125000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [20, 21, 109], ⟨areaIndex (4, 7, 8), true, ((mkRat (399569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 6⟩), [111, 1, 112, 114, 24], ⟨areaIndex (0, 1, 6), true, ((mkRat (22001) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [15, 4, 81, 3, 30], ⟨areaIndex (0, 3, 7), true, ((mkRat (6157) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [115, 118, 19, 4, 56], ⟨areaIndex (3, 4, 7), true, ((mkRat (35473) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [83, 1, 14, 4, 106], ⟨areaIndex (1, 3, 4), true, ((mkRat (141169) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [119, 85, 20, 4, 27], ⟨areaIndex (3, 4, 9), true, ((mkRat (28359) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [121, 7, 21, 4, 106], ⟨areaIndex (3, 4, 8), true, ((mkRat (261699) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [121, 7, 21, 4, 31], ⟨areaIndex (0, 4, 9), true, ((mkRat (28867) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [19, 7, 116, 96, 31], ⟨areaIndex (0, 7, 8), true, ((mkRat (16291) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [116, 99, 21, 124, 28], ⟨areaIndex (7, 8, 9), true, ((mkRat (225307) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [121, 99, 21, 97, 106], ⟨areaIndex (3, 8, 9), true, ((mkRat (2443) 8000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [120, 9, 104, 96, 12, 7, 23], ⟨areaIndex (3, 4, 6), true, ((mkRat (42367) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 9), [127, 99, 103, 96, 121, 9, 28], ⟨areaIndex (3, 6, 9), true, ((mkRat (41913) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [9, 121, 99, 127, 10, 122, 24], ⟨areaIndex (6, 8, 9), true, ((mkRat (127259) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [118, 21, 19, 123, 96, 20, 107], ⟨areaIndex (0, 7, 8), true, ((mkRat (276581) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [120, 24, 22], ⟨areaIndex (0, 1, 3), false, ((mkRat (463231) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [122, 4, 28], ⟨areaIndex (0, 3, 8), true, ((mkRat (71851) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [121, 4, 106], ⟨areaIndex (0, 3, 9), true, ((mkRat (732603) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [75, 26, 99], ⟨areaIndex (0, 3, 8), false, ((mkRat (231597) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [21, 28, 123], ⟨areaIndex (0, 8, 9), false, ((mkRat (185163) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [9, 10, 129], ⟨areaIndex (0, 8, 9), true, ((mkRat (313259) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [113, 136, 34], ⟨areaIndex (0, 7, 8), false, ((mkRat (390353) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [121, 126, 21], ⟨areaIndex (3, 4, 8), true, ((mkRat (54017) 100000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [20, 21, 125], ⟨areaIndex (4, 7, 8), true, ((mkRat (411307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [131, 12, 111, 117, 123, 14, 121], ⟨areaIndex (4, 6, 9), true, ((mkRat (121911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [26, 128, 10, 111, 1, 120, 14], ⟨areaIndex (1, 4, 6), true, ((mkRat (5707) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [28, 21, 136, 123, 28], ⟨areaIndex (0, 4, 9), false, ((mkRat (345737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [28, 21, 136, 123, 4, 31], ⟨areaIndex (3, 4, 9), false, ((mkRat (44971) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [28, 21, 136, 123, 132, 138], ⟨areaIndex (3, 8, 9), true, ((mkRat (313877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [28, 21, 136, 123, 130, 139], ⟨areaIndex (7, 8, 9), true, ((mkRat (59937) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 0, 3, false⟩, [135, 129, 10, 9, 132, 133], ⟨areaIndex (0, 3, 6), true, ((mkRat (182209) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 3, 4, true⟩, [135, 129, 10, 9, 24, 138, 121], ⟨areaIndex (3, 4, 6), false, ((mkRat (80373) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 7, true⟩, [32, 145, 21, 20, 27, 137], ⟨areaIndex (0, 7, 9), false, ((mkRat (11914) 15625))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [21, 123, 136], ⟨areaIndex (0, 4, 8), true, ((mkRat (694929) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [121, 144, 21], ⟨areaIndex (3, 4, 8), true, ((mkRat (8573) 15625))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [20, 21, 145], ⟨areaIndex (4, 7, 8), true, ((mkRat (106437) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 8, 9⟩), [149, 10, 123, 9, 135], ⟨areaIndex (0, 4, 6), true, ((mkRat (247011) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [15, 4, 119, 3, 30], ⟨areaIndex (0, 3, 7), true, ((mkRat (6223) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [150, 153, 19, 4, 134], ⟨areaIndex (3, 4, 7), true, ((mkRat (93611) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [121, 1, 14, 4, 142], ⟨areaIndex (1, 3, 4), true, ((mkRat (36613) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [154, 123, 20, 4, 27], ⟨areaIndex (3, 4, 9), true, ((mkRat (73067) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [156, 149, 21, 4, 31], ⟨areaIndex (0, 4, 9), true, ((mkRat (293541) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 4⟩), [12, 152, 141, 146, 147], ⟨areaIndex (0, 1, 6), true, ((mkRat (100417) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [19, 149, 151, 132, 31], ⟨areaIndex (0, 7, 8), true, ((mkRat (286781) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [151, 136, 21, 159, 28], ⟨areaIndex (7, 8, 9), true, ((mkRat (248287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [156, 136, 21, 133, 142], ⟨areaIndex (3, 8, 9), true, ((mkRat (329469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 8⟩), [21, 10, 140, 136, 142], ⟨areaIndex (6, 8, 9), true, ((mkRat (67737) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [155, 9, 141, 132, 12, 149, 23], ⟨areaIndex (3, 4, 6), true, ((mkRat (220299) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 9), [163, 136, 140, 132, 156, 9, 28], ⟨areaIndex (3, 6, 9), true, ((mkRat (9053) 40000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [153, 21, 19, 157, 132, 20, 143], ⟨areaIndex (0, 7, 8), true, ((mkRat (301831) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [155, 24, 22], ⟨areaIndex (0, 1, 3), false, ((mkRat (114487) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [154, 4, 27], ⟨areaIndex (0, 3, 7), true, ((mkRat (32351) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [150, 4, 28], ⟨areaIndex (0, 3, 8), true, ((mkRat (92973) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [156, 4, 142], ⟨areaIndex (0, 3, 9), true, ((mkRat (149501) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [75, 26, 136], ⟨areaIndex (0, 3, 8), false, ((mkRat (36633) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [21, 157, 136], ⟨areaIndex (0, 4, 8), true, ((mkRat (3499) 5000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [21, 28, 157], ⟨areaIndex (0, 8, 9), false, ((mkRat (73091) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [9, 10, 162], ⟨areaIndex (0, 8, 9), true, ((mkRat (160737) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [148, 173, 34], ⟨areaIndex (0, 7, 8), false, ((mkRat (770509) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [156, 161, 21], ⟨areaIndex (3, 4, 8), true, ((mkRat (568603) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [20, 21, 160], ⟨areaIndex (4, 7, 8), true, ((mkRat (434287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [166, 12, 146, 158, 157, 14, 156], ⟨areaIndex (4, 6, 9), true, ((mkRat (125013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [26, 164, 10, 146, 1, 155, 14], ⟨areaIndex (1, 4, 6), true, ((mkRat (115319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [28, 21, 173, 157, 28], ⟨areaIndex (0, 4, 9), false, ((mkRat (168761) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [28, 21, 173, 157, 4, 31], ⟨areaIndex (3, 4, 9), false, ((mkRat (86413) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [28, 21, 173, 157, 167, 154, 19], ⟨areaIndex (3, 7, 9), true, ((mkRat (70891) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [28, 21, 173, 157, 168, 175], ⟨areaIndex (3, 8, 9), true, ((mkRat (335059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [28, 21, 173, 157, 165, 176], ⟨areaIndex (7, 8, 9), true, ((mkRat (26031) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 3, 4, true⟩, [172, 162, 10, 9, 24, 175, 156], ⟨areaIndex (3, 4, 6), false, ((mkRat (152121) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [31, 21, 182, 156, 24, 170], ⟨areaIndex (0, 3, 9), false, ((mkRat (207673) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [31, 21, 182, 156, 4, 171], ⟨areaIndex (0, 4, 9), true, ((mkRat (294643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 7, true⟩, [32, 183, 21, 20, 27, 174], ⟨areaIndex (0, 7, 9), false, ((mkRat (47541) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [21, 186, 173], ⟨areaIndex (0, 4, 8), true, ((mkRat (709117) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [28, 21, 186], ⟨areaIndex (0, 8, 9), false, ((mkRat (364353) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [156, 182, 21], ⟨areaIndex (3, 4, 8), true, ((mkRat (574193) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [20, 21, 183], ⟨areaIndex (4, 7, 8), true, ((mkRat (44631) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 8, 9⟩), [168, 10, 169, 9, 189], ⟨areaIndex (0, 3, 6), true, ((mkRat (380647) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 8, 9⟩), [188, 10, 186, 9, 189], ⟨areaIndex (0, 4, 6), true, ((mkRat (128103) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [190, 167, 19, 4, 170], ⟨areaIndex (3, 4, 7), true, ((mkRat (197591) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [156, 1, 14, 4, 179], ⟨areaIndex (1, 3, 4), true, ((mkRat (301229) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [194, 188, 191, 4, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (578689) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [194, 188, 191, 4, 31], ⟨areaIndex (0, 4, 7), true, ((mkRat (87121) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [31, 27, 194, 188, 4], ⟨areaIndex (4, 7, 8), false, ((mkRat (515451) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [194, 186, 20, 4, 27], ⟨areaIndex (3, 4, 9), true, ((mkRat (6017) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [199, 188, 21, 4, 31], ⟨areaIndex (0, 4, 9), true, ((mkRat (301461) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [194, 14, 20, 195, 180], ⟨areaIndex (1, 4, 7), true, ((mkRat (268421) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 4⟩), [12, 193, 178, 192, 184], ⟨areaIndex (0, 1, 6), true, ((mkRat (44519) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [19, 197, 191, 167, 174], ⟨areaIndex (3, 4, 7), true, ((mkRat (198849) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 7⟩), [19, 188, 191, 168, 31], ⟨areaIndex (0, 7, 8), true, ((mkRat (123187) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [181, 200, 20, 169, 180], ⟨areaIndex (0, 7, 9), true, ((mkRat (649553) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [199, 173, 21, 169, 179], ⟨areaIndex (3, 8, 9), true, ((mkRat (174619) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [75, 179, 199, 173, 169], ⟨areaIndex (4, 8, 9), false, ((mkRat (114179) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 8⟩), [21, 10, 177, 173, 179], ⟨areaIndex (6, 8, 9), true, ((mkRat (72347) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [20, 173, 21, 205, 179], ⟨areaIndex (7, 8, 9), true, ((mkRat (133777) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [196, 10, 21, 192, 199, 9, 75], ⟨areaIndex (0, 4, 6), true, ((mkRat (65133) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [195, 9, 178, 168, 12, 188, 23], ⟨areaIndex (3, 4, 6), true, ((mkRat (227717) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 6), [195, 9, 178, 168, 12, 188, 184], ⟨areaIndex (0, 1, 8), true, ((mkRat (590761) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [201, 173, 20, 212, 14, 204, 28], ⟨areaIndex (1, 7, 9), true, ((mkRat (263981) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 9), [211, 173, 177, 168, 199, 9, 28], ⟨areaIndex (3, 6, 9), true, ((mkRat (119799) 500000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 7 8), [203, 173, 191, 169, 19, 200, 31], ⟨areaIndex (0, 7, 9), true, ((mkRat (164693) 250000))⟩⟩,
    ⟨.relation (.six 3 7 0 4 8 9), [21, 167, 173, 203, 200, 19, 28], ⟨areaIndex (3, 7, 9), true, ((mkRat (142293) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 0 3 7 8), [167, 21, 19, 200, 168, 20, 180], ⟨areaIndex (0, 7, 8), true, ((mkRat (324751) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [27, 75, 203, 173, 167, 21, 4], ⟨areaIndex (7, 8, 9), false, ((mkRat (40427) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [195, 24, 22], ⟨areaIndex (0, 1, 3), false, ((mkRat (907571) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 4, 7)), [201, 27, 22], ⟨areaIndex (0, 1, 7), false, ((mkRat (922971) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [203, 4, 27], ⟨areaIndex (0, 3, 7), true, ((mkRat (86691) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [196, 4, 28], ⟨areaIndex (0, 3, 8), true, ((mkRat (773801) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [199, 4, 179], ⟨areaIndex (0, 3, 9), true, ((mkRat (760011) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [75, 185, 173], ⟨areaIndex (0, 3, 8), false, ((mkRat (11317) 12500))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [21, 200, 173], ⟨areaIndex (0, 4, 8), true, ((mkRat (143187) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [21, 28, 200], ⟨areaIndex (0, 8, 9), false, ((mkRat (71507) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [9, 10, 208], ⟨areaIndex (0, 8, 9), true, ((mkRat (165347) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [187, 227, 218], ⟨areaIndex (0, 7, 8), false, ((mkRat (376689) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [199, 206, 21], ⟨areaIndex (3, 4, 8), true, ((mkRat (592663) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [21, 177, 208], ⟨areaIndex (4, 6, 8), true, ((mkRat (362707) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [20, 21, 209], ⟨areaIndex (4, 7, 8), true, ((mkRat (226777) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [219, 12, 192, 202, 197, 201, 203], ⟨areaIndex (4, 6, 7), true, ((mkRat (148463) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [219, 12, 192, 202, 200, 14, 199], ⟨areaIndex (4, 6, 9), true, ((mkRat (25689) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 9, false⟩, [219, 12, 192, 202, 215, 213, 216], ⟨areaIndex (6, 7, 9), true, ((mkRat (123127) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [185, 214, 10, 192, 1, 195, 14], ⟨areaIndex (1, 4, 6), true, ((mkRat (14539) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 7, false⟩, [28, 230, 9, 210, 197, 217], ⟨areaIndex (0, 6, 7), true, ((mkRat (166383) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [28, 230, 9, 210, 221, 203, 19], ⟨areaIndex (3, 6, 7), true, ((mkRat (7243) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [28, 21, 227, 200, 28], ⟨areaIndex (0, 4, 9), false, ((mkRat (164151) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 4, false⟩, [28, 21, 227, 200, 4, 31], ⟨areaIndex (3, 4, 9), false, ((mkRat (82453) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [28, 21, 227, 200, 221, 203, 19], ⟨areaIndex (3, 7, 9), true, ((mkRat (9343) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 8, false⟩, [28, 21, 227, 200, 222, 229], ⟨areaIndex (3, 8, 9), true, ((mkRat (356323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 7, 8, false⟩, [28, 21, 227, 200, 217, 231], ⟨areaIndex (7, 8, 9), true, ((mkRat (279777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 0, 8, true⟩, [187, 234, 10, 236, 217, 226], ⟨areaIndex (0, 6, 8), false, ((mkRat (14833) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 3, 4, true⟩, [226, 208, 10, 9, 24, 229, 199], ⟨areaIndex (3, 4, 6), false, ((mkRat (140839) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 4, 7, false⟩, [226, 208, 10, 9, 27, 231, 20], ⟨areaIndex (4, 6, 7), false, ((mkRat (324447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 9), 6, 4, 8, false⟩, [226, 208, 10, 9, 28, 207], ⟨areaIndex (4, 6, 8), false, ((mkRat (195243) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [31, 21, 241, 199, 4, 225], ⟨areaIndex (0, 4, 9), true, ((mkRat (303049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 8, true⟩, [246, 208, 21, 233, 28, 243], ⟨areaIndex (0, 8, 9), false, ((mkRat (1769) 5000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 8, true⟩, [198, 242, 21, 20, 31, 19], ⟨areaIndex (3, 8, 9), false, ((mkRat (3169) 8000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [21, 247, 227], ⟨areaIndex (0, 4, 8), true, ((mkRat (726743) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [248, 9, 10], ⟨areaIndex (6, 8, 9), false, ((mkRat (839) 5000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [199, 241, 21], ⟨areaIndex (3, 4, 8), true, ((mkRat (149937) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [21, 233, 208], ⟨areaIndex (4, 6, 8), true, ((mkRat (366139) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 8, 9⟩), [222, 10, 223, 9, 248], ⟨areaIndex (0, 3, 6), true, ((mkRat (201589) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [252, 221, 19, 4, 224], ⟨areaIndex (3, 4, 7), true, ((mkRat (212143) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [199, 1, 14, 4, 238], ⟨areaIndex (1, 3, 4), true, ((mkRat (38863) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [31, 27, 255, 250, 4], ⟨areaIndex (4, 7, 8), false, ((mkRat (500607) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [255, 247, 20, 4, 27], ⟨areaIndex (3, 4, 9), true, ((mkRat (156667) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [255, 247, 20, 4, 239], ⟨areaIndex (0, 4, 7), true, ((mkRat (184797) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [239, 27, 20, 4, 247], ⟨areaIndex (3, 4, 7), false, ((mkRat (29823) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [258, 250, 21, 4, 238], ⟨areaIndex (3, 4, 8), true, ((mkRat (615097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [258, 250, 21, 4, 31], ⟨areaIndex (0, 4, 9), true, ((mkRat (312587) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [20, 250, 21, 259, 238], ⟨areaIndex (4, 7, 8), true, ((mkRat (467611) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [255, 14, 20, 256, 239], ⟨areaIndex (1, 4, 7), true, ((mkRat (4609) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 8, 9⟩), [253, 10, 233, 9, 251], ⟨areaIndex (0, 4, 6), true, ((mkRat (274113) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 7⟩), [237, 235, 232, 12, 244], ⟨areaIndex (1, 6, 7), true, ((mkRat (3157) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [19, 259, 263, 221, 228], ⟨areaIndex (3, 4, 7), true, ((mkRat (55419) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [19, 259, 263, 221, 260], ⟨areaIndex (0, 7, 8), true, ((mkRat (699987) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [260, 228, 19, 259, 263], ⟨areaIndex (0, 3, 7), false, ((mkRat (200623) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 6⟩), [267, 266, 237, 264, 245], ⟨areaIndex (1, 3, 7), true, ((mkRat (239551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [240, 262, 20, 223, 239], ⟨areaIndex (0, 7, 9), true, ((mkRat (28479) 40000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [12, 259, 237, 1, 270, 265, 24], ⟨areaIndex (1, 6, 7), true, ((mkRat (10421) 62500))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [267, 9, 263, 254, 19, 265, 31], ⟨areaIndex (0, 6, 7), true, ((mkRat (363207) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [261, 10, 21, 254, 258, 9, 249], ⟨areaIndex (0, 4, 6), true, ((mkRat (137923) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 6), [256, 273, 235, 221, 12, 259, 220], ⟨areaIndex (3, 4, 6), true, ((mkRat (118649) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 6 7), [235, 268, 272, 250, 264, 9, 245], ⟨areaIndex (0, 1, 8), true, ((mkRat (177243) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 6 7), [274, 270, 273, 256, 259, 12, 245], ⟨areaIndex (0, 1, 3), true, ((mkRat (163313) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 7 8), [263, 277, 268, 256, 250, 270, 27], ⟨areaIndex (1, 3, 8), true, ((mkRat (99421) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 7 9), [20, 277, 271, 256, 262, 270, 27], ⟨areaIndex (1, 3, 9), true, ((mkRat (382671) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 8 9), [9, 279, 227, 12, 10, 278, 251], ⟨areaIndex (0, 1, 3), true, ((mkRat (418093) 500000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 7 8), [221, 253, 19, 274, 268, 275, 245], ⟨areaIndex (0, 3, 8), true, ((mkRat (157339) 200000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 3 8), [280, 263, 281, 264, 276, 267, 27], ⟨areaIndex (1, 3, 8), true, ((mkRat (802229) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 8)), [282, 280, 23], ⟨areaIndex (0, 3, 8), true, ((mkRat (106141) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [19, 269, 283], ⟨areaIndex (0, 7, 8), true, ((mkRat (148301) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [253, 274, 9], ⟨areaIndex (0, 4, 8), true, ((mkRat (146997) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [257, 285, 284], ⟨areaIndex (0, 4, 7), true, ((mkRat (975883) 1000000))⟩⟩]⟩, .interval 286 27⟩

def ppmp_node_rmmpmEndInput : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]

def ppmp_node_rmmpmEndFacts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))

def ppmp_node_rmmpmEndSignData1 : List SignStep := (ppmp_node_rmmpmEnd.signs.drop 0).take 8
def ppmp_node_rmmpmEndFacts1 : List SFact := ppmp_node_rmmpmEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmmpmEndFacts0
theorem ppmp_node_rmmpmEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts0 ppmp_node_rmmpmEndSignData1 = some ppmp_node_rmmpmEndFacts1 := by
  decide +kernel

def ppmp_node_rmmpmEndSignData2 : List SignStep := (ppmp_node_rmmpmEnd.signs.drop 8).take 8
def ppmp_node_rmmpmEndFacts2 : List SFact := ppmp_node_rmmpmEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmmpmEndFacts1
theorem ppmp_node_rmmpmEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts1 ppmp_node_rmmpmEndSignData2 = some ppmp_node_rmmpmEndFacts2 := by
  decide +kernel

def ppmp_node_rmmpmEndSignData3 : List SignStep := (ppmp_node_rmmpmEnd.signs.drop 16).take 7
def ppmp_node_rmmpmEndFacts3 : List SFact := ppmp_node_rmmpmEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmmpmEndFacts2
theorem ppmp_node_rmmpmEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts2 ppmp_node_rmmpmEndSignData3 = some ppmp_node_rmmpmEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmmpmEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts0 ppmp_node_rmmpmEnd.signs = some ppmp_node_rmmpmEndFacts3 := by
  let chunks := ppmp_node_rmmpmEndSignData1 ++ (ppmp_node_rmmpmEndSignData2 ++ (ppmp_node_rmmpmEndSignData3))
  have hSteps : chunks = ppmp_node_rmmpmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts0 steps = some ppmp_node_rmmpmEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmmpmEndSigns1_checked (replaySigns_compose ppmp_node_rmmpmEndSigns2_checked (ppmp_node_rmmpmEndSigns3_checked)))

theorem ppmp_node_rmmpmEndSeeds0_checked :
    (listSlice ppmp_node_rmmpmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmpmEndSeeds1_checked :
    (listSlice ppmp_node_rmmpmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmpmEndSeeds2_checked :
    (listSlice ppmp_node_rmmpmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmpmEndSeeds3_checked :
    (listSlice ppmp_node_rmmpmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmpmEndSeeds4_checked :
    (listSlice ppmp_node_rmmpmEnd.area.seeds (32,1)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmpmEndSeeds_checked : ppmp_node_rmmpmEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmpmEndSeeds0_checked, ppmp_node_rmmpmEndSeeds1_checked, ppmp_node_rmmpmEndSeeds2_checked, ppmp_node_rmmpmEndSeeds3_checked, ppmp_node_rmmpmEndSeeds4_checked]

def ppmp_node_rmmpmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (410373) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨19, true, ((mkRat (150080382441) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (189421607373) 200000000000))⟩,
    ⟨38, true, ((mkRat (488358209683) 1000000000000))⟩,
    ⟨47, true, ((mkRat (127621758179) 200000000000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (16835285477) 100000000000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (10940837993) 50000000000))⟩,
    ⟨18, false, ((mkRat (197321611703) 250000000000))⟩,
    ⟨34, false, ((mkRat (15468474559) 15625000000))⟩,
    ⟨38, false, ((mkRat (59332811023) 62500000000))⟩,
    ⟨39, false, ((mkRat (104117748943) 125000000000))⟩,
    ⟨47, false, ((mkRat (60785937631) 62500000000))⟩,
    ⟨48, false, ((mkRat (93999396997) 125000000000))⟩,
    ⟨89, false, ((mkRat (92706262827) 200000000000))⟩,
    ⟨234, false, ((mkRat (33609508979) 50000000000))⟩,
    ⟨348, false, ((mkRat (80752424081) 125000000000))⟩,
    ⟨478, false, ((mkRat (257743011129) 500000000000))⟩,
    ⟨49, false, ((mkRat (94999) 250000))⟩,
    ⟨789, false, ((mkRat (329487) 1000000))⟩,
    ⟨18, true, ((mkRat (333557) 1000000))⟩,
    ⟨16, true, ((mkRat (97033) 1000000))⟩,
    ⟨39, true, ((mkRat (5759) 12500))⟩,
    ⟨36, true, ((mkRat (190417) 1000000))⟩,
    ⟨46, true, ((mkRat (173017) 1000000))⟩,
    ⟨37, true, ((mkRat (71951) 500000))⟩,
    ⟨347, true, ((mkRat (67537) 500000))⟩,
    ⟨134, true, ((mkRat (50911) 200000))⟩,
    ⟨349, true, ((mkRat (56973) 500000))⟩,
    ⟨348, true, ((mkRat (219949) 500000))⟩,
    ⟨49, true, ((mkRat (258753) 1000000))⟩,
    ⟨349, false, ((mkRat (226807) 1000000))⟩,
    ⟨478, true, ((mkRat (326019) 1000000))⟩,
    ⟨78, true, ((mkRat (346361) 1000000))⟩,
    ⟨789, true, ((mkRat (10237) 62500))⟩,
    ⟨346, true, ((mkRat (42327) 250000))⟩,
    ⟨168, true, ((mkRat (38547) 250000))⟩,
    ⟨689, true, ((mkRat (99743) 1000000))⟩,
    ⟨78, true, ((mkRat (365351) 1000000))⟩,
    ⟨13, false, ((mkRat (190849) 200000))⟩,
    ⟨18, true, ((mkRat (344221) 1000000))⟩,
    ⟨38, false, ((mkRat (471001) 500000))⟩,
    ⟨38, true, ((mkRat (63501) 100000))⟩,
    ⟨39, true, ((mkRat (340529) 500000))⟩,
    ⟨78, false, ((mkRat (397031) 500000))⟩,
    ⟨89, false, ((mkRat (400243) 1000000))⟩,
    ⟨89, true, ((mkRat (285743) 1000000))⟩,
    ⟨478, true, ((mkRat (10931) 31250))⟩,
    ⟨469, true, ((mkRat (27821) 250000))⟩,
    ⟨369, true, ((mkRat (17299) 125000))⟩,
    ⟨146, true, ((mkRat (55519) 500000))⟩,
    ⟨19, true, ((mkRat (7689) 50000))⟩,
    ⟨49, false, ((mkRat (373253) 1000000))⟩,
    ⟨349, false, ((mkRat (101761) 500000))⟩,
    ⟨389, true, ((mkRat (61421) 250000))⟩,
    ⟨789, true, ((mkRat (178097) 1000000))⟩,
    ⟨16, true, ((mkRat (57857) 500000))⟩,
    ⟨36, true, ((mkRat (1529) 5000))⟩,
    ⟨46, true, ((mkRat (11069) 50000))⟩,
    ⟨79, false, ((mkRat (152981) 200000))⟩,
    ⟨389, false, ((mkRat (198071) 500000))⟩,
    ⟨13, true, ((mkRat (257257) 500000))⟩,
    ⟨348, true, ((mkRat (45263) 100000))⟩,
    ⟨478, true, ((mkRat (364097) 1000000))⟩,
    ⟨16, true, ((mkRat (71891) 500000))⟩,
    ⟨37, true, ((mkRat (149723) 1000000))⟩,
    ⟨347, true, ((mkRat (33089) 200000))⟩,
    ⟨134, true, ((mkRat (264373) 1000000))⟩,
    ⟨349, true, ((mkRat (134581) 1000000))⟩,
    ⟨348, true, ((mkRat (121553) 250000))⟩,
    ⟨49, true, ((mkRat (7023) 25000))⟩,
    ⟨78, true, ((mkRat (457799) 1000000))⟩,
    ⟨789, true, ((mkRat (38993) 200000))⟩,
    ⟨389, true, ((mkRat (272721) 1000000))⟩,
    ⟨346, true, ((mkRat (202257) 1000000))⟩,
    ⟨369, true, ((mkRat (187469) 1000000))⟩,
    ⟨168, true, ((mkRat (103517) 500000))⟩,
    ⟨689, true, ((mkRat (14587) 125000))⟩,
    ⟨78, true, ((mkRat (486953) 1000000))⟩,
    ⟨13, false, ((mkRat (944427) 1000000))⟩,
    ⟨18, true, ((mkRat (55477) 125000))⟩,
    ⟨38, true, ((mkRat (170331) 250000))⟩,
    ⟨39, true, ((mkRat (177109) 250000))⟩,
    ⟨89, false, ((mkRat (94519) 250000))⟩,
    ⟨89, true, ((mkRat (37837) 125000))⟩,
    ⟨78, false, ((mkRat (49481) 62500))⟩,
    ⟨348, true, ((mkRat (250151) 500000))⟩,
    ⟨478, true, ((mkRat (76193) 200000))⟩,
    ⟨469, true, ((mkRat (23567) 200000))⟩,
    ⟨146, true, ((mkRat (56067) 500000))⟩,
    ⟨19, true, ((mkRat (203229) 1000000))⟩,
    ⟨49, false, ((mkRat (3563) 10000))⟩,
    ⟨349, false, ((mkRat (94479) 500000))⟩,
    ⟨389, true, ((mkRat (285643) 1000000))⟩,
    ⟨789, true, ((mkRat (213569) 1000000))⟩,
    ⟨16, true, ((mkRat (159161) 1000000))⟩,
    ⟨36, true, ((mkRat (10683) 31250))⟩,
    ⟨46, true, ((mkRat (239813) 1000000))⟩,
    ⟨79, false, ((mkRat (382239) 500000))⟩,
    ⟨13, true, ((mkRat (594017) 1000000))⟩,
    ⟨348, true, ((mkRat (64153) 125000))⟩,
    ⟨478, true, ((mkRat (399569) 1000000))⟩,
    ⟨16, true, ((mkRat (22001) 125000))⟩,
    ⟨37, true, ((mkRat (6157) 40000))⟩,
    ⟨347, true, ((mkRat (35473) 200000))⟩,
    ⟨134, true, ((mkRat (141169) 500000))⟩,
    ⟨349, true, ((mkRat (28359) 200000))⟩,
    ⟨348, true, ((mkRat (261699) 500000))⟩,
    ⟨49, true, ((mkRat (28867) 100000))⟩,
    ⟨78, true, ((mkRat (16291) 31250))⟩,
    ⟨789, true, ((mkRat (225307) 1000000))⟩,
    ⟨389, true, ((mkRat (2443) 8000))⟩,
    ⟨346, true, ((mkRat (42367) 200000))⟩,
    ⟨369, true, ((mkRat (41913) 200000))⟩,
    ⟨689, true, ((mkRat (127259) 1000000))⟩,
    ⟨78, true, ((mkRat (276581) 500000))⟩,
    ⟨13, false, ((mkRat (463231) 500000))⟩,
    ⟨38, true, ((mkRat (71851) 100000))⟩,
    ⟨39, true, ((mkRat (732603) 1000000))⟩,
    ⟨38, false, ((mkRat (231597) 250000))⟩,
    ⟨89, false, ((mkRat (185163) 500000))⟩,
    ⟨89, true, ((mkRat (313259) 1000000))⟩,
    ⟨78, false, ((mkRat (390353) 500000))⟩,
    ⟨348, true, ((mkRat (54017) 100000))⟩,
    ⟨478, true, ((mkRat (411307) 1000000))⟩,
    ⟨469, true, ((mkRat (121911) 1000000))⟩,
    ⟨146, true, ((mkRat (5707) 50000))⟩,
    ⟨49, false, ((mkRat (345737) 1000000))⟩,
    ⟨349, false, ((mkRat (44971) 250000))⟩,
    ⟨389, true, ((mkRat (313877) 1000000))⟩,
    ⟨789, true, ((mkRat (59937) 250000))⟩,
    ⟨36, true, ((mkRat (182209) 500000))⟩,
    ⟨346, false, ((mkRat (80373) 250000))⟩,
    ⟨79, false, ((mkRat (11914) 15625))⟩,
    ⟨48, true, ((mkRat (694929) 1000000))⟩,
    ⟨348, true, ((mkRat (8573) 15625))⟩,
    ⟨478, true, ((mkRat (106437) 250000))⟩,
    ⟨46, true, ((mkRat (247011) 1000000))⟩,
    ⟨37, true, ((mkRat (6223) 40000))⟩,
    ⟨347, true, ((mkRat (93611) 500000))⟩,
    ⟨134, true, ((mkRat (36613) 125000))⟩,
    ⟨349, true, ((mkRat (73067) 500000))⟩,
    ⟨49, true, ((mkRat (293541) 1000000))⟩,
    ⟨16, true, ((mkRat (100417) 500000))⟩,
    ⟨78, true, ((mkRat (286781) 500000))⟩,
    ⟨789, true, ((mkRat (248287) 1000000))⟩,
    ⟨389, true, ((mkRat (329469) 1000000))⟩,
    ⟨689, true, ((mkRat (67737) 500000))⟩,
    ⟨346, true, ((mkRat (220299) 1000000))⟩,
    ⟨369, true, ((mkRat (9053) 40000))⟩,
    ⟨78, true, ((mkRat (301831) 500000))⟩,
    ⟨13, false, ((mkRat (114487) 125000))⟩,
    ⟨37, true, ((mkRat (32351) 200000))⟩,
    ⟨38, true, ((mkRat (92973) 125000))⟩,
    ⟨39, true, ((mkRat (149501) 200000))⟩,
    ⟨38, false, ((mkRat (36633) 40000))⟩,
    ⟨48, true, ((mkRat (3499) 5000))⟩,
    ⟨89, false, ((mkRat (73091) 200000))⟩,
    ⟨89, true, ((mkRat (160737) 500000))⟩,
    ⟨78, false, ((mkRat (770509) 1000000))⟩,
    ⟨348, true, ((mkRat (568603) 1000000))⟩,
    ⟨478, true, ((mkRat (434287) 1000000))⟩,
    ⟨469, true, ((mkRat (125013) 1000000))⟩,
    ⟨146, true, ((mkRat (115319) 1000000))⟩,
    ⟨49, false, ((mkRat (168761) 500000))⟩,
    ⟨349, false, ((mkRat (86413) 500000))⟩,
    ⟨379, true, ((mkRat (70891) 500000))⟩,
    ⟨389, true, ((mkRat (335059) 1000000))⟩,
    ⟨789, true, ((mkRat (26031) 100000))⟩,
    ⟨346, false, ((mkRat (152121) 500000))⟩,
    ⟨39, false, ((mkRat (207673) 250000))⟩,
    ⟨49, true, ((mkRat (294643) 1000000))⟩,
    ⟨79, false, ((mkRat (47541) 62500))⟩,
    ⟨48, true, ((mkRat (709117) 1000000))⟩,
    ⟨89, false, ((mkRat (364353) 1000000))⟩,
    ⟨348, true, ((mkRat (574193) 1000000))⟩,
    ⟨478, true, ((mkRat (44631) 100000))⟩,
    ⟨36, true, ((mkRat (380647) 1000000))⟩,
    ⟨46, true, ((mkRat (128103) 500000))⟩,
    ⟨347, true, ((mkRat (197591) 1000000))⟩,
    ⟨134, true, ((mkRat (301229) 1000000))⟩,
    ⟨348, true, ((mkRat (578689) 1000000))⟩,
    ⟨47, true, ((mkRat (87121) 100000))⟩,
    ⟨478, false, ((mkRat (515451) 1000000))⟩,
    ⟨349, true, ((mkRat (6017) 40000))⟩,
    ⟨49, true, ((mkRat (301461) 1000000))⟩,
    ⟨147, true, ((mkRat (268421) 1000000))⟩,
    ⟨16, true, ((mkRat (44519) 200000))⟩,
    ⟨347, true, ((mkRat (198849) 1000000))⟩,
    ⟨78, true, ((mkRat (123187) 200000))⟩,
    ⟨79, true, ((mkRat (649553) 1000000))⟩,
    ⟨389, true, ((mkRat (174619) 500000))⟩,
    ⟨489, false, ((mkRat (114179) 1000000))⟩,
    ⟨689, true, ((mkRat (72347) 500000))⟩,
    ⟨789, true, ((mkRat (133777) 500000))⟩,
    ⟨46, true, ((mkRat (65133) 250000))⟩,
    ⟨346, true, ((mkRat (227717) 1000000))⟩,
    ⟨18, true, ((mkRat (590761) 1000000))⟩,
    ⟨179, true, ((mkRat (263981) 1000000))⟩,
    ⟨369, true, ((mkRat (119799) 500000))⟩,
    ⟨79, true, ((mkRat (164693) 250000))⟩,
    ⟨379, true, ((mkRat (142293) 1000000))⟩,
    ⟨78, true, ((mkRat (324751) 500000))⟩,
    ⟨789, false, ((mkRat (40427) 125000))⟩,
    ⟨13, false, ((mkRat (907571) 1000000))⟩,
    ⟨17, false, ((mkRat (922971) 1000000))⟩,
    ⟨37, true, ((mkRat (86691) 500000))⟩,
    ⟨38, true, ((mkRat (773801) 1000000))⟩,
    ⟨39, true, ((mkRat (760011) 1000000))⟩,
    ⟨38, false, ((mkRat (11317) 12500))⟩,
    ⟨48, true, ((mkRat (143187) 200000))⟩,
    ⟨89, false, ((mkRat (71507) 200000))⟩,
    ⟨89, true, ((mkRat (165347) 500000))⟩,
    ⟨78, false, ((mkRat (376689) 500000))⟩,
    ⟨348, true, ((mkRat (592663) 1000000))⟩,
    ⟨468, true, ((mkRat (362707) 1000000))⟩,
    ⟨478, true, ((mkRat (226777) 500000))⟩,
    ⟨467, true, ((mkRat (148463) 500000))⟩,
    ⟨469, true, ((mkRat (25689) 200000))⟩,
    ⟨679, true, ((mkRat (123127) 500000))⟩,
    ⟨146, true, ((mkRat (14539) 125000))⟩,
    ⟨67, true, ((mkRat (166383) 500000))⟩,
    ⟨367, true, ((mkRat (7243) 50000))⟩,
    ⟨49, false, ((mkRat (164151) 500000))⟩,
    ⟨349, false, ((mkRat (82453) 500000))⟩,
    ⟨379, true, ((mkRat (9343) 62500))⟩,
    ⟨389, true, ((mkRat (356323) 1000000))⟩,
    ⟨789, true, ((mkRat (279777) 1000000))⟩,
    ⟨68, false, ((mkRat (14833) 125000))⟩,
    ⟨346, false, ((mkRat (140839) 500000))⟩,
    ⟨467, false, ((mkRat (324447) 1000000))⟩,
    ⟨468, false, ((mkRat (195243) 500000))⟩,
    ⟨49, true, ((mkRat (303049) 1000000))⟩,
    ⟨89, false, ((mkRat (1769) 5000))⟩,
    ⟨389, false, ((mkRat (3169) 8000))⟩,
    ⟨48, true, ((mkRat (726743) 1000000))⟩,
    ⟨689, false, ((mkRat (839) 5000))⟩,
    ⟨348, true, ((mkRat (149937) 250000))⟩,
    ⟨468, true, ((mkRat (366139) 1000000))⟩,
    ⟨36, true, ((mkRat (201589) 500000))⟩,
    ⟨347, true, ((mkRat (212143) 1000000))⟩,
    ⟨134, true, ((mkRat (38863) 125000))⟩,
    ⟨478, false, ((mkRat (500607) 1000000))⟩,
    ⟨349, true, ((mkRat (156667) 1000000))⟩,
    ⟨47, true, ((mkRat (184797) 200000))⟩,
    ⟨347, false, ((mkRat (29823) 125000))⟩,
    ⟨348, true, ((mkRat (615097) 1000000))⟩,
    ⟨49, true, ((mkRat (312587) 1000000))⟩,
    ⟨478, true, ((mkRat (467611) 1000000))⟩,
    ⟨147, true, ((mkRat (4609) 15625))⟩,
    ⟨46, true, ((mkRat (274113) 1000000))⟩,
    ⟨167, true, ((mkRat (3157) 20000))⟩,
    ⟨347, true, ((mkRat (55419) 250000))⟩,
    ⟨78, true, ((mkRat (699987) 1000000))⟩,
    ⟨37, false, ((mkRat (200623) 1000000))⟩,
    ⟨137, true, ((mkRat (239551) 1000000))⟩,
    ⟨79, true, ((mkRat (28479) 40000))⟩,
    ⟨167, true, ((mkRat (10421) 62500))⟩,
    ⟨67, true, ((mkRat (363207) 1000000))⟩,
    ⟨46, true, ((mkRat (137923) 500000))⟩,
    ⟨346, true, ((mkRat (118649) 500000))⟩,
    ⟨18, true, ((mkRat (177243) 250000))⟩,
    ⟨13, true, ((mkRat (163313) 200000))⟩,
    ⟨138, true, ((mkRat (99421) 125000))⟩,
    ⟨139, true, ((mkRat (382671) 1000000))⟩,
    ⟨13, true, ((mkRat (418093) 500000))⟩,
    ⟨38, true, ((mkRat (157339) 200000))⟩,
    ⟨138, true, ((mkRat (802229) 1000000))⟩,
    ⟨38, true, ((mkRat (106141) 125000))⟩,
    ⟨78, true, ((mkRat (148301) 200000))⟩,
    ⟨48, true, ((mkRat (146997) 200000))⟩,
    ⟨47, true, ((mkRat (975883) 1000000))⟩]
theorem ppmp_node_rmmpmEndRecords_eq : ppmp_node_rmmpmEndRecords = ppmp_node_rmmpmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmmpmEndArea0_checked :
    ppmp_node_rmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts3 ppmp_node_rmmpmEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpmEndArea1_checked :
    ppmp_node_rmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts3 ppmp_node_rmmpmEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpmEndArea2_checked :
    ppmp_node_rmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts3 ppmp_node_rmmpmEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpmEndArea3_checked :
    ppmp_node_rmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts3 ppmp_node_rmmpmEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpmEndArea4_checked :
    ppmp_node_rmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts3 ppmp_node_rmmpmEndRecords (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpmEndArea5_checked :
    ppmp_node_rmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts3 ppmp_node_rmmpmEndRecords (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpmEndArea6_checked :
    ppmp_node_rmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts3 ppmp_node_rmmpmEndRecords (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpmEndArea7_checked :
    ppmp_node_rmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts3 ppmp_node_rmmpmEndRecords (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpmEndArea8_checked :
    ppmp_node_rmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts3 ppmp_node_rmmpmEndRecords (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpmEndArea9_checked :
    ppmp_node_rmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts3 ppmp_node_rmmpmEndRecords (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpmEndArea10_checked :
    ppmp_node_rmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts3 ppmp_node_rmmpmEndRecords (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpmEndArea11_checked :
    ppmp_node_rmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts3 ppmp_node_rmmpmEndRecords (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpmEndArea12_checked :
    ppmp_node_rmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts3 ppmp_node_rmmpmEndRecords (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpmEndArea13_checked :
    ppmp_node_rmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts3 ppmp_node_rmmpmEndRecords (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpmEndArea14_checked :
    ppmp_node_rmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts3 ppmp_node_rmmpmEndRecords (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpmEndArea15_checked :
    ppmp_node_rmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts3 ppmp_node_rmmpmEndRecords (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpmEndArea16_checked :
    ppmp_node_rmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts3 ppmp_node_rmmpmEndRecords (192,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpmEndArea17_checked :
    ppmp_node_rmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts3 ppmp_node_rmmpmEndRecords (204,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpmEndArea18_checked :
    ppmp_node_rmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts3 ppmp_node_rmmpmEndRecords (216,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpmEndArea19_checked :
    ppmp_node_rmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts3 ppmp_node_rmmpmEndRecords (228,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpmEndArea20_checked :
    ppmp_node_rmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts3 ppmp_node_rmmpmEndRecords (240,12) = true := by
  decide +kernel

theorem ppmp_node_rmmpmEndArea21_checked :
    ppmp_node_rmmpmEnd.area.checkSlice .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts3 ppmp_node_rmmpmEndRecords (252,2) = true := by
  decide +kernel

theorem ppmp_node_rmmpmEndArea_checked :
    ppmp_node_rmmpmEnd.area.check .ppmp ppmp_node_rmmpmEndInput ppmp_node_rmmpmEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmmpmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 2)] ppmp_node_rmmpmEndRecords_eq (by decide +kernel) ppmp_node_rmmpmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmpmEndArea0_checked, ppmp_node_rmmpmEndArea1_checked, ppmp_node_rmmpmEndArea2_checked, ppmp_node_rmmpmEndArea3_checked, ppmp_node_rmmpmEndArea4_checked, ppmp_node_rmmpmEndArea5_checked, ppmp_node_rmmpmEndArea6_checked, ppmp_node_rmmpmEndArea7_checked, ppmp_node_rmmpmEndArea8_checked, ppmp_node_rmmpmEndArea9_checked, ppmp_node_rmmpmEndArea10_checked, ppmp_node_rmmpmEndArea11_checked, ppmp_node_rmmpmEndArea12_checked, ppmp_node_rmmpmEndArea13_checked, ppmp_node_rmmpmEndArea14_checked, ppmp_node_rmmpmEndArea15_checked, ppmp_node_rmmpmEndArea16_checked, ppmp_node_rmmpmEndArea17_checked, ppmp_node_rmmpmEndArea18_checked, ppmp_node_rmmpmEndArea19_checked, ppmp_node_rmmpmEndArea20_checked, ppmp_node_rmmpmEndArea21_checked]

theorem ppmp_node_rmmpmEnd_checked : ppmp_node_rmmpmEnd.check .ppmp ppmp_node_rmmpmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rmmpmEndSigns_checked ppmp_node_rmmpmEndArea_checked
  rw [← ppmp_node_rmmpmEndRecords_eq]
  decide +kernel

def ppmp_node_rmmpm : Branch :=
  .area ppmp_node_rmmpmEnd

theorem ppmp_node_rmmpm_checked : ppmp_node_rmmpm.check .ppmp [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))] (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))) = true := by
  change ppmp_node_rmmpmEnd.check .ppmp ppmp_node_rmmpmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))) = true
  rw [ppmp_node_rmmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
