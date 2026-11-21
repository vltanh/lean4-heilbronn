module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmppmm in the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmppmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (44869645311) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-23270584663) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-16835285477) 100000000000)),
    .support ⟨(0, 1, 6), [], 8, ((1, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 4, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 0, ((0, 4, 6), false)⟩ 0 2 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (189421607373) 200000000000))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (0, 4, 8) false, ((mkRat (259889) 1000000))),
    (.floor (0, 4, 9) false, ((mkRat (16835285477) 100000000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (2617659597) 25000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (241429) 250000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15468474559) 15625000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (59332811023) 62500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (60785937631) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (93999396997) 125000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (215317079407) 250000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (33609508979) 50000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (257743011129) 500000000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [31, 24, 13], ⟨areaIndex (0, 3, 9), false, ((mkRat (30533) 40000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 9), [34, 13, 28], ⟨areaIndex (0, 7, 9), false, ((mkRat (675269) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [4, 9, 5, 6, 32], ⟨areaIndex (0, 3, 6), true, ((mkRat (99457) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [4, 10, 39, 8, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (68663) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [4, 11, 5, 7, 32], ⟨areaIndex (0, 3, 8), true, ((mkRat (350339) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [4, 11, 5, 7, 31], ⟨areaIndex (0, 4, 7), true, ((mkRat (717839) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 6, 7, 8, 9⟩), [11, 10, 13, 9, 38], ⟨areaIndex (0, 6, 8), true, ((mkRat (108387) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [14, 39, 15, 4, 29], ⟨areaIndex (3, 4, 6), true, ((mkRat (101991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 4, 18, 2, 35], ⟨areaIndex (0, 3, 7), true, ((mkRat (71951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [19, 45, 22, 4, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (67537) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [19, 0, 16, 4, 33], ⟨areaIndex (1, 3, 4), true, ((mkRat (75817) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [25, 0, 16, 42, 33], ⟨areaIndex (1, 4, 7), true, ((mkRat (1541) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [46, 7, 25, 4, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (76947) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [46, 13, 26, 41, 23, 7, 34], ⟨areaIndex (3, 4, 9), true, ((mkRat (118307) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [25, 39, 11, 44, 7, 20, 32], ⟨areaIndex (3, 6, 8), true, ((mkRat (126159) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [49, 4, 31], ⟨areaIndex (0, 4, 8), true, ((mkRat (305571) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [50, 4, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (30209) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [29, 15, 39, 1, 4, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (13353) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [29, 15, 39, 1, 42, 48, 46], ⟨areaIndex (4, 6, 7), true, ((mkRat (22709) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [30, 54, 40, 39, 12, 23, 26], ⟨areaIndex (6, 7, 9), true, ((mkRat (11307) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [37, 21, 10, 39, 4, 53], ⟨areaIndex (0, 4, 6), true, ((mkRat (154751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [32, 55, 9, 57, 4, 45], ⟨areaIndex (0, 3, 6), true, ((mkRat (113461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [36, 28, 27, 26, 54, 20, 51], ⟨areaIndex (3, 6, 9), true, ((mkRat (25369) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [9, 10, 56], ⟨areaIndex (0, 7, 9), true, ((mkRat (29907) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [4, 10, 58, 53, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (80147) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [4, 11, 45, 52, 31], ⟨areaIndex (0, 4, 7), true, ((mkRat (369349) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [47, 58, 15, 4, 29], ⟨areaIndex (3, 4, 6), true, ((mkRat (109023) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 4, 46, 2, 35], ⟨areaIndex (0, 3, 7), true, ((mkRat (149723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [49, 64, 22, 4, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (5653) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [49, 0, 16, 4, 33], ⟨areaIndex (1, 3, 4), true, ((mkRat (77597) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [25, 0, 16, 62, 33], ⟨areaIndex (1, 4, 7), true, ((mkRat (125859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [65, 52, 25, 4, 32], ⟨areaIndex (3, 4, 8), true, ((mkRat (4939) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [65, 53, 26, 4, 32], ⟨areaIndex (3, 4, 9), true, ((mkRat (134461) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [25, 58, 11, 63, 52, 20, 32], ⟨areaIndex (3, 6, 8), true, ((mkRat (139563) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [68, 4, 31], ⟨areaIndex (0, 4, 8), true, ((mkRat (313879) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [69, 4, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (79561) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [69, 24, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (320461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [29, 15, 58, 1, 4, 66], ⟨areaIndex (3, 4, 6), true, ((mkRat (109441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [29, 15, 58, 1, 62, 67, 65], ⟨areaIndex (4, 6, 7), true, ((mkRat (37273) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [30, 74, 61, 58, 60, 23, 26], ⟨areaIndex (6, 7, 9), true, ((mkRat (5789) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [37, 59, 10, 58, 4, 72], ⟨areaIndex (0, 4, 6), true, ((mkRat (32539) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [32, 75, 9, 77, 4, 64], ⟨areaIndex (0, 3, 6), true, ((mkRat (11561) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [36, 28, 27, 26, 74, 20, 70], ⟨areaIndex (3, 6, 9), true, ((mkRat (52183) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [9, 10, 76], ⟨areaIndex (0, 7, 9), true, ((mkRat (15089) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [4, 10, 78, 72, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (163591) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [4, 11, 64, 71, 31], ⟨areaIndex (0, 4, 7), true, ((mkRat (370941) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [66, 78, 15, 4, 29], ⟨areaIndex (3, 4, 6), true, ((mkRat (54893) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 4, 65, 2, 35], ⟨areaIndex (0, 3, 7), true, ((mkRat (37647) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [73, 84, 22, 4, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (2244) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [73, 0, 16, 4, 33], ⟨areaIndex (1, 3, 4), true, ((mkRat (156761) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [25, 0, 16, 82, 33], ⟨areaIndex (1, 4, 7), true, ((mkRat (126253) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [85, 72, 26, 4, 32], ⟨areaIndex (3, 4, 9), true, ((mkRat (68779) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [25, 78, 11, 83, 71, 20, 32], ⟨areaIndex (3, 6, 8), true, ((mkRat (70759) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [73, 4, 31], ⟨areaIndex (0, 4, 8), true, ((mkRat (79561) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [88, 4, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (321341) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [88, 24, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (161779) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [29, 15, 78, 1, 4, 86], ⟨areaIndex (3, 4, 6), true, ((mkRat (54987) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [29, 15, 78, 1, 82, 87, 85], ⟨areaIndex (4, 6, 7), true, ((mkRat (187211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [30, 93, 81, 78, 80, 23, 26], ⟨areaIndex (6, 7, 9), true, ((mkRat (3631) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [37, 79, 10, 78, 4, 91], ⟨areaIndex (0, 4, 6), true, ((mkRat (8203) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [32, 94, 9, 96, 4, 84], ⟨areaIndex (0, 3, 6), true, ((mkRat (57983) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [36, 28, 27, 26, 93, 20, 89], ⟨areaIndex (3, 6, 9), true, ((mkRat (20963) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [9, 10, 95], ⟨areaIndex (0, 7, 9), true, ((mkRat (18887) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [4, 10, 97, 91, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (16421) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [4, 11, 84, 90, 31], ⟨areaIndex (0, 4, 7), true, ((mkRat (742861) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [86, 97, 15, 4, 29], ⟨areaIndex (3, 4, 6), true, ((mkRat (6877) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 4, 85, 2, 35], ⟨areaIndex (0, 3, 7), true, ((mkRat (30181) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [92, 103, 22, 4, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (28843) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [92, 0, 16, 4, 33], ⟨areaIndex (1, 3, 4), true, ((mkRat (19643) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [25, 0, 16, 101, 33], ⟨areaIndex (1, 4, 7), true, ((mkRat (63187) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [104, 91, 26, 4, 32], ⟨areaIndex (3, 4, 9), true, ((mkRat (138213) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [25, 97, 11, 102, 90, 20, 32], ⟨areaIndex (3, 6, 8), true, ((mkRat (142213) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [92, 4, 31], ⟨areaIndex (0, 4, 8), true, ((mkRat (321341) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [107, 4, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (80499) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [107, 24, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (324213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [29, 15, 97, 1, 4, 105], ⟨areaIndex (3, 4, 6), true, ((mkRat (55039) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [29, 15, 97, 1, 101, 106, 104], ⟨areaIndex (4, 6, 7), true, ((mkRat (9373) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [30, 112, 100, 97, 99, 23, 26], ⟨areaIndex (6, 7, 9), true, ((mkRat (5813) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [37, 98, 10, 97, 4, 110], ⟨areaIndex (0, 4, 6), true, ((mkRat (164309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [32, 113, 9, 115, 4, 103], ⟨areaIndex (0, 3, 6), true, ((mkRat (116059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [36, 28, 27, 26, 112, 20, 108], ⟨areaIndex (3, 6, 9), true, ((mkRat (104959) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [9, 10, 114], ⟨areaIndex (0, 7, 9), true, ((mkRat (15113) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [4, 10, 116, 110, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (41087) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [4, 11, 103, 109, 31], ⟨areaIndex (0, 4, 7), true, ((mkRat (743459) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [105, 116, 15, 4, 29], ⟨areaIndex (3, 4, 6), true, ((mkRat (110093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 4, 104, 2, 35], ⟨areaIndex (0, 3, 7), true, ((mkRat (37747) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [111, 122, 22, 4, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (36087) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [111, 0, 16, 4, 33], ⟨areaIndex (1, 3, 4), true, ((mkRat (6289) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [25, 0, 16, 120, 33], ⟨areaIndex (1, 4, 7), true, ((mkRat (7903) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [123, 110, 26, 4, 32], ⟨areaIndex (3, 4, 9), true, ((mkRat (69177) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [25, 116, 11, 121, 109, 20, 32], ⟨areaIndex (3, 6, 8), true, ((mkRat (142579) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [111, 4, 31], ⟨areaIndex (0, 4, 8), true, ((mkRat (80499) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [126, 4, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (322137) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [126, 24, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (162177) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [29, 15, 116, 1, 4, 124], ⟨areaIndex (3, 4, 6), true, ((mkRat (110103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [29, 15, 116, 1, 120, 125, 123], ⟨areaIndex (4, 6, 7), true, ((mkRat (18759) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [30, 131, 119, 116, 118, 23, 26], ⟨areaIndex (6, 7, 9), true, ((mkRat (116273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [37, 117, 10, 116, 4, 129], ⟨areaIndex (0, 4, 6), true, ((mkRat (16437) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [32, 132, 9, 134, 4, 122], ⟨areaIndex (0, 3, 6), true, ((mkRat (58041) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [36, 28, 27, 26, 131, 20, 127], ⟨areaIndex (3, 6, 9), true, ((mkRat (10503) 100000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [9, 10, 133], ⟨areaIndex (0, 7, 9), true, ((mkRat (302273) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [4, 10, 135, 129, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (164379) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [4, 11, 122, 128, 31], ⟨areaIndex (0, 4, 7), true, ((mkRat (92949) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [124, 135, 15, 4, 29], ⟨areaIndex (3, 4, 6), true, ((mkRat (55053) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 4, 123, 2, 35], ⟨areaIndex (0, 3, 7), true, ((mkRat (75503) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [130, 141, 22, 4, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (18047) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [130, 0, 16, 4, 33], ⟨areaIndex (1, 3, 4), true, ((mkRat (78621) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [25, 0, 16, 139, 33], ⟨areaIndex (1, 4, 7), true, ((mkRat (1976) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [142, 129, 26, 4, 32], ⟨areaIndex (3, 4, 9), true, ((mkRat (27677) 200000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [25, 135, 11, 140, 128, 20, 32], ⟨areaIndex (3, 6, 8), true, ((mkRat (71329) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [130, 4, 31], ⟨areaIndex (0, 4, 8), true, ((mkRat (322137) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [145, 4, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (40271) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [145, 24, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (64877) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [29, 15, 135, 1, 4, 143], ⟨areaIndex (3, 4, 6), true, ((mkRat (27527) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [29, 15, 135, 1, 139, 144, 142], ⟨areaIndex (4, 6, 7), true, ((mkRat (187619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [30, 150, 138, 135, 137, 23, 26], ⟨areaIndex (6, 7, 9), true, ((mkRat (4651) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [37, 136, 10, 135, 4, 148], ⟨areaIndex (0, 4, 6), true, ((mkRat (5137) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [32, 151, 9, 153, 4, 141], ⟨areaIndex (0, 3, 6), true, ((mkRat (116087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [36, 28, 27, 26, 150, 20, 146], ⟨areaIndex (3, 6, 9), true, ((mkRat (21009) 200000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [9, 10, 152], ⟨areaIndex (0, 7, 9), true, ((mkRat (12091) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [4, 10, 154, 148, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (82193) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [4, 11, 141, 147, 31], ⟨areaIndex (0, 4, 7), true, ((mkRat (37181) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 4, 142, 2, 35], ⟨areaIndex (0, 3, 7), true, ((mkRat (15101) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [149, 159, 22, 4, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (144383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [149, 0, 16, 4, 33], ⟨areaIndex (1, 3, 4), true, ((mkRat (78623) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [25, 0, 16, 158, 33], ⟨areaIndex (1, 4, 7), true, ((mkRat (31617) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [160, 148, 26, 4, 32], ⟨areaIndex (3, 4, 9), true, ((mkRat (17299) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [149, 4, 31], ⟨areaIndex (0, 4, 8), true, ((mkRat (40271) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [163, 4, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (12887) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [163, 24, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (40549) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [29, 15, 154, 1, 4, 161], ⟨areaIndex (3, 4, 6), true, ((mkRat (11011) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [29, 15, 154, 1, 158, 162, 160], ⟨areaIndex (4, 6, 7), true, ((mkRat (1501) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [30, 167, 157, 154, 156, 23, 26], ⟨areaIndex (6, 7, 9), true, ((mkRat (29069) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [37, 155, 10, 154, 4, 165], ⟨areaIndex (0, 4, 6), true, ((mkRat (164387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [32, 168, 9, 170, 4, 159], ⟨areaIndex (0, 3, 6), true, ((mkRat (14511) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [4, 10, 171, 165, 37], ⟨areaIndex (0, 4, 6), true, ((mkRat (41097) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [4, 11, 159, 164, 31], ⟨areaIndex (0, 4, 7), true, ((mkRat (371813) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [17, 4, 160, 2, 35], ⟨areaIndex (0, 3, 7), true, ((mkRat (151011) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [166, 174, 22, 4, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (2256) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [25, 0, 16, 173, 33], ⟨areaIndex (1, 4, 7), true, ((mkRat (126469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [175, 165, 26, 4, 32], ⟨areaIndex (3, 4, 9), true, ((mkRat (138393) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [166, 4, 31], ⟨areaIndex (0, 4, 8), true, ((mkRat (12887) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [29, 15, 171, 1, 173, 176, 175], ⟨areaIndex (4, 6, 7), true, ((mkRat (187627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [32, 179, 9, 172, 4, 174], ⟨areaIndex (0, 3, 6), true, ((mkRat (116089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 4, 8, true⟩, [38, 169, 10, 9, 178, 25, 27], ⟨areaIndex (4, 6, 8), true, ((mkRat (79039) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [4, 11, 174, 178, 32], ⟨areaIndex (0, 3, 8), true, ((mkRat (725851) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 182 (0, 3, 8) true, [((mkRat (-725851) 1000000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 11 (0, 7, 8) true, [((mkRat (-347) 500), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 17 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 22 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 25 (4, 7, 8) true, [((mkRat (-279) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 16 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 3 (0, 2, 6) true, [((mkRat (-93) 1000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 20 (3, 6, 7) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 181 (4, 6, 8) true, [((mkRat (-79039) 500000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 23 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 27 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 177 (3, 4, 9) false, [((mkRat (-1138393) 1000000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 9 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 43 (0, 6, 8) true, [((mkRat (-108387) 1000000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 15 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 180 (0, 3, 6) true, [((mkRat (-116089) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 172 (0, 4, 6) false, [((mkRat (-41097) 250000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.topCost, [((mkRat (6143) 20000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 1, true, ((mkRat (99601) 250000))⟩,
    ⟨0, 2, true, ((mkRat (104233) 1000000))⟩,
    ⟨1, 11, true, ((mkRat (776557) 1000000))⟩,
    ⟨2, 8, true, ((mkRat (832731) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (832731) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (410441) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (96301) 1000000))⟩,
    ⟨4, 1, false, ((mkRat (857897) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (285333) 1000000))⟩,
    ⟨5, 10, false, ((mkRat (408623) 500000))⟩,
    ⟨6, 9, false, ((mkRat (38313) 62500))⟩,
    ⟨6, 10, true, ((mkRat (121673) 250000))⟩,
    ⟨7, 0, false, ((mkRat (226679) 250000))⟩,
    ⟨8, 7, true, ((mkRat (27101) 250000))⟩,
    ⟨9, 6, false, ((mkRat (102151) 125000))⟩,
    ⟨10, 7, false, ((mkRat (12199) 15625))⟩,
    ⟨11, 12, false, ((mkRat (102151) 125000))⟩,
    ⟨12, 13, false, ((mkRat (871003) 1000000))⟩,
    ⟨13, 12, true, ((mkRat (47617) 125000))⟩,
    ⟨13, 13, true, ((mkRat (438561) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (24479) 200000))⟩,
    ⟨15, 6, true, ((mkRat (33591) 200000))⟩,
    ⟨16, 7, false, ((mkRat (140127) 200000))⟩,
    ⟨17, 7, true, ((mkRat (26719) 200000))⟩,
    ⟨18, 6, true, ((mkRat (177253) 1000000))⟩,
    ⟨19, 2, false, ((mkRat (116659) 500000))⟩,
    ⟨19, 3, false, ((mkRat (226529) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (398597) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (27101) 250000))⟩,
    ⟨2, 8, true, ((mkRat (832869) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (832869) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (410543) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (102567) 1000000))⟩,
    ⟨4, 1, false, ((mkRat (171553) 200000))⟩,
    ⟨5, 9, true, ((mkRat (289581) 1000000))⟩,
    ⟨5, 10, false, ((mkRat (407849) 500000))⟩,
    ⟨6, 9, false, ((mkRat (9512) 15625))⟩,
    ⟨6, 10, true, ((mkRat (123823) 250000))⟩,
    ⟨7, 0, false, ((mkRat (906411) 1000000))⟩,
    ⟨9, 6, false, ((mkRat (101767) 125000))⟩,
    ⟨11, 12, false, ((mkRat (101767) 125000))⟩,
    ⟨12, 13, false, ((mkRat (86959) 100000))⟩,
    ⟨13, 12, true, ((mkRat (7781) 20000))⟩,
    ⟨13, 13, true, ((mkRat (111817) 250000))⟩,
    ⟨14, 7, true, ((mkRat (144329) 1000000))⟩,
    ⟨15, 6, true, ((mkRat (179871) 1000000))⟩,
    ⟨16, 7, false, ((mkRat (346171) 500000))⟩,
    ⟨19, 2, false, ((mkRat (45593) 200000))⟩,
    ⟨19, 3, false, ((mkRat (222911) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (407957) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (108421) 1000000))⟩,
    ⟨2, 8, true, ((mkRat (837427) 1000000))⟩,
    ⟨2, 11, true, ((mkRat (837427) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (208603) 500000))⟩,
    ⟨3, 3, true, ((mkRat (51301) 500000))⟩,
    ⟨4, 1, false, ((mkRat (853103) 1000000))⟩,
    ⟨5, 9, true, ((mkRat (58537) 200000))⟩,
    ⟨5, 10, false, ((mkRat (814129) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (303943) 500000))⟩,
    ⟨6, 10, true, ((mkRat (497051) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (451997) 500000))⟩,
    ⟨9, 6, false, ((mkRat (813801) 1000000))⟩,
    ⟨11, 12, false, ((mkRat (813801) 1000000))⟩,
    ⟨12, 13, false, ((mkRat (54331) 62500))⟩,
    ⟨13, 12, true, ((mkRat (389381) 1000000))⟩,
    ⟨13, 13, true, ((mkRat (111907) 250000))⟩,
    ⟨14, 7, true, ((mkRat (29129) 200000))⟩,
    ⟨15, 6, true, ((mkRat (180779) 1000000))⟩,
    ⟨16, 7, false, ((mkRat (688783) 1000000))⟩,
    ⟨19, 2, false, ((mkRat (45587) 200000))⟩,
    ⟨19, 3, false, ((mkRat (13931) 62500))⟩],
    [((mkRat (208603) 500000), (mkRat (451997) 500000)), ((mkRat (407957) 1000000), (mkRat (853103) 1000000)), ((mkRat (108421) 1000000), (mkRat (45587) 200000)), ((mkRat (51301) 500000), (mkRat (13931) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (180779) 1000000), (mkRat (813801) 1000000)), ((mkRat (29129) 200000), (mkRat (688783) 1000000)), ((mkRat (837427) 1000000), 1), ((mkRat (58537) 200000), (mkRat (303943) 500000)), ((mkRat (497051) 1000000), (mkRat (814129) 1000000)), ((mkRat (837427) 1000000), 1), ((mkRat (389381) 1000000), (mkRat (813801) 1000000)), ((mkRat (111907) 250000), (mkRat (54331) 62500))]⟩⟩

def ppmp_node_rmppmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (7969746187) 200000000000)),
    .box (0, 3, 9) true ((mkRat (-52426853813) 200000000000)),
    .box (0, 4, 6) false ((mkRat (-1703251527) 62500000000)),
    .box (0, 4, 9) false ((mkRat (-3056537481) 15625000000)),
    .box (1, 2, 9) true ((mkRat (2333069749) 62500000000)),
    .box (2, 7, 9) true ((mkRat (3404005539) 62500000000)),
    .support ⟨(0, 1, 6), [], 8, ((1, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (11864927503) 12500000000))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 8) false, ((mkRat (54831) 200000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 8) true .box, ((mkRat (946109233529) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (96996993363) 100000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (170904125613) 200000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (26465763677) 40000000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [22, 17, 8], ⟨areaIndex (0, 3, 9), false, ((mkRat (76011) 100000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 9), [24, 8, 21], ⟨areaIndex (0, 7, 9), false, ((mkRat (668521) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [2, 7, 3, 4, 23], ⟨areaIndex (0, 3, 8), true, ((mkRat (705421) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 6, 7, 8, 9⟩), [7, 6, 8, 5, 27], ⟨areaIndex (0, 6, 8), true, ((mkRat (109481) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [11, 2, 12, 1, 25], ⟨areaIndex (0, 3, 7), true, ((mkRat (146489) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [13, 30, 15, 2, 22], ⟨areaIndex (3, 4, 7), true, ((mkRat (136501) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [31, 4, 18, 2, 23], ⟨areaIndex (3, 4, 8), true, ((mkRat (62321) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [31, 8, 19, 28, 16, 4, 24], ⟨areaIndex (3, 4, 9), true, ((mkRat (24293) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [33, 2, 26], ⟨areaIndex (0, 4, 9), true, ((mkRat (310549) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [11, 2, 31, 1, 25], ⟨areaIndex (0, 3, 7), true, ((mkRat (38151) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [32, 35, 15, 2, 22], ⟨areaIndex (3, 4, 7), true, ((mkRat (35891) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [36, 34, 19, 2, 23], ⟨areaIndex (3, 4, 9), true, ((mkRat (136971) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [37, 2, 26], ⟨areaIndex (0, 4, 9), true, ((mkRat (65211) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [37, 17, 20], ⟨areaIndex (3, 4, 8), true, ((mkRat (322971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [11, 2, 36, 1, 25], ⟨areaIndex (0, 3, 7), true, ((mkRat (38399) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [39, 40, 15, 2, 22], ⟨areaIndex (3, 4, 7), true, ((mkRat (29147) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [41, 38, 19, 2, 23], ⟨areaIndex (3, 4, 9), true, ((mkRat (34999) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [42, 2, 26], ⟨areaIndex (0, 4, 9), true, ((mkRat (8227) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [42, 17, 20], ⟨areaIndex (3, 4, 8), true, ((mkRat (81499) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [11, 2, 41, 1, 25], ⟨areaIndex (0, 3, 7), true, ((mkRat (76951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [44, 45, 15, 2, 22], ⟨areaIndex (3, 4, 7), true, ((mkRat (36583) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [46, 43, 19, 2, 23], ⟨areaIndex (3, 4, 9), true, ((mkRat (140653) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [47, 2, 26], ⟨areaIndex (0, 4, 9), true, ((mkRat (329737) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [47, 17, 20], ⟨areaIndex (3, 4, 8), true, ((mkRat (326653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [11, 2, 46, 1, 25], ⟨areaIndex (0, 3, 7), true, ((mkRat (76993) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [49, 50, 15, 2, 22], ⟨areaIndex (3, 4, 7), true, ((mkRat (36617) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [51, 48, 19, 2, 23], ⟨areaIndex (3, 4, 9), true, ((mkRat (140799) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [52, 2, 26], ⟨areaIndex (0, 4, 9), true, ((mkRat (329883) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [52, 17, 20], ⟨areaIndex (3, 4, 8), true, ((mkRat (326799) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [11, 2, 51, 1, 25], ⟨areaIndex (0, 3, 7), true, ((mkRat (30801) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [54, 55, 15, 2, 22], ⟨areaIndex (3, 4, 7), true, ((mkRat (73249) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [56, 53, 19, 2, 23], ⟨areaIndex (3, 4, 9), true, ((mkRat (140831) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [57, 2, 26], ⟨areaIndex (0, 4, 9), true, ((mkRat (65983) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [57, 17, 20], ⟨areaIndex (3, 4, 8), true, ((mkRat (326831) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [11, 2, 56, 1, 25], ⟨areaIndex (0, 3, 7), true, ((mkRat (154009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [59, 60, 15, 2, 22], ⟨areaIndex (3, 4, 7), true, ((mkRat (29301) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [61, 58, 19, 2, 23], ⟨areaIndex (3, 4, 9), true, ((mkRat (70419) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [62, 2, 26], ⟨areaIndex (0, 4, 9), true, ((mkRat (164961) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [62, 17, 20], ⟨areaIndex (3, 4, 8), true, ((mkRat (163419) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [11, 2, 61, 1, 25], ⟨areaIndex (0, 3, 7), true, ((mkRat (15401) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [64, 65, 15, 2, 22], ⟨areaIndex (3, 4, 7), true, ((mkRat (73253) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [66, 63, 19, 2, 23], ⟨areaIndex (3, 4, 9), true, ((mkRat (3521) 25000))⟩⟩]⟩,
   ⟨[⟨.endpoint 1 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 7 (0, 7, 8) true, [((mkRat (-347) 500), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 11 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 15 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 18 (4, 7, 8) true, [((mkRat (-279) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 10 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 14 (3, 6, 7) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 16 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 20 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 67 (3, 4, 9) false, [((mkRat (-28521) 25000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 5 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 29 (0, 6, 8) true, [((mkRat (-109481) 1000000), []), (1, [6, 11]), (-1, [7, 10])]⟩,
    ⟨.endpoint 9 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.topCost, [((mkRat (6143) 20000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 1, true, ((mkRat (408011) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (109013) 1000000))⟩,
    ⟨1, 8, true, ((mkRat (839479) 1000000))⟩,
    ⟨1, 11, true, ((mkRat (839479) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (208617) 500000))⟩,
    ⟨2, 3, true, ((mkRat (25719) 250000))⟩,
    ⟨3, 1, false, ((mkRat (85153) 100000))⟩,
    ⟨4, 9, true, ((mkRat (146961) 500000))⟩,
    ⟨4, 10, false, ((mkRat (40679) 50000))⟩,
    ⟨5, 9, false, ((mkRat (75929) 125000))⟩,
    ⟨5, 10, true, ((mkRat (15563) 31250))⟩,
    ⟨6, 0, false, ((mkRat (903129) 1000000))⟩,
    ⟨7, 6, false, ((mkRat (813411) 1000000))⟩,
    ⟨8, 12, false, ((mkRat (813411) 1000000))⟩,
    ⟨9, 13, false, ((mkRat (108643) 125000))⟩,
    ⟨10, 12, true, ((mkRat (78541) 200000))⟩,
    ⟨10, 13, true, ((mkRat (112829) 250000))⟩,
    ⟨11, 7, true, ((mkRat (73067) 500000))⟩,
    ⟨12, 6, true, ((mkRat (91129) 500000))⟩,
    ⟨13, 7, false, ((mkRat (68707) 100000))⟩,
    ⟨14, 2, false, ((mkRat (227699) 1000000))⟩,
    ⟨14, 3, false, ((mkRat (11119) 50000))⟩,
    ⟨0, 1, true, ((mkRat (408433) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (21843) 200000))⟩,
    ⟨1, 8, true, ((mkRat (840377) 1000000))⟩,
    ⟨1, 11, true, ((mkRat (840377) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (418203) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (4119) 40000))⟩,
    ⟨3, 1, false, ((mkRat (425403) 500000))⟩,
    ⟨4, 9, true, ((mkRat (294479) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (162667) 200000))⟩,
    ⟨5, 9, false, ((mkRat (303621) 500000))⟩,
    ⟨5, 10, true, ((mkRat (498427) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (180539) 200000))⟩,
    ⟨7, 6, false, ((mkRat (50829) 62500))⟩,
    ⟨8, 12, false, ((mkRat (50829) 62500))⟩,
    ⟨9, 13, false, ((mkRat (869081) 1000000))⟩,
    ⟨10, 12, true, ((mkRat (196459) 500000))⟩,
    ⟨10, 13, true, ((mkRat (451659) 1000000))⟩,
    ⟨11, 7, true, ((mkRat (146671) 1000000))⟩,
    ⟨12, 6, true, ((mkRat (36517) 200000))⟩,
    ⟨13, 7, false, ((mkRat (686451) 1000000))⟩,
    ⟨14, 2, false, ((mkRat (113807) 500000))⟩,
    ⟨14, 3, false, ((mkRat (222203) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (204293) 500000))⟩,
    ⟨0, 2, true, ((mkRat (27327) 250000))⟩,
    ⟨1, 8, true, ((mkRat (105097) 125000))⟩,
    ⟨1, 11, true, ((mkRat (105097) 125000))⟩,
    ⟨2, 0, true, ((mkRat (52317) 125000))⟩,
    ⟨2, 3, true, ((mkRat (6439) 62500))⟩,
    ⟨3, 1, false, ((mkRat (85049) 100000))⟩,
    ⟨4, 9, true, ((mkRat (73681) 250000))⟩,
    ⟨4, 10, false, ((mkRat (813229) 1000000))⟩,
    ⟨5, 9, false, ((mkRat (151789) 250000))⟩,
    ⟨5, 10, true, ((mkRat (498613) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (902509) 1000000))⟩,
    ⟨7, 6, false, ((mkRat (203299) 250000))⟩,
    ⟨8, 12, false, ((mkRat (203299) 250000))⟩,
    ⟨9, 13, false, ((mkRat (217263) 250000))⟩,
    ⟨10, 12, true, ((mkRat (19651) 50000))⟩,
    ⟨10, 13, true, ((mkRat (451819) 1000000))⟩,
    ⟨11, 7, true, ((mkRat (36703) 250000))⟩,
    ⟨12, 6, true, ((mkRat (182683) 1000000))⟩,
    ⟨13, 7, false, ((mkRat (343109) 500000))⟩,
    ⟨14, 2, false, ((mkRat (56893) 250000))⟩,
    ⟨14, 3, false, ((mkRat (111061) 500000))⟩],
    [((mkRat (52317) 125000), (mkRat (902509) 1000000)), ((mkRat (204293) 500000), (mkRat (85049) 100000)), ((mkRat (27327) 250000), (mkRat (56893) 250000)), ((mkRat (6439) 62500), (mkRat (111061) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (182683) 1000000), (mkRat (203299) 250000)), ((mkRat (36703) 250000), (mkRat (343109) 500000)), ((mkRat (105097) 125000), 1), ((mkRat (73681) 250000), (mkRat (151789) 250000)), ((mkRat (498613) 1000000), (mkRat (813229) 1000000)), ((mkRat (105097) 125000), 1), ((mkRat (19651) 50000), (mkRat (203299) 250000)), ((mkRat (451819) 1000000), (mkRat (217263) 250000))]⟩⟩

def ppmp_node_rmppmmStage0Input : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]

def ppmp_node_rmppmmStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))

def ppmp_node_rmppmmStage0SignData1 : List SignStep := (ppmp_node_rmppmmStage0.signs.drop 0).take 8
def ppmp_node_rmppmmStage0Facts1 : List SFact := ppmp_node_rmppmmStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmStage0Facts0
theorem ppmp_node_rmppmmStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts0 ppmp_node_rmppmmStage0SignData1 = some ppmp_node_rmppmmStage0Facts1 := by
  decide +kernel

def ppmp_node_rmppmmStage0SignData2 : List SignStep := (ppmp_node_rmppmmStage0.signs.drop 8).take 8
def ppmp_node_rmppmmStage0Facts2 : List SFact := ppmp_node_rmppmmStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmStage0Facts1
theorem ppmp_node_rmppmmStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts1 ppmp_node_rmppmmStage0SignData2 = some ppmp_node_rmppmmStage0Facts2 := by
  decide +kernel

def ppmp_node_rmppmmStage0SignData3 : List SignStep := (ppmp_node_rmppmmStage0.signs.drop 16).take 4
def ppmp_node_rmppmmStage0Facts3 : List SFact := ppmp_node_rmppmmStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmStage0Facts2
theorem ppmp_node_rmppmmStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts2 ppmp_node_rmppmmStage0SignData3 = some ppmp_node_rmppmmStage0Facts3 := by
  decide +kernel

theorem ppmp_node_rmppmmStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts0 ppmp_node_rmppmmStage0.signs = some ppmp_node_rmppmmStage0Facts3 := by
  let chunks := ppmp_node_rmppmmStage0SignData1 ++ (ppmp_node_rmppmmStage0SignData2 ++ (ppmp_node_rmppmmStage0SignData3))
  have hSteps : chunks = ppmp_node_rmppmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts0 steps = some ppmp_node_rmppmmStage0Facts3)
    hSteps (replaySigns_compose ppmp_node_rmppmmStage0Signs1_checked (replaySigns_compose ppmp_node_rmppmmStage0Signs2_checked (ppmp_node_rmppmmStage0Signs3_checked)))

theorem ppmp_node_rmppmmStage0Seeds0_checked :
    (listSlice ppmp_node_rmppmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage0Seeds1_checked :
    (listSlice ppmp_node_rmppmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage0Seeds2_checked :
    (listSlice ppmp_node_rmppmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage0Seeds3_checked :
    (listSlice ppmp_node_rmppmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage0Seeds4_checked :
    (listSlice ppmp_node_rmppmmStage0.area.seeds (32,5)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage0Seeds_checked : ppmp_node_rmppmmStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmmStage0Seeds0_checked, ppmp_node_rmppmmStage0Seeds1_checked, ppmp_node_rmppmmStage0Seeds2_checked, ppmp_node_rmppmmStage0Seeds3_checked, ppmp_node_rmppmmStage0Seeds4_checked]

def ppmp_node_rmppmmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (189421607373) 200000000000))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (259889) 1000000))⟩,
    ⟨49, true, ((mkRat (16835285477) 100000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (347) 500))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (2617659597) 25000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (241429) 250000))⟩,
    ⟨34, false, ((mkRat (15468474559) 15625000000))⟩,
    ⟨38, false, ((mkRat (59332811023) 62500000000))⟩,
    ⟨47, false, ((mkRat (60785937631) 62500000000))⟩,
    ⟨48, false, ((mkRat (93999396997) 125000000000))⟩,
    ⟨78, false, ((mkRat (215317079407) 250000000000))⟩,
    ⟨234, false, ((mkRat (33609508979) 50000000000))⟩,
    ⟨478, false, ((mkRat (257743011129) 500000000000))⟩,
    ⟨39, false, ((mkRat (30533) 40000))⟩,
    ⟨79, false, ((mkRat (675269) 1000000))⟩,
    ⟨36, true, ((mkRat (99457) 1000000))⟩,
    ⟨46, true, ((mkRat (68663) 500000))⟩,
    ⟨38, true, ((mkRat (350339) 500000))⟩,
    ⟨47, true, ((mkRat (717839) 1000000))⟩,
    ⟨68, true, ((mkRat (108387) 1000000))⟩,
    ⟨346, true, ((mkRat (101991) 1000000))⟩,
    ⟨37, true, ((mkRat (71951) 500000))⟩,
    ⟨347, true, ((mkRat (67537) 500000))⟩,
    ⟨134, true, ((mkRat (75817) 500000))⟩,
    ⟨147, true, ((mkRat (1541) 12500))⟩,
    ⟨348, true, ((mkRat (76947) 250000))⟩,
    ⟨349, true, ((mkRat (118307) 1000000))⟩,
    ⟨368, true, ((mkRat (126159) 1000000))⟩,
    ⟨48, true, ((mkRat (305571) 1000000))⟩,
    ⟨49, true, ((mkRat (30209) 100000))⟩,
    ⟨346, true, ((mkRat (13353) 125000))⟩,
    ⟨467, true, ((mkRat (22709) 125000))⟩,
    ⟨679, true, ((mkRat (11307) 100000))⟩,
    ⟨46, true, ((mkRat (154751) 1000000))⟩,
    ⟨36, true, ((mkRat (113461) 1000000))⟩,
    ⟨369, true, ((mkRat (25369) 250000))⟩,
    ⟨79, true, ((mkRat (29907) 100000))⟩,
    ⟨46, true, ((mkRat (80147) 500000))⟩,
    ⟨47, true, ((mkRat (369349) 500000))⟩,
    ⟨346, true, ((mkRat (109023) 1000000))⟩,
    ⟨37, true, ((mkRat (149723) 1000000))⟩,
    ⟨347, true, ((mkRat (5653) 40000))⟩,
    ⟨134, true, ((mkRat (77597) 500000))⟩,
    ⟨147, true, ((mkRat (125859) 1000000))⟩,
    ⟨348, true, ((mkRat (4939) 15625))⟩,
    ⟨349, true, ((mkRat (134461) 1000000))⟩,
    ⟨368, true, ((mkRat (139563) 1000000))⟩,
    ⟨48, true, ((mkRat (313879) 1000000))⟩,
    ⟨49, true, ((mkRat (79561) 250000))⟩,
    ⟨348, true, ((mkRat (320461) 1000000))⟩,
    ⟨346, true, ((mkRat (109441) 1000000))⟩,
    ⟨467, true, ((mkRat (37273) 200000))⟩,
    ⟨679, true, ((mkRat (5789) 50000))⟩,
    ⟨46, true, ((mkRat (32539) 200000))⟩,
    ⟨36, true, ((mkRat (11561) 100000))⟩,
    ⟨369, true, ((mkRat (52183) 500000))⟩,
    ⟨79, true, ((mkRat (15089) 50000))⟩,
    ⟨46, true, ((mkRat (163591) 1000000))⟩,
    ⟨47, true, ((mkRat (370941) 500000))⟩,
    ⟨346, true, ((mkRat (54893) 500000))⟩,
    ⟨37, true, ((mkRat (37647) 250000))⟩,
    ⟨347, true, ((mkRat (2244) 15625))⟩,
    ⟨134, true, ((mkRat (156761) 1000000))⟩,
    ⟨147, true, ((mkRat (126253) 1000000))⟩,
    ⟨349, true, ((mkRat (68779) 500000))⟩,
    ⟨368, true, ((mkRat (70759) 500000))⟩,
    ⟨48, true, ((mkRat (79561) 250000))⟩,
    ⟨49, true, ((mkRat (321341) 1000000))⟩,
    ⟨348, true, ((mkRat (161779) 500000))⟩,
    ⟨346, true, ((mkRat (54987) 500000))⟩,
    ⟨467, true, ((mkRat (187211) 1000000))⟩,
    ⟨679, true, ((mkRat (3631) 31250))⟩,
    ⟨46, true, ((mkRat (8203) 50000))⟩,
    ⟨36, true, ((mkRat (57983) 500000))⟩,
    ⟨369, true, ((mkRat (20963) 200000))⟩,
    ⟨79, true, ((mkRat (18887) 62500))⟩,
    ⟨46, true, ((mkRat (16421) 100000))⟩,
    ⟨47, true, ((mkRat (742861) 1000000))⟩,
    ⟨346, true, ((mkRat (6877) 62500))⟩,
    ⟨37, true, ((mkRat (30181) 200000))⟩,
    ⟨347, true, ((mkRat (28843) 200000))⟩,
    ⟨134, true, ((mkRat (19643) 125000))⟩,
    ⟨147, true, ((mkRat (63187) 500000))⟩,
    ⟨349, true, ((mkRat (138213) 1000000))⟩,
    ⟨368, true, ((mkRat (142213) 1000000))⟩,
    ⟨48, true, ((mkRat (321341) 1000000))⟩,
    ⟨49, true, ((mkRat (80499) 250000))⟩,
    ⟨348, true, ((mkRat (324213) 1000000))⟩,
    ⟨346, true, ((mkRat (55039) 500000))⟩,
    ⟨467, true, ((mkRat (9373) 50000))⟩,
    ⟨679, true, ((mkRat (5813) 50000))⟩,
    ⟨46, true, ((mkRat (164309) 1000000))⟩,
    ⟨36, true, ((mkRat (116059) 1000000))⟩,
    ⟨369, true, ((mkRat (104959) 1000000))⟩,
    ⟨79, true, ((mkRat (15113) 50000))⟩,
    ⟨46, true, ((mkRat (41087) 250000))⟩,
    ⟨47, true, ((mkRat (743459) 1000000))⟩,
    ⟨346, true, ((mkRat (110093) 1000000))⟩,
    ⟨37, true, ((mkRat (37747) 250000))⟩,
    ⟨347, true, ((mkRat (36087) 250000))⟩,
    ⟨134, true, ((mkRat (6289) 40000))⟩,
    ⟨147, true, ((mkRat (7903) 62500))⟩,
    ⟨349, true, ((mkRat (69177) 500000))⟩,
    ⟨368, true, ((mkRat (142579) 1000000))⟩,
    ⟨48, true, ((mkRat (80499) 250000))⟩,
    ⟨49, true, ((mkRat (322137) 1000000))⟩,
    ⟨348, true, ((mkRat (162177) 500000))⟩,
    ⟨346, true, ((mkRat (110103) 1000000))⟩,
    ⟨467, true, ((mkRat (18759) 100000))⟩,
    ⟨679, true, ((mkRat (116273) 1000000))⟩,
    ⟨46, true, ((mkRat (16437) 100000))⟩,
    ⟨36, true, ((mkRat (58041) 500000))⟩,
    ⟨369, true, ((mkRat (10503) 100000))⟩,
    ⟨79, true, ((mkRat (302273) 1000000))⟩,
    ⟨46, true, ((mkRat (164379) 1000000))⟩,
    ⟨47, true, ((mkRat (92949) 125000))⟩,
    ⟨346, true, ((mkRat (55053) 500000))⟩,
    ⟨37, true, ((mkRat (75503) 500000))⟩,
    ⟨347, true, ((mkRat (18047) 125000))⟩,
    ⟨134, true, ((mkRat (78621) 500000))⟩,
    ⟨147, true, ((mkRat (1976) 15625))⟩,
    ⟨349, true, ((mkRat (27677) 200000))⟩,
    ⟨368, true, ((mkRat (71329) 500000))⟩,
    ⟨48, true, ((mkRat (322137) 1000000))⟩,
    ⟨49, true, ((mkRat (40271) 125000))⟩,
    ⟨348, true, ((mkRat (64877) 200000))⟩,
    ⟨346, true, ((mkRat (27527) 250000))⟩,
    ⟨467, true, ((mkRat (187619) 1000000))⟩,
    ⟨679, true, ((mkRat (4651) 40000))⟩,
    ⟨46, true, ((mkRat (5137) 31250))⟩,
    ⟨36, true, ((mkRat (116087) 1000000))⟩,
    ⟨369, true, ((mkRat (21009) 200000))⟩,
    ⟨79, true, ((mkRat (12091) 40000))⟩,
    ⟨46, true, ((mkRat (82193) 500000))⟩,
    ⟨47, true, ((mkRat (37181) 50000))⟩,
    ⟨37, true, ((mkRat (15101) 100000))⟩,
    ⟨347, true, ((mkRat (144383) 1000000))⟩,
    ⟨134, true, ((mkRat (78623) 500000))⟩,
    ⟨147, true, ((mkRat (31617) 250000))⟩,
    ⟨349, true, ((mkRat (17299) 125000))⟩,
    ⟨48, true, ((mkRat (40271) 125000))⟩,
    ⟨49, true, ((mkRat (12887) 40000))⟩,
    ⟨348, true, ((mkRat (40549) 125000))⟩,
    ⟨346, true, ((mkRat (11011) 100000))⟩,
    ⟨467, true, ((mkRat (1501) 8000))⟩,
    ⟨679, true, ((mkRat (29069) 250000))⟩,
    ⟨46, true, ((mkRat (164387) 1000000))⟩,
    ⟨36, true, ((mkRat (14511) 125000))⟩,
    ⟨46, true, ((mkRat (41097) 250000))⟩,
    ⟨47, true, ((mkRat (371813) 500000))⟩,
    ⟨37, true, ((mkRat (151011) 1000000))⟩,
    ⟨347, true, ((mkRat (2256) 15625))⟩,
    ⟨147, true, ((mkRat (126469) 1000000))⟩,
    ⟨349, true, ((mkRat (138393) 1000000))⟩,
    ⟨48, true, ((mkRat (12887) 40000))⟩,
    ⟨467, true, ((mkRat (187627) 1000000))⟩,
    ⟨36, true, ((mkRat (116089) 1000000))⟩,
    ⟨468, true, ((mkRat (79039) 500000))⟩,
    ⟨38, true, ((mkRat (725851) 1000000))⟩]
theorem ppmp_node_rmppmmStage0Records_eq : ppmp_node_rmppmmStage0Records = ppmp_node_rmppmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmppmmStage0Area0_checked :
    ppmp_node_rmppmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts3 ppmp_node_rmppmmStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage0Area1_checked :
    ppmp_node_rmppmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts3 ppmp_node_rmppmmStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage0Area2_checked :
    ppmp_node_rmppmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts3 ppmp_node_rmppmmStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage0Area3_checked :
    ppmp_node_rmppmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts3 ppmp_node_rmppmmStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage0Area4_checked :
    ppmp_node_rmppmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts3 ppmp_node_rmppmmStage0Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage0Area5_checked :
    ppmp_node_rmppmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts3 ppmp_node_rmppmmStage0Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage0Area6_checked :
    ppmp_node_rmppmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts3 ppmp_node_rmppmmStage0Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage0Area7_checked :
    ppmp_node_rmppmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts3 ppmp_node_rmppmmStage0Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage0Area8_checked :
    ppmp_node_rmppmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts3 ppmp_node_rmppmmStage0Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage0Area9_checked :
    ppmp_node_rmppmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts3 ppmp_node_rmppmmStage0Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage0Area10_checked :
    ppmp_node_rmppmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts3 ppmp_node_rmppmmStage0Records (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage0Area11_checked :
    ppmp_node_rmppmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts3 ppmp_node_rmppmmStage0Records (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage0Area12_checked :
    ppmp_node_rmppmmStage0.area.checkSlice .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts3 ppmp_node_rmppmmStage0Records (144,2) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage0Area_checked :
    ppmp_node_rmppmmStage0.area.check .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmppmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 2)] ppmp_node_rmppmmStage0Records_eq (by decide +kernel) ppmp_node_rmppmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmmStage0Area0_checked, ppmp_node_rmppmmStage0Area1_checked, ppmp_node_rmppmmStage0Area2_checked, ppmp_node_rmppmmStage0Area3_checked, ppmp_node_rmppmmStage0Area4_checked, ppmp_node_rmppmmStage0Area5_checked, ppmp_node_rmppmmStage0Area6_checked, ppmp_node_rmppmmStage0Area7_checked, ppmp_node_rmppmmStage0Area8_checked, ppmp_node_rmppmmStage0Area9_checked, ppmp_node_rmppmmStage0Area10_checked, ppmp_node_rmppmmStage0Area11_checked, ppmp_node_rmppmmStage0Area12_checked]

theorem ppmp_node_rmppmmStage0Factors0_checked :
    (listSlice ppmp_node_rmppmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts3 ppmp_node_rmppmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage0Factors1_checked :
    (listSlice ppmp_node_rmppmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts3 ppmp_node_rmppmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage0Factors2_checked :
    (listSlice ppmp_node_rmppmmStage0.coordinate.factors (16,4)).all (CoordinateFactor.check .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts3 ppmp_node_rmppmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage0Factors_checked : ppmp_node_rmppmmStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts3 ppmp_node_rmppmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmmStage0Factors0_checked, ppmp_node_rmppmmStage0Factors1_checked, ppmp_node_rmppmmStage0Factors2_checked]

def ppmp_node_rmppmmStage0CutData1 : List Cut := (ppmp_node_rmppmmStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rmppmmStage0CutBox1 : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99601) 250000), (mkRat (892231) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (832731) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (832731) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rmppmmStage0Cut1_checked : fastRefineBox (ppmp_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0CutData1 = some ppmp_node_rmppmmStage0CutBox1 := by
  decide +kernel

def ppmp_node_rmppmmStage0CutData2 : List Cut := (ppmp_node_rmppmmStage0.coordinate.updates.drop 5).take 5
def ppmp_node_rmppmmStage0CutBox2 : Box := [((mkRat (410441) 1000000), (mkRat (241429) 250000)), ((mkRat (99601) 250000), (mkRat (857897) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (96301) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (832731) 1000000), 1), ((mkRat (285333) 1000000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (408623) 500000)), ((mkRat (832731) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rmppmmStage0Cut2_checked : fastRefineBox (ppmp_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage0CutBox1 ppmp_node_rmppmmStage0CutData2 = some ppmp_node_rmppmmStage0CutBox2 := by
  decide +kernel

def ppmp_node_rmppmmStage0CutData3 : List Cut := (ppmp_node_rmppmmStage0.coordinate.updates.drop 10).take 5
def ppmp_node_rmppmmStage0CutBox3 : Box := [((mkRat (410441) 1000000), (mkRat (226679) 250000)), ((mkRat (99601) 250000), (mkRat (857897) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (96301) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (102151) 125000)), ((mkRat (27101) 250000), (mkRat (907) 1000)), ((mkRat (832731) 1000000), 1), ((mkRat (285333) 1000000), (mkRat (38313) 62500)), ((mkRat (121673) 250000), (mkRat (408623) 500000)), ((mkRat (832731) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rmppmmStage0Cut3_checked : fastRefineBox (ppmp_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage0CutBox2 ppmp_node_rmppmmStage0CutData3 = some ppmp_node_rmppmmStage0CutBox3 := by
  decide +kernel

def ppmp_node_rmppmmStage0CutData4 : List Cut := (ppmp_node_rmppmmStage0.coordinate.updates.drop 15).take 5
def ppmp_node_rmppmmStage0CutBox4 : Box := [((mkRat (410441) 1000000), (mkRat (226679) 250000)), ((mkRat (99601) 250000), (mkRat (857897) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (96301) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (102151) 125000)), ((mkRat (27101) 250000), (mkRat (12199) 15625)), ((mkRat (832731) 1000000), 1), ((mkRat (285333) 1000000), (mkRat (38313) 62500)), ((mkRat (121673) 250000), (mkRat (408623) 500000)), ((mkRat (832731) 1000000), 1), ((mkRat (47617) 125000), (mkRat (102151) 125000)), ((mkRat (438561) 1000000), (mkRat (871003) 1000000))]
theorem ppmp_node_rmppmmStage0Cut4_checked : fastRefineBox (ppmp_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage0CutBox3 ppmp_node_rmppmmStage0CutData4 = some ppmp_node_rmppmmStage0CutBox4 := by
  decide +kernel

def ppmp_node_rmppmmStage0CutData5 : List Cut := (ppmp_node_rmppmmStage0.coordinate.updates.drop 20).take 5
def ppmp_node_rmppmmStage0CutBox5 : Box := [((mkRat (410441) 1000000), (mkRat (226679) 250000)), ((mkRat (99601) 250000), (mkRat (857897) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (96301) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (177253) 1000000), (mkRat (102151) 125000)), ((mkRat (26719) 200000), (mkRat (140127) 200000)), ((mkRat (832731) 1000000), 1), ((mkRat (285333) 1000000), (mkRat (38313) 62500)), ((mkRat (121673) 250000), (mkRat (408623) 500000)), ((mkRat (832731) 1000000), 1), ((mkRat (47617) 125000), (mkRat (102151) 125000)), ((mkRat (438561) 1000000), (mkRat (871003) 1000000))]
theorem ppmp_node_rmppmmStage0Cut5_checked : fastRefineBox (ppmp_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage0CutBox4 ppmp_node_rmppmmStage0CutData5 = some ppmp_node_rmppmmStage0CutBox5 := by
  decide +kernel

def ppmp_node_rmppmmStage0CutData6 : List Cut := (ppmp_node_rmppmmStage0.coordinate.updates.drop 25).take 5
def ppmp_node_rmppmmStage0CutBox6 : Box := [((mkRat (410441) 1000000), (mkRat (226679) 250000)), ((mkRat (398597) 1000000), (mkRat (857897) 1000000)), ((mkRat (27101) 250000), (mkRat (116659) 500000)), ((mkRat (96301) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (177253) 1000000), (mkRat (102151) 125000)), ((mkRat (26719) 200000), (mkRat (140127) 200000)), ((mkRat (832869) 1000000), 1), ((mkRat (285333) 1000000), (mkRat (38313) 62500)), ((mkRat (121673) 250000), (mkRat (408623) 500000)), ((mkRat (832731) 1000000), 1), ((mkRat (47617) 125000), (mkRat (102151) 125000)), ((mkRat (438561) 1000000), (mkRat (871003) 1000000))]
theorem ppmp_node_rmppmmStage0Cut6_checked : fastRefineBox (ppmp_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage0CutBox5 ppmp_node_rmppmmStage0CutData6 = some ppmp_node_rmppmmStage0CutBox6 := by
  decide +kernel

def ppmp_node_rmppmmStage0CutData7 : List Cut := (ppmp_node_rmppmmStage0.coordinate.updates.drop 30).take 5
def ppmp_node_rmppmmStage0CutBox7 : Box := [((mkRat (410543) 1000000), (mkRat (226679) 250000)), ((mkRat (398597) 1000000), (mkRat (171553) 200000)), ((mkRat (27101) 250000), (mkRat (116659) 500000)), ((mkRat (102567) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (177253) 1000000), (mkRat (102151) 125000)), ((mkRat (26719) 200000), (mkRat (140127) 200000)), ((mkRat (832869) 1000000), 1), ((mkRat (289581) 1000000), (mkRat (38313) 62500)), ((mkRat (121673) 250000), (mkRat (408623) 500000)), ((mkRat (832869) 1000000), 1), ((mkRat (47617) 125000), (mkRat (102151) 125000)), ((mkRat (438561) 1000000), (mkRat (871003) 1000000))]
theorem ppmp_node_rmppmmStage0Cut7_checked : fastRefineBox (ppmp_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage0CutBox6 ppmp_node_rmppmmStage0CutData7 = some ppmp_node_rmppmmStage0CutBox7 := by
  decide +kernel

def ppmp_node_rmppmmStage0CutData8 : List Cut := (ppmp_node_rmppmmStage0.coordinate.updates.drop 35).take 5
def ppmp_node_rmppmmStage0CutBox8 : Box := [((mkRat (410543) 1000000), (mkRat (906411) 1000000)), ((mkRat (398597) 1000000), (mkRat (171553) 200000)), ((mkRat (27101) 250000), (mkRat (116659) 500000)), ((mkRat (102567) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (177253) 1000000), (mkRat (101767) 125000)), ((mkRat (26719) 200000), (mkRat (140127) 200000)), ((mkRat (832869) 1000000), 1), ((mkRat (289581) 1000000), (mkRat (9512) 15625)), ((mkRat (123823) 250000), (mkRat (407849) 500000)), ((mkRat (832869) 1000000), 1), ((mkRat (47617) 125000), (mkRat (102151) 125000)), ((mkRat (438561) 1000000), (mkRat (871003) 1000000))]
theorem ppmp_node_rmppmmStage0Cut8_checked : fastRefineBox (ppmp_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage0CutBox7 ppmp_node_rmppmmStage0CutData8 = some ppmp_node_rmppmmStage0CutBox8 := by
  decide +kernel

def ppmp_node_rmppmmStage0CutData9 : List Cut := (ppmp_node_rmppmmStage0.coordinate.updates.drop 40).take 5
def ppmp_node_rmppmmStage0CutBox9 : Box := [((mkRat (410543) 1000000), (mkRat (906411) 1000000)), ((mkRat (398597) 1000000), (mkRat (171553) 200000)), ((mkRat (27101) 250000), (mkRat (116659) 500000)), ((mkRat (102567) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (177253) 1000000), (mkRat (101767) 125000)), ((mkRat (144329) 1000000), (mkRat (140127) 200000)), ((mkRat (832869) 1000000), 1), ((mkRat (289581) 1000000), (mkRat (9512) 15625)), ((mkRat (123823) 250000), (mkRat (407849) 500000)), ((mkRat (832869) 1000000), 1), ((mkRat (7781) 20000), (mkRat (101767) 125000)), ((mkRat (111817) 250000), (mkRat (86959) 100000))]
theorem ppmp_node_rmppmmStage0Cut9_checked : fastRefineBox (ppmp_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage0CutBox8 ppmp_node_rmppmmStage0CutData9 = some ppmp_node_rmppmmStage0CutBox9 := by
  decide +kernel

def ppmp_node_rmppmmStage0CutData10 : List Cut := (ppmp_node_rmppmmStage0.coordinate.updates.drop 45).take 5
def ppmp_node_rmppmmStage0CutBox10 : Box := [((mkRat (410543) 1000000), (mkRat (906411) 1000000)), ((mkRat (407957) 1000000), (mkRat (171553) 200000)), ((mkRat (27101) 250000), (mkRat (45593) 200000)), ((mkRat (102567) 1000000), (mkRat (222911) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (179871) 1000000), (mkRat (101767) 125000)), ((mkRat (144329) 1000000), (mkRat (346171) 500000)), ((mkRat (832869) 1000000), 1), ((mkRat (289581) 1000000), (mkRat (9512) 15625)), ((mkRat (123823) 250000), (mkRat (407849) 500000)), ((mkRat (832869) 1000000), 1), ((mkRat (7781) 20000), (mkRat (101767) 125000)), ((mkRat (111817) 250000), (mkRat (86959) 100000))]
theorem ppmp_node_rmppmmStage0Cut10_checked : fastRefineBox (ppmp_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage0CutBox9 ppmp_node_rmppmmStage0CutData10 = some ppmp_node_rmppmmStage0CutBox10 := by
  decide +kernel

def ppmp_node_rmppmmStage0CutData11 : List Cut := (ppmp_node_rmppmmStage0.coordinate.updates.drop 50).take 5
def ppmp_node_rmppmmStage0CutBox11 : Box := [((mkRat (208603) 500000), (mkRat (906411) 1000000)), ((mkRat (407957) 1000000), (mkRat (171553) 200000)), ((mkRat (108421) 1000000), (mkRat (45593) 200000)), ((mkRat (51301) 500000), (mkRat (222911) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (179871) 1000000), (mkRat (101767) 125000)), ((mkRat (144329) 1000000), (mkRat (346171) 500000)), ((mkRat (837427) 1000000), 1), ((mkRat (289581) 1000000), (mkRat (9512) 15625)), ((mkRat (123823) 250000), (mkRat (407849) 500000)), ((mkRat (837427) 1000000), 1), ((mkRat (7781) 20000), (mkRat (101767) 125000)), ((mkRat (111817) 250000), (mkRat (86959) 100000))]
theorem ppmp_node_rmppmmStage0Cut11_checked : fastRefineBox (ppmp_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage0CutBox10 ppmp_node_rmppmmStage0CutData11 = some ppmp_node_rmppmmStage0CutBox11 := by
  decide +kernel

def ppmp_node_rmppmmStage0CutData12 : List Cut := (ppmp_node_rmppmmStage0.coordinate.updates.drop 55).take 5
def ppmp_node_rmppmmStage0CutBox12 : Box := [((mkRat (208603) 500000), (mkRat (906411) 1000000)), ((mkRat (407957) 1000000), (mkRat (853103) 1000000)), ((mkRat (108421) 1000000), (mkRat (45593) 200000)), ((mkRat (51301) 500000), (mkRat (222911) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (179871) 1000000), (mkRat (101767) 125000)), ((mkRat (144329) 1000000), (mkRat (346171) 500000)), ((mkRat (837427) 1000000), 1), ((mkRat (58537) 200000), (mkRat (303943) 500000)), ((mkRat (497051) 1000000), (mkRat (814129) 1000000)), ((mkRat (837427) 1000000), 1), ((mkRat (7781) 20000), (mkRat (101767) 125000)), ((mkRat (111817) 250000), (mkRat (86959) 100000))]
theorem ppmp_node_rmppmmStage0Cut12_checked : fastRefineBox (ppmp_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage0CutBox11 ppmp_node_rmppmmStage0CutData12 = some ppmp_node_rmppmmStage0CutBox12 := by
  decide +kernel

def ppmp_node_rmppmmStage0CutData13 : List Cut := (ppmp_node_rmppmmStage0.coordinate.updates.drop 60).take 5
def ppmp_node_rmppmmStage0CutBox13 : Box := [((mkRat (208603) 500000), (mkRat (451997) 500000)), ((mkRat (407957) 1000000), (mkRat (853103) 1000000)), ((mkRat (108421) 1000000), (mkRat (45593) 200000)), ((mkRat (51301) 500000), (mkRat (222911) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (179871) 1000000), (mkRat (813801) 1000000)), ((mkRat (144329) 1000000), (mkRat (346171) 500000)), ((mkRat (837427) 1000000), 1), ((mkRat (58537) 200000), (mkRat (303943) 500000)), ((mkRat (497051) 1000000), (mkRat (814129) 1000000)), ((mkRat (837427) 1000000), 1), ((mkRat (389381) 1000000), (mkRat (813801) 1000000)), ((mkRat (111817) 250000), (mkRat (54331) 62500))]
theorem ppmp_node_rmppmmStage0Cut13_checked : fastRefineBox (ppmp_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage0CutBox12 ppmp_node_rmppmmStage0CutData13 = some ppmp_node_rmppmmStage0CutBox13 := by
  decide +kernel

def ppmp_node_rmppmmStage0CutData14 : List Cut := (ppmp_node_rmppmmStage0.coordinate.updates.drop 65).take 5
def ppmp_node_rmppmmStage0CutBox14 : Box := [((mkRat (208603) 500000), (mkRat (451997) 500000)), ((mkRat (407957) 1000000), (mkRat (853103) 1000000)), ((mkRat (108421) 1000000), (mkRat (45587) 200000)), ((mkRat (51301) 500000), (mkRat (222911) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (180779) 1000000), (mkRat (813801) 1000000)), ((mkRat (29129) 200000), (mkRat (688783) 1000000)), ((mkRat (837427) 1000000), 1), ((mkRat (58537) 200000), (mkRat (303943) 500000)), ((mkRat (497051) 1000000), (mkRat (814129) 1000000)), ((mkRat (837427) 1000000), 1), ((mkRat (389381) 1000000), (mkRat (813801) 1000000)), ((mkRat (111907) 250000), (mkRat (54331) 62500))]
theorem ppmp_node_rmppmmStage0Cut14_checked : fastRefineBox (ppmp_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage0CutBox13 ppmp_node_rmppmmStage0CutData14 = some ppmp_node_rmppmmStage0CutBox14 := by
  decide +kernel

def ppmp_node_rmppmmStage0CutData15 : List Cut := (ppmp_node_rmppmmStage0.coordinate.updates.drop 70).take 1
def ppmp_node_rmppmmStage0CutBox15 : Box := [((mkRat (208603) 500000), (mkRat (451997) 500000)), ((mkRat (407957) 1000000), (mkRat (853103) 1000000)), ((mkRat (108421) 1000000), (mkRat (45587) 200000)), ((mkRat (51301) 500000), (mkRat (13931) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (180779) 1000000), (mkRat (813801) 1000000)), ((mkRat (29129) 200000), (mkRat (688783) 1000000)), ((mkRat (837427) 1000000), 1), ((mkRat (58537) 200000), (mkRat (303943) 500000)), ((mkRat (497051) 1000000), (mkRat (814129) 1000000)), ((mkRat (837427) 1000000), 1), ((mkRat (389381) 1000000), (mkRat (813801) 1000000)), ((mkRat (111907) 250000), (mkRat (54331) 62500))]
theorem ppmp_node_rmppmmStage0Cut15_checked : fastRefineBox (ppmp_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage0CutBox14 ppmp_node_rmppmmStage0CutData15 = some ppmp_node_rmppmmStage0CutBox15 := by
  decide +kernel

theorem ppmp_node_rmppmmStage0Cuts_checked :
    fastRefineBox (ppmp_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0.coordinate.updates = some ppmp_node_rmppmmStage0.coordinate.final := by
  let chunks := ppmp_node_rmppmmStage0CutData1 ++ (ppmp_node_rmppmmStage0CutData2 ++ (ppmp_node_rmppmmStage0CutData3 ++ (ppmp_node_rmppmmStage0CutData4 ++ (ppmp_node_rmppmmStage0CutData5 ++ (ppmp_node_rmppmmStage0CutData6 ++ (ppmp_node_rmppmmStage0CutData7 ++ (ppmp_node_rmppmmStage0CutData8 ++ (ppmp_node_rmppmmStage0CutData9 ++ (ppmp_node_rmppmmStage0CutData10 ++ (ppmp_node_rmppmmStage0CutData11 ++ (ppmp_node_rmppmmStage0CutData12 ++ (ppmp_node_rmppmmStage0CutData13 ++ (ppmp_node_rmppmmStage0CutData14 ++ (ppmp_node_rmppmmStage0CutData15))))))))))))))
  have hUpdates : chunks = ppmp_node_rmppmmStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmppmmStage0CutBox15 = ppmp_node_rmppmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage0Input updates = some ppmp_node_rmppmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmppmmStage0Cut1_checked (fastRefineBox_compose ppmp_node_rmppmmStage0Cut2_checked (fastRefineBox_compose ppmp_node_rmppmmStage0Cut3_checked (fastRefineBox_compose ppmp_node_rmppmmStage0Cut4_checked (fastRefineBox_compose ppmp_node_rmppmmStage0Cut5_checked (fastRefineBox_compose ppmp_node_rmppmmStage0Cut6_checked (fastRefineBox_compose ppmp_node_rmppmmStage0Cut7_checked (fastRefineBox_compose ppmp_node_rmppmmStage0Cut8_checked (fastRefineBox_compose ppmp_node_rmppmmStage0Cut9_checked (fastRefineBox_compose ppmp_node_rmppmmStage0Cut10_checked (fastRefineBox_compose ppmp_node_rmppmmStage0Cut11_checked (fastRefineBox_compose ppmp_node_rmppmmStage0Cut12_checked (fastRefineBox_compose ppmp_node_rmppmmStage0Cut13_checked (fastRefineBox_compose ppmp_node_rmppmmStage0Cut14_checked (ppmp_node_rmppmmStage0Cut15_checked))))))))))))))))

theorem ppmp_node_rmppmmStage0Coordinate_checked :
    ppmp_node_rmppmmStage0.coordinate.check .ppmp ppmp_node_rmppmmStage0Input ppmp_node_rmppmmStage0Facts3 ppmp_node_rmppmmStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmppmmStage0Factors_checked ppmp_node_rmppmmStage0Cuts_checked

theorem ppmp_node_rmppmmStage0_checked : ppmp_node_rmppmmStage0.check .ppmp ppmp_node_rmppmmStage0Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmppmmStage0Signs_checked ppmp_node_rmppmmStage0Area_checked (ppmp_node_rmppmmStage0Records_eq ▸ ppmp_node_rmppmmStage0Coordinate_checked)

def ppmp_node_rmppmmStage1Input : Box := [((mkRat (208603) 500000), (mkRat (451997) 500000)), ((mkRat (407957) 1000000), (mkRat (853103) 1000000)), ((mkRat (108421) 1000000), (mkRat (45587) 200000)), ((mkRat (51301) 500000), (mkRat (13931) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (180779) 1000000), (mkRat (813801) 1000000)), ((mkRat (29129) 200000), (mkRat (688783) 1000000)), ((mkRat (837427) 1000000), 1), ((mkRat (58537) 200000), (mkRat (303943) 500000)), ((mkRat (497051) 1000000), (mkRat (814129) 1000000)), ((mkRat (837427) 1000000), 1), ((mkRat (389381) 1000000), (mkRat (813801) 1000000)), ((mkRat (111907) 250000), (mkRat (54331) 62500))]

def ppmp_node_rmppmmStage1Facts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))

def ppmp_node_rmppmmStage1SignData1 : List SignStep := (ppmp_node_rmppmmStage1.signs.drop 0).take 8
def ppmp_node_rmppmmStage1Facts1 : List SFact := ppmp_node_rmppmmStage1SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmStage1Facts0
theorem ppmp_node_rmppmmStage1Signs1_checked :
    replaySigns .ppmp ppmp_node_rmppmmStage1Input ppmp_node_rmppmmStage1Facts0 ppmp_node_rmppmmStage1SignData1 = some ppmp_node_rmppmmStage1Facts1 := by
  decide +kernel

def ppmp_node_rmppmmStage1SignData2 : List SignStep := (ppmp_node_rmppmmStage1.signs.drop 8).take 8
def ppmp_node_rmppmmStage1Facts2 : List SFact := ppmp_node_rmppmmStage1SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmStage1Facts1
theorem ppmp_node_rmppmmStage1Signs2_checked :
    replaySigns .ppmp ppmp_node_rmppmmStage1Input ppmp_node_rmppmmStage1Facts1 ppmp_node_rmppmmStage1SignData2 = some ppmp_node_rmppmmStage1Facts2 := by
  decide +kernel

def ppmp_node_rmppmmStage1SignData3 : List SignStep := (ppmp_node_rmppmmStage1.signs.drop 16).take 4
def ppmp_node_rmppmmStage1Facts3 : List SFact := ppmp_node_rmppmmStage1SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmStage1Facts2
theorem ppmp_node_rmppmmStage1Signs3_checked :
    replaySigns .ppmp ppmp_node_rmppmmStage1Input ppmp_node_rmppmmStage1Facts2 ppmp_node_rmppmmStage1SignData3 = some ppmp_node_rmppmmStage1Facts3 := by
  decide +kernel

theorem ppmp_node_rmppmmStage1Signs_checked :
    replaySigns .ppmp ppmp_node_rmppmmStage1Input ppmp_node_rmppmmStage1Facts0 ppmp_node_rmppmmStage1.signs = some ppmp_node_rmppmmStage1Facts3 := by
  let chunks := ppmp_node_rmppmmStage1SignData1 ++ (ppmp_node_rmppmmStage1SignData2 ++ (ppmp_node_rmppmmStage1SignData3))
  have hSteps : chunks = ppmp_node_rmppmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmppmmStage1Input ppmp_node_rmppmmStage1Facts0 steps = some ppmp_node_rmppmmStage1Facts3)
    hSteps (replaySigns_compose ppmp_node_rmppmmStage1Signs1_checked (replaySigns_compose ppmp_node_rmppmmStage1Signs2_checked (ppmp_node_rmppmmStage1Signs3_checked)))

theorem ppmp_node_rmppmmStage1Seeds0_checked :
    (listSlice ppmp_node_rmppmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmStage1Input ppmp_node_rmppmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage1Seeds1_checked :
    (listSlice ppmp_node_rmppmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmStage1Input ppmp_node_rmppmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage1Seeds2_checked :
    (listSlice ppmp_node_rmppmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmStage1Input ppmp_node_rmppmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage1Seeds3_checked :
    (listSlice ppmp_node_rmppmmStage1.area.seeds (24,2)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmStage1Input ppmp_node_rmppmmStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage1Seeds_checked : ppmp_node_rmppmmStage1.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmStage1Input ppmp_node_rmppmmStage1Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmmStage1Seeds0_checked, ppmp_node_rmppmmStage1Seeds1_checked, ppmp_node_rmppmmStage1Seeds2_checked, ppmp_node_rmppmmStage1Seeds3_checked]

def ppmp_node_rmppmmStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (11864927503) 12500000000))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (54831) 200000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (347) 500))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨38, false, ((mkRat (946109233529) 1000000000000))⟩,
    ⟨47, false, ((mkRat (96996993363) 100000000000))⟩,
    ⟨78, false, ((mkRat (170904125613) 200000000000))⟩,
    ⟨234, false, ((mkRat (26465763677) 40000000000))⟩,
    ⟨39, false, ((mkRat (76011) 100000))⟩,
    ⟨79, false, ((mkRat (668521) 1000000))⟩,
    ⟨38, true, ((mkRat (705421) 1000000))⟩,
    ⟨68, true, ((mkRat (109481) 1000000))⟩,
    ⟨37, true, ((mkRat (146489) 1000000))⟩,
    ⟨347, true, ((mkRat (136501) 1000000))⟩,
    ⟨348, true, ((mkRat (62321) 200000))⟩,
    ⟨349, true, ((mkRat (24293) 200000))⟩,
    ⟨49, true, ((mkRat (310549) 1000000))⟩,
    ⟨37, true, ((mkRat (38151) 250000))⟩,
    ⟨347, true, ((mkRat (35891) 250000))⟩,
    ⟨349, true, ((mkRat (136971) 1000000))⟩,
    ⟨49, true, ((mkRat (65211) 200000))⟩,
    ⟨348, true, ((mkRat (322971) 1000000))⟩,
    ⟨37, true, ((mkRat (38399) 250000))⟩,
    ⟨347, true, ((mkRat (29147) 200000))⟩,
    ⟨349, true, ((mkRat (34999) 250000))⟩,
    ⟨49, true, ((mkRat (8227) 25000))⟩,
    ⟨348, true, ((mkRat (81499) 250000))⟩,
    ⟨37, true, ((mkRat (76951) 500000))⟩,
    ⟨347, true, ((mkRat (36583) 250000))⟩,
    ⟨349, true, ((mkRat (140653) 1000000))⟩,
    ⟨49, true, ((mkRat (329737) 1000000))⟩,
    ⟨348, true, ((mkRat (326653) 1000000))⟩,
    ⟨37, true, ((mkRat (76993) 500000))⟩,
    ⟨347, true, ((mkRat (36617) 250000))⟩,
    ⟨349, true, ((mkRat (140799) 1000000))⟩,
    ⟨49, true, ((mkRat (329883) 1000000))⟩,
    ⟨348, true, ((mkRat (326799) 1000000))⟩,
    ⟨37, true, ((mkRat (30801) 200000))⟩,
    ⟨347, true, ((mkRat (73249) 500000))⟩,
    ⟨349, true, ((mkRat (140831) 1000000))⟩,
    ⟨49, true, ((mkRat (65983) 200000))⟩,
    ⟨348, true, ((mkRat (326831) 1000000))⟩,
    ⟨37, true, ((mkRat (154009) 1000000))⟩,
    ⟨347, true, ((mkRat (29301) 200000))⟩,
    ⟨349, true, ((mkRat (70419) 500000))⟩,
    ⟨49, true, ((mkRat (164961) 500000))⟩,
    ⟨348, true, ((mkRat (163419) 500000))⟩,
    ⟨37, true, ((mkRat (15401) 100000))⟩,
    ⟨347, true, ((mkRat (73253) 500000))⟩,
    ⟨349, true, ((mkRat (3521) 25000))⟩]
theorem ppmp_node_rmppmmStage1Records_eq : ppmp_node_rmppmmStage1Records = ppmp_node_rmppmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmppmmStage1Area0_checked :
    ppmp_node_rmppmmStage1.area.checkSlice .ppmp ppmp_node_rmppmmStage1Input ppmp_node_rmppmmStage1Facts3 ppmp_node_rmppmmStage1Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage1Area1_checked :
    ppmp_node_rmppmmStage1.area.checkSlice .ppmp ppmp_node_rmppmmStage1Input ppmp_node_rmppmmStage1Facts3 ppmp_node_rmppmmStage1Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage1Area2_checked :
    ppmp_node_rmppmmStage1.area.checkSlice .ppmp ppmp_node_rmppmmStage1Input ppmp_node_rmppmmStage1Facts3 ppmp_node_rmppmmStage1Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage1Area3_checked :
    ppmp_node_rmppmmStage1.area.checkSlice .ppmp ppmp_node_rmppmmStage1Input ppmp_node_rmppmmStage1Facts3 ppmp_node_rmppmmStage1Records (36,6) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage1Area_checked :
    ppmp_node_rmppmmStage1.area.check .ppmp ppmp_node_rmppmmStage1Input ppmp_node_rmppmmStage1Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmppmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 6)] ppmp_node_rmppmmStage1Records_eq (by decide +kernel) ppmp_node_rmppmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmmStage1Area0_checked, ppmp_node_rmppmmStage1Area1_checked, ppmp_node_rmppmmStage1Area2_checked, ppmp_node_rmppmmStage1Area3_checked]

theorem ppmp_node_rmppmmStage1Factors0_checked :
    (listSlice ppmp_node_rmppmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmppmmStage1Input ppmp_node_rmppmmStage1Facts3 ppmp_node_rmppmmStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage1Factors1_checked :
    (listSlice ppmp_node_rmppmmStage1.coordinate.factors (8,7)).all (CoordinateFactor.check .ppmp ppmp_node_rmppmmStage1Input ppmp_node_rmppmmStage1Facts3 ppmp_node_rmppmmStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rmppmmStage1Factors_checked : ppmp_node_rmppmmStage1.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmppmmStage1Input ppmp_node_rmppmmStage1Facts3 ppmp_node_rmppmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmmStage1Factors0_checked, ppmp_node_rmppmmStage1Factors1_checked]

def ppmp_node_rmppmmStage1CutData1 : List Cut := (ppmp_node_rmppmmStage1.coordinate.updates.drop 0).take 5
def ppmp_node_rmppmmStage1CutBox1 : Box := [((mkRat (208617) 500000), (mkRat (451997) 500000)), ((mkRat (408011) 1000000), (mkRat (853103) 1000000)), ((mkRat (109013) 1000000), (mkRat (45587) 200000)), ((mkRat (51301) 500000), (mkRat (13931) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (180779) 1000000), (mkRat (813801) 1000000)), ((mkRat (29129) 200000), (mkRat (688783) 1000000)), ((mkRat (839479) 1000000), 1), ((mkRat (58537) 200000), (mkRat (303943) 500000)), ((mkRat (497051) 1000000), (mkRat (814129) 1000000)), ((mkRat (839479) 1000000), 1), ((mkRat (389381) 1000000), (mkRat (813801) 1000000)), ((mkRat (111907) 250000), (mkRat (54331) 62500))]
theorem ppmp_node_rmppmmStage1Cut1_checked : fastRefineBox (ppmp_node_rmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage1Input ppmp_node_rmppmmStage1CutData1 = some ppmp_node_rmppmmStage1CutBox1 := by
  decide +kernel

def ppmp_node_rmppmmStage1CutData2 : List Cut := (ppmp_node_rmppmmStage1.coordinate.updates.drop 5).take 5
def ppmp_node_rmppmmStage1CutBox2 : Box := [((mkRat (208617) 500000), (mkRat (451997) 500000)), ((mkRat (408011) 1000000), (mkRat (85153) 100000)), ((mkRat (109013) 1000000), (mkRat (45587) 200000)), ((mkRat (25719) 250000), (mkRat (13931) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (180779) 1000000), (mkRat (813801) 1000000)), ((mkRat (29129) 200000), (mkRat (688783) 1000000)), ((mkRat (839479) 1000000), 1), ((mkRat (146961) 500000), (mkRat (75929) 125000)), ((mkRat (497051) 1000000), (mkRat (40679) 50000)), ((mkRat (839479) 1000000), 1), ((mkRat (389381) 1000000), (mkRat (813801) 1000000)), ((mkRat (111907) 250000), (mkRat (54331) 62500))]
theorem ppmp_node_rmppmmStage1Cut2_checked : fastRefineBox (ppmp_node_rmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage1CutBox1 ppmp_node_rmppmmStage1CutData2 = some ppmp_node_rmppmmStage1CutBox2 := by
  decide +kernel

def ppmp_node_rmppmmStage1CutData3 : List Cut := (ppmp_node_rmppmmStage1.coordinate.updates.drop 10).take 5
def ppmp_node_rmppmmStage1CutBox3 : Box := [((mkRat (208617) 500000), (mkRat (903129) 1000000)), ((mkRat (408011) 1000000), (mkRat (85153) 100000)), ((mkRat (109013) 1000000), (mkRat (45587) 200000)), ((mkRat (25719) 250000), (mkRat (13931) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (180779) 1000000), (mkRat (813411) 1000000)), ((mkRat (29129) 200000), (mkRat (688783) 1000000)), ((mkRat (839479) 1000000), 1), ((mkRat (146961) 500000), (mkRat (75929) 125000)), ((mkRat (15563) 31250), (mkRat (40679) 50000)), ((mkRat (839479) 1000000), 1), ((mkRat (389381) 1000000), (mkRat (813411) 1000000)), ((mkRat (111907) 250000), (mkRat (108643) 125000))]
theorem ppmp_node_rmppmmStage1Cut3_checked : fastRefineBox (ppmp_node_rmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage1CutBox2 ppmp_node_rmppmmStage1CutData3 = some ppmp_node_rmppmmStage1CutBox3 := by
  decide +kernel

def ppmp_node_rmppmmStage1CutData4 : List Cut := (ppmp_node_rmppmmStage1.coordinate.updates.drop 15).take 5
def ppmp_node_rmppmmStage1CutBox4 : Box := [((mkRat (208617) 500000), (mkRat (903129) 1000000)), ((mkRat (408011) 1000000), (mkRat (85153) 100000)), ((mkRat (109013) 1000000), (mkRat (45587) 200000)), ((mkRat (25719) 250000), (mkRat (13931) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (91129) 500000), (mkRat (813411) 1000000)), ((mkRat (73067) 500000), (mkRat (68707) 100000)), ((mkRat (839479) 1000000), 1), ((mkRat (146961) 500000), (mkRat (75929) 125000)), ((mkRat (15563) 31250), (mkRat (40679) 50000)), ((mkRat (839479) 1000000), 1), ((mkRat (78541) 200000), (mkRat (813411) 1000000)), ((mkRat (112829) 250000), (mkRat (108643) 125000))]
theorem ppmp_node_rmppmmStage1Cut4_checked : fastRefineBox (ppmp_node_rmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage1CutBox3 ppmp_node_rmppmmStage1CutData4 = some ppmp_node_rmppmmStage1CutBox4 := by
  decide +kernel

def ppmp_node_rmppmmStage1CutData5 : List Cut := (ppmp_node_rmppmmStage1.coordinate.updates.drop 20).take 5
def ppmp_node_rmppmmStage1CutBox5 : Box := [((mkRat (208617) 500000), (mkRat (903129) 1000000)), ((mkRat (408433) 1000000), (mkRat (85153) 100000)), ((mkRat (21843) 200000), (mkRat (227699) 1000000)), ((mkRat (25719) 250000), (mkRat (11119) 50000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (91129) 500000), (mkRat (813411) 1000000)), ((mkRat (73067) 500000), (mkRat (68707) 100000)), ((mkRat (840377) 1000000), 1), ((mkRat (146961) 500000), (mkRat (75929) 125000)), ((mkRat (15563) 31250), (mkRat (40679) 50000)), ((mkRat (839479) 1000000), 1), ((mkRat (78541) 200000), (mkRat (813411) 1000000)), ((mkRat (112829) 250000), (mkRat (108643) 125000))]
theorem ppmp_node_rmppmmStage1Cut5_checked : fastRefineBox (ppmp_node_rmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage1CutBox4 ppmp_node_rmppmmStage1CutData5 = some ppmp_node_rmppmmStage1CutBox5 := by
  decide +kernel

def ppmp_node_rmppmmStage1CutData6 : List Cut := (ppmp_node_rmppmmStage1.coordinate.updates.drop 25).take 5
def ppmp_node_rmppmmStage1CutBox6 : Box := [((mkRat (418203) 1000000), (mkRat (903129) 1000000)), ((mkRat (408433) 1000000), (mkRat (425403) 500000)), ((mkRat (21843) 200000), (mkRat (227699) 1000000)), ((mkRat (4119) 40000), (mkRat (11119) 50000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (91129) 500000), (mkRat (813411) 1000000)), ((mkRat (73067) 500000), (mkRat (68707) 100000)), ((mkRat (840377) 1000000), 1), ((mkRat (294479) 1000000), (mkRat (75929) 125000)), ((mkRat (15563) 31250), (mkRat (40679) 50000)), ((mkRat (840377) 1000000), 1), ((mkRat (78541) 200000), (mkRat (813411) 1000000)), ((mkRat (112829) 250000), (mkRat (108643) 125000))]
theorem ppmp_node_rmppmmStage1Cut6_checked : fastRefineBox (ppmp_node_rmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage1CutBox5 ppmp_node_rmppmmStage1CutData6 = some ppmp_node_rmppmmStage1CutBox6 := by
  decide +kernel

def ppmp_node_rmppmmStage1CutData7 : List Cut := (ppmp_node_rmppmmStage1.coordinate.updates.drop 30).take 5
def ppmp_node_rmppmmStage1CutBox7 : Box := [((mkRat (418203) 1000000), (mkRat (180539) 200000)), ((mkRat (408433) 1000000), (mkRat (425403) 500000)), ((mkRat (21843) 200000), (mkRat (227699) 1000000)), ((mkRat (4119) 40000), (mkRat (11119) 50000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (91129) 500000), (mkRat (50829) 62500)), ((mkRat (73067) 500000), (mkRat (68707) 100000)), ((mkRat (840377) 1000000), 1), ((mkRat (294479) 1000000), (mkRat (303621) 500000)), ((mkRat (498427) 1000000), (mkRat (162667) 200000)), ((mkRat (840377) 1000000), 1), ((mkRat (78541) 200000), (mkRat (813411) 1000000)), ((mkRat (112829) 250000), (mkRat (108643) 125000))]
theorem ppmp_node_rmppmmStage1Cut7_checked : fastRefineBox (ppmp_node_rmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage1CutBox6 ppmp_node_rmppmmStage1CutData7 = some ppmp_node_rmppmmStage1CutBox7 := by
  decide +kernel

def ppmp_node_rmppmmStage1CutData8 : List Cut := (ppmp_node_rmppmmStage1.coordinate.updates.drop 35).take 5
def ppmp_node_rmppmmStage1CutBox8 : Box := [((mkRat (418203) 1000000), (mkRat (180539) 200000)), ((mkRat (408433) 1000000), (mkRat (425403) 500000)), ((mkRat (21843) 200000), (mkRat (227699) 1000000)), ((mkRat (4119) 40000), (mkRat (11119) 50000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (91129) 500000), (mkRat (50829) 62500)), ((mkRat (146671) 1000000), (mkRat (68707) 100000)), ((mkRat (840377) 1000000), 1), ((mkRat (294479) 1000000), (mkRat (303621) 500000)), ((mkRat (498427) 1000000), (mkRat (162667) 200000)), ((mkRat (840377) 1000000), 1), ((mkRat (196459) 500000), (mkRat (50829) 62500)), ((mkRat (451659) 1000000), (mkRat (869081) 1000000))]
theorem ppmp_node_rmppmmStage1Cut8_checked : fastRefineBox (ppmp_node_rmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage1CutBox7 ppmp_node_rmppmmStage1CutData8 = some ppmp_node_rmppmmStage1CutBox8 := by
  decide +kernel

def ppmp_node_rmppmmStage1CutData9 : List Cut := (ppmp_node_rmppmmStage1.coordinate.updates.drop 40).take 5
def ppmp_node_rmppmmStage1CutBox9 : Box := [((mkRat (418203) 1000000), (mkRat (180539) 200000)), ((mkRat (204293) 500000), (mkRat (425403) 500000)), ((mkRat (21843) 200000), (mkRat (113807) 500000)), ((mkRat (4119) 40000), (mkRat (222203) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (36517) 200000), (mkRat (50829) 62500)), ((mkRat (146671) 1000000), (mkRat (686451) 1000000)), ((mkRat (840377) 1000000), 1), ((mkRat (294479) 1000000), (mkRat (303621) 500000)), ((mkRat (498427) 1000000), (mkRat (162667) 200000)), ((mkRat (840377) 1000000), 1), ((mkRat (196459) 500000), (mkRat (50829) 62500)), ((mkRat (451659) 1000000), (mkRat (869081) 1000000))]
theorem ppmp_node_rmppmmStage1Cut9_checked : fastRefineBox (ppmp_node_rmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage1CutBox8 ppmp_node_rmppmmStage1CutData9 = some ppmp_node_rmppmmStage1CutBox9 := by
  decide +kernel

def ppmp_node_rmppmmStage1CutData10 : List Cut := (ppmp_node_rmppmmStage1.coordinate.updates.drop 45).take 5
def ppmp_node_rmppmmStage1CutBox10 : Box := [((mkRat (52317) 125000), (mkRat (180539) 200000)), ((mkRat (204293) 500000), (mkRat (425403) 500000)), ((mkRat (27327) 250000), (mkRat (113807) 500000)), ((mkRat (6439) 62500), (mkRat (222203) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (36517) 200000), (mkRat (50829) 62500)), ((mkRat (146671) 1000000), (mkRat (686451) 1000000)), ((mkRat (105097) 125000), 1), ((mkRat (294479) 1000000), (mkRat (303621) 500000)), ((mkRat (498427) 1000000), (mkRat (162667) 200000)), ((mkRat (105097) 125000), 1), ((mkRat (196459) 500000), (mkRat (50829) 62500)), ((mkRat (451659) 1000000), (mkRat (869081) 1000000))]
theorem ppmp_node_rmppmmStage1Cut10_checked : fastRefineBox (ppmp_node_rmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage1CutBox9 ppmp_node_rmppmmStage1CutData10 = some ppmp_node_rmppmmStage1CutBox10 := by
  decide +kernel

def ppmp_node_rmppmmStage1CutData11 : List Cut := (ppmp_node_rmppmmStage1.coordinate.updates.drop 50).take 5
def ppmp_node_rmppmmStage1CutBox11 : Box := [((mkRat (52317) 125000), (mkRat (180539) 200000)), ((mkRat (204293) 500000), (mkRat (85049) 100000)), ((mkRat (27327) 250000), (mkRat (113807) 500000)), ((mkRat (6439) 62500), (mkRat (222203) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (36517) 200000), (mkRat (50829) 62500)), ((mkRat (146671) 1000000), (mkRat (686451) 1000000)), ((mkRat (105097) 125000), 1), ((mkRat (73681) 250000), (mkRat (151789) 250000)), ((mkRat (498613) 1000000), (mkRat (813229) 1000000)), ((mkRat (105097) 125000), 1), ((mkRat (196459) 500000), (mkRat (50829) 62500)), ((mkRat (451659) 1000000), (mkRat (869081) 1000000))]
theorem ppmp_node_rmppmmStage1Cut11_checked : fastRefineBox (ppmp_node_rmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage1CutBox10 ppmp_node_rmppmmStage1CutData11 = some ppmp_node_rmppmmStage1CutBox11 := by
  decide +kernel

def ppmp_node_rmppmmStage1CutData12 : List Cut := (ppmp_node_rmppmmStage1.coordinate.updates.drop 55).take 5
def ppmp_node_rmppmmStage1CutBox12 : Box := [((mkRat (52317) 125000), (mkRat (902509) 1000000)), ((mkRat (204293) 500000), (mkRat (85049) 100000)), ((mkRat (27327) 250000), (mkRat (113807) 500000)), ((mkRat (6439) 62500), (mkRat (222203) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (36517) 200000), (mkRat (203299) 250000)), ((mkRat (146671) 1000000), (mkRat (686451) 1000000)), ((mkRat (105097) 125000), 1), ((mkRat (73681) 250000), (mkRat (151789) 250000)), ((mkRat (498613) 1000000), (mkRat (813229) 1000000)), ((mkRat (105097) 125000), 1), ((mkRat (19651) 50000), (mkRat (203299) 250000)), ((mkRat (451659) 1000000), (mkRat (217263) 250000))]
theorem ppmp_node_rmppmmStage1Cut12_checked : fastRefineBox (ppmp_node_rmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage1CutBox11 ppmp_node_rmppmmStage1CutData12 = some ppmp_node_rmppmmStage1CutBox12 := by
  decide +kernel

def ppmp_node_rmppmmStage1CutData13 : List Cut := (ppmp_node_rmppmmStage1.coordinate.updates.drop 60).take 5
def ppmp_node_rmppmmStage1CutBox13 : Box := [((mkRat (52317) 125000), (mkRat (902509) 1000000)), ((mkRat (204293) 500000), (mkRat (85049) 100000)), ((mkRat (27327) 250000), (mkRat (56893) 250000)), ((mkRat (6439) 62500), (mkRat (222203) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (182683) 1000000), (mkRat (203299) 250000)), ((mkRat (36703) 250000), (mkRat (343109) 500000)), ((mkRat (105097) 125000), 1), ((mkRat (73681) 250000), (mkRat (151789) 250000)), ((mkRat (498613) 1000000), (mkRat (813229) 1000000)), ((mkRat (105097) 125000), 1), ((mkRat (19651) 50000), (mkRat (203299) 250000)), ((mkRat (451819) 1000000), (mkRat (217263) 250000))]
theorem ppmp_node_rmppmmStage1Cut13_checked : fastRefineBox (ppmp_node_rmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage1CutBox12 ppmp_node_rmppmmStage1CutData13 = some ppmp_node_rmppmmStage1CutBox13 := by
  decide +kernel

def ppmp_node_rmppmmStage1CutData14 : List Cut := (ppmp_node_rmppmmStage1.coordinate.updates.drop 65).take 1
def ppmp_node_rmppmmStage1CutBox14 : Box := [((mkRat (52317) 125000), (mkRat (902509) 1000000)), ((mkRat (204293) 500000), (mkRat (85049) 100000)), ((mkRat (27327) 250000), (mkRat (56893) 250000)), ((mkRat (6439) 62500), (mkRat (111061) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (182683) 1000000), (mkRat (203299) 250000)), ((mkRat (36703) 250000), (mkRat (343109) 500000)), ((mkRat (105097) 125000), 1), ((mkRat (73681) 250000), (mkRat (151789) 250000)), ((mkRat (498613) 1000000), (mkRat (813229) 1000000)), ((mkRat (105097) 125000), 1), ((mkRat (19651) 50000), (mkRat (203299) 250000)), ((mkRat (451819) 1000000), (mkRat (217263) 250000))]
theorem ppmp_node_rmppmmStage1Cut14_checked : fastRefineBox (ppmp_node_rmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage1CutBox13 ppmp_node_rmppmmStage1CutData14 = some ppmp_node_rmppmmStage1CutBox14 := by
  decide +kernel

theorem ppmp_node_rmppmmStage1Cuts_checked :
    fastRefineBox (ppmp_node_rmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage1Input ppmp_node_rmppmmStage1.coordinate.updates = some ppmp_node_rmppmmStage1.coordinate.final := by
  let chunks := ppmp_node_rmppmmStage1CutData1 ++ (ppmp_node_rmppmmStage1CutData2 ++ (ppmp_node_rmppmmStage1CutData3 ++ (ppmp_node_rmppmmStage1CutData4 ++ (ppmp_node_rmppmmStage1CutData5 ++ (ppmp_node_rmppmmStage1CutData6 ++ (ppmp_node_rmppmmStage1CutData7 ++ (ppmp_node_rmppmmStage1CutData8 ++ (ppmp_node_rmppmmStage1CutData9 ++ (ppmp_node_rmppmmStage1CutData10 ++ (ppmp_node_rmppmmStage1CutData11 ++ (ppmp_node_rmppmmStage1CutData12 ++ (ppmp_node_rmppmmStage1CutData13 ++ (ppmp_node_rmppmmStage1CutData14)))))))))))))
  have hUpdates : chunks = ppmp_node_rmppmmStage1.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmppmmStage1CutBox14 = ppmp_node_rmppmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage1Input updates = some ppmp_node_rmppmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmppmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmppmmStage1Cut1_checked (fastRefineBox_compose ppmp_node_rmppmmStage1Cut2_checked (fastRefineBox_compose ppmp_node_rmppmmStage1Cut3_checked (fastRefineBox_compose ppmp_node_rmppmmStage1Cut4_checked (fastRefineBox_compose ppmp_node_rmppmmStage1Cut5_checked (fastRefineBox_compose ppmp_node_rmppmmStage1Cut6_checked (fastRefineBox_compose ppmp_node_rmppmmStage1Cut7_checked (fastRefineBox_compose ppmp_node_rmppmmStage1Cut8_checked (fastRefineBox_compose ppmp_node_rmppmmStage1Cut9_checked (fastRefineBox_compose ppmp_node_rmppmmStage1Cut10_checked (fastRefineBox_compose ppmp_node_rmppmmStage1Cut11_checked (fastRefineBox_compose ppmp_node_rmppmmStage1Cut12_checked (fastRefineBox_compose ppmp_node_rmppmmStage1Cut13_checked (ppmp_node_rmppmmStage1Cut14_checked)))))))))))))))

theorem ppmp_node_rmppmmStage1Coordinate_checked :
    ppmp_node_rmppmmStage1.coordinate.check .ppmp ppmp_node_rmppmmStage1Input ppmp_node_rmppmmStage1Facts3 ppmp_node_rmppmmStage1Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmppmmStage1Factors_checked ppmp_node_rmppmmStage1Cuts_checked

theorem ppmp_node_rmppmmStage1_checked : ppmp_node_rmppmmStage1.check .ppmp ppmp_node_rmppmmStage1Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmppmmStage1Signs_checked ppmp_node_rmppmmStage1Area_checked (ppmp_node_rmppmmStage1Records_eq ▸ ppmp_node_rmppmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
