module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmmmmppmmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmppmmmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-1924641637) 25000000000)),
    .box (0, 4, 6) false ((mkRat (-4094973409) 62500000000)),
    .box (0, 4, 9) false ((mkRat (-6331587227) 62500000000)),
    .box (1, 5, 7) true ((mkRat (973211049) 50000000000)),
    .box (1, 5, 8) true ((mkRat (872636787) 100000000000)),
    .box (1, 6, 7) true ((mkRat (-324761909) 12500000000)),
    .box (1, 6, 8) true ((mkRat (-1745419741) 50000000000)),
    .box (1, 7, 9) false ((mkRat (867837699) 12500000000)),
    .box (1, 8, 9) false ((mkRat (1995066417) 50000000000)),
    .box (2, 5, 7) false ((mkRat (219308351) 4000000000)),
    .box (3, 5, 8) false ((mkRat (-1843025791) 50000000000)),
    .box (4, 5, 7) true ((mkRat (-1116866887) 31250000000)),
    .box (4, 6, 7) true ((mkRat (4358720301) 125000000000)),
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 5, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨5, 0, 7, 8, 9⟩ ((5, 8, 9), false)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 8) false, ((mkRat (8338063) 25000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (167141) 500000))),
    (.floor (0, 2, 5) true, ((mkRat (53965316093) 500000000000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (27478548013) 31250000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (53668879539) 500000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (430417481417) 500000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (478541) 500000))),
    (.cap (0, 1, 8) false .box, ((mkRat (210666668807) 250000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (899437) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (49497774791) 50000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (3542488147) 5000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (255569841) 312500000))),
    (.cap (0, 3, 8) true .box, ((mkRat (2375794099) 2500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (80102585411) 100000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (369037262333) 500000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (272136407521) 500000000000)))], #[⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [19, 2, 21, 0, 42], ⟨areaIndex (1, 3, 5), true, ((mkRat (105117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [23, 1, 26, 0, 44], ⟨areaIndex (1, 3, 4), true, ((mkRat (13423) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [54, 9, 53, 8, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (127879) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 0, 54, 13, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (4773) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [55, 10, 36, 8, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (132207) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [38, 13, 39, 11, 49], ⟨areaIndex (3, 7, 9), true, ((mkRat (95219) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [34, 1, 26, 8, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (134481) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [20, 9, 24, 4, 21, 8, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (12577) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [19, 14, 29, 1, 21, 8, 45], ⟨areaIndex (1, 3, 5), true, ((mkRat (29723) 200000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 7 9), [58, 3, 18, 23, 13, 28, 48], ⟨areaIndex (1, 8, 9), true, ((mkRat (20457) 200000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [9, 31, 36, 5, 10, 60, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (93123) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [59, 6, 8, 21, 1, 29, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (127719) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 5), [61, 15, 9, 26, 2, 34, 43], ⟨areaIndex (4, 5, 8), true, ((mkRat (97543) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [58, 15, 18, 34, 13, 40, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (95937) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [59, 63, 8, 27, 1, 36, 43], ⟨areaIndex (4, 5, 6), true, ((mkRat (26891) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 10, 63], ⟨areaIndex (0, 3, 5), true, ((mkRat (279123) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [58, 48, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (125921) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [67, 14, 63], ⟨areaIndex (0, 4, 6), true, ((mkRat (293687) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [65, 14, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (283543) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [39, 56, 62], ⟨areaIndex (1, 3, 8), true, ((mkRat (58149) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [30, 31, 57], ⟨areaIndex (2, 3, 4), true, ((mkRat (318207) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [35, 39, 66], ⟨areaIndex (3, 4, 8), true, ((mkRat (281937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [42, 21, 6, 2, 8, 59, 73], ⟨areaIndex (3, 4, 5), true, ((mkRat (234797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [42, 21, 6, 2, 70, 25, 31], ⟨areaIndex (4, 5, 6), true, ((mkRat (114681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [43, 61, 68, 2, 71, 26, 74], ⟨areaIndex (4, 5, 8), true, ((mkRat (70473) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 75, 14, 68, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (662159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [78, 36, 63, 10, 0, 61], ⟨areaIndex (1, 3, 6), true, ((mkRat (14793) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [78, 36, 63, 10, 8, 75], ⟨areaIndex (3, 4, 6), true, ((mkRat (39119) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [48, 58, 18, 13, 3, 72, 28], ⟨areaIndex (1, 8, 9), true, ((mkRat (14349) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [48, 58, 18, 13, 71, 74, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (13667) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 7, true⟩, [69, 37, 17, 10, 11, 18], ⟨areaIndex (0, 6, 7), true, ((mkRat (116249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [52, 36, 32, 30, 20, 59, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (102537) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [33, 7, 83], ⟨areaIndex (0, 2, 7), true, ((mkRat (302249) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [77, 14, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (163473) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 22, 79], ⟨areaIndex (1, 2, 3), true, ((mkRat (38043) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [30, 31, 80], ⟨areaIndex (2, 3, 4), true, ((mkRat (85619) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [35, 39, 82], ⟨areaIndex (3, 4, 8), true, ((mkRat (32267) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 0, 59, 13, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (103097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [89, 1, 26, 8, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (139551) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [87, 14, 29, 1, 21, 8, 45], ⟨areaIndex (1, 3, 5), true, ((mkRat (30247) 200000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [68, 31, 36, 5, 10, 64, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (11673) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [91, 6, 8, 21, 1, 29, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (12829) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 10, 93], ⟨areaIndex (0, 3, 5), true, ((mkRat (34923) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [76, 14, 93], ⟨areaIndex (0, 4, 6), true, ((mkRat (60213) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [39, 90, 81], ⟨areaIndex (1, 3, 8), true, ((mkRat (339587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [42, 21, 6, 2, 8, 91, 88], ⟨areaIndex (3, 4, 5), true, ((mkRat (241393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [42, 21, 6, 2, 96, 84, 31], ⟨areaIndex (4, 5, 6), true, ((mkRat (116673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [43, 92, 95, 2, 86, 26, 89], ⟨areaIndex (4, 5, 8), true, ((mkRat (38071) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 98, 14, 95, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (655563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [101, 36, 93, 10, 0, 92], ⟨areaIndex (1, 3, 6), true, ((mkRat (119907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [101, 36, 93, 10, 8, 98], ⟨areaIndex (3, 4, 6), true, ((mkRat (79493) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [48, 58, 18, 13, 3, 97, 28], ⟨areaIndex (1, 8, 9), true, ((mkRat (37261) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [48, 58, 18, 13, 86, 89, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (29271) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [51, 103, 31, 30, 21, 92, 24], ⟨areaIndex (1, 5, 6), true, ((mkRat (100337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [52, 36, 32, 30, 20, 91, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (25851) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [43, 102, 10], ⟨areaIndex (0, 1, 6), false, ((mkRat (29767) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [100, 14, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (84571) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 22, 102], ⟨areaIndex (1, 2, 3), true, ((mkRat (305907) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [35, 39, 105], ⟨areaIndex (3, 4, 8), true, ((mkRat (66471) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 0, 91, 13, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (52263) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [111, 1, 26, 8, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (35169) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [110, 14, 29, 1, 21, 8, 45], ⟨areaIndex (1, 3, 5), true, ((mkRat (151397) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [111, 2, 109, 114, 12, 24, 46], ⟨areaIndex (1, 5, 8), true, ((mkRat (74077) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [95, 31, 36, 5, 10, 94, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (93489) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [113, 6, 8, 21, 1, 29, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (128417) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [115, 2, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (167077) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 10, 116], ⟨areaIndex (0, 3, 5), true, ((mkRat (279489) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [99, 14, 116], ⟨areaIndex (0, 4, 6), true, ((mkRat (151581) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [39, 112, 104], ⟨areaIndex (1, 3, 8), true, ((mkRat (34657) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [42, 21, 6, 2, 120, 107, 31], ⟨areaIndex (4, 5, 6), true, ((mkRat (117009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [43, 114, 119, 2, 109, 26, 111], ⟨areaIndex (4, 5, 8), true, ((mkRat (77529) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [108, 106, 116, 2, 8, 113, 103], ⟨areaIndex (3, 4, 5), true, ((mkRat (121277) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 124, 14, 119, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (327201) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [125, 36, 116, 10, 0, 114], ⟨areaIndex (1, 3, 6), true, ((mkRat (120143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [125, 36, 116, 10, 8, 124], ⟨areaIndex (3, 4, 6), true, ((mkRat (159433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [48, 58, 18, 13, 118, 121, 28], ⟨areaIndex (1, 8, 9), true, ((mkRat (18739) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [48, 58, 18, 13, 109, 111, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (18597) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [51, 127, 31, 30, 21, 114, 24], ⟨areaIndex (1, 5, 6), true, ((mkRat (50179) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [52, 36, 32, 30, 20, 113, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (25899) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [43, 126, 10], ⟨areaIndex (0, 1, 6), false, ((mkRat (743939) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [123, 14, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (170529) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 22, 126], ⟨areaIndex (1, 2, 3), true, ((mkRat (306143) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [35, 39, 129], ⟨areaIndex (3, 4, 8), true, ((mkRat (41847) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 0, 113, 13, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (104843) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [135, 1, 26, 8, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (140957) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [134, 14, 29, 1, 21, 8, 45], ⟨areaIndex (1, 3, 5), true, ((mkRat (151421) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [135, 2, 133, 138, 12, 24, 46], ⟨areaIndex (1, 5, 8), true, ((mkRat (74407) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [119, 31, 36, 5, 10, 117, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (46759) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [137, 6, 8, 21, 1, 29, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (128449) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [139, 2, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (167407) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 10, 140], ⟨areaIndex (0, 3, 5), true, ((mkRat (139759) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [122, 14, 140], ⟨areaIndex (0, 4, 6), true, ((mkRat (303527) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [39, 136, 128], ⟨areaIndex (1, 3, 8), true, ((mkRat (69551) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [42, 21, 6, 2, 144, 131, 31], ⟨areaIndex (4, 5, 6), true, ((mkRat (7317) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [43, 138, 143, 2, 133, 26, 135], ⟨areaIndex (4, 5, 8), true, ((mkRat (77869) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [132, 130, 140, 2, 8, 137, 127], ⟨areaIndex (3, 4, 5), true, ((mkRat (242871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 148, 14, 143, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (130817) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [149, 36, 140, 10, 0, 138], ⟨areaIndex (1, 3, 6), true, ((mkRat (30051) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [149, 36, 140, 10, 8, 148], ⟨areaIndex (3, 4, 6), true, ((mkRat (31911) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [48, 58, 18, 13, 142, 145, 28], ⟨areaIndex (1, 8, 9), true, ((mkRat (37531) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [48, 58, 18, 13, 133, 135, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (239) 1600))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [51, 151, 31, 30, 21, 138, 24], ⟨areaIndex (1, 5, 6), true, ((mkRat (100361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [52, 36, 32, 30, 20, 137, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (25911) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [43, 150, 10], ⟨areaIndex (0, 1, 6), false, ((mkRat (371939) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [147, 14, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (170869) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 22, 150], ⟨areaIndex (1, 2, 3), true, ((mkRat (76551) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [35, 39, 153], ⟨areaIndex (3, 4, 8), true, ((mkRat (2683) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 0, 137, 13, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (52461) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [159, 1, 26, 8, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (70513) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [158, 14, 29, 1, 21, 8, 45], ⟨areaIndex (1, 3, 5), true, ((mkRat (37857) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [159, 2, 157, 162, 12, 24, 46], ⟨areaIndex (1, 5, 8), true, ((mkRat (9311) 62500))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [143, 31, 36, 5, 10, 141, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (3741) 40000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [161, 6, 8, 21, 1, 29, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (128457) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [163, 2, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (5234) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 10, 164], ⟨areaIndex (0, 3, 5), true, ((mkRat (11181) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [146, 14, 164], ⟨areaIndex (0, 4, 6), true, ((mkRat (303597) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [39, 160, 152], ⟨areaIndex (1, 3, 8), true, ((mkRat (174023) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [42, 21, 6, 2, 168, 155, 31], ⟨areaIndex (4, 5, 6), true, ((mkRat (58543) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [43, 162, 167, 2, 157, 26, 159], ⟨areaIndex (4, 5, 8), true, ((mkRat (77953) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [156, 154, 164, 2, 8, 161, 151], ⟨areaIndex (3, 4, 5), true, ((mkRat (242949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 172, 14, 167, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (654007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [173, 36, 164, 10, 0, 162], ⟨areaIndex (1, 3, 6), true, ((mkRat (6011) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [173, 36, 164, 10, 8, 172], ⟨areaIndex (3, 4, 6), true, ((mkRat (79793) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [48, 58, 18, 13, 166, 169, 28], ⟨areaIndex (1, 8, 9), true, ((mkRat (4693) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [48, 58, 18, 13, 157, 159, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (74761) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [51, 175, 31, 30, 21, 162, 24], ⟨areaIndex (1, 5, 6), true, ((mkRat (50181) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [52, 36, 32, 30, 20, 161, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (12957) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [43, 174, 10], ⟨areaIndex (0, 1, 6), false, ((mkRat (371931) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [171, 14, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (170953) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 22, 174], ⟨areaIndex (1, 2, 3), true, ((mkRat (15311) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [35, 39, 177], ⟨areaIndex (3, 4, 8), true, ((mkRat (167761) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 0, 161, 13, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (52471) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [183, 1, 26, 8, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (141043) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [182, 14, 29, 1, 21, 8, 45], ⟨areaIndex (1, 3, 5), true, ((mkRat (151429) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [183, 2, 181, 186, 12, 24, 46], ⟨areaIndex (1, 5, 8), true, ((mkRat (18627) 125000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [167, 31, 36, 5, 10, 165, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (93527) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [185, 6, 8, 21, 1, 29, 43], ⟨areaIndex (2, 4, 5), true, ((mkRat (128459) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [187, 2, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (41877) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 10, 188], ⟨areaIndex (0, 3, 5), true, ((mkRat (279527) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [170, 14, 188], ⟨areaIndex (0, 4, 6), true, ((mkRat (303613) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [39, 184, 176], ⟨areaIndex (1, 3, 8), true, ((mkRat (174059) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [42, 21, 6, 2, 192, 179, 31], ⟨areaIndex (4, 5, 6), true, ((mkRat (117089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [43, 186, 191, 2, 181, 26, 183], ⟨areaIndex (4, 5, 8), true, ((mkRat (155947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [180, 178, 188, 2, 8, 185, 175], ⟨areaIndex (3, 4, 5), true, ((mkRat (30371) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 196, 14, 191, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (163497) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [197, 36, 188, 10, 0, 186], ⟨areaIndex (1, 3, 6), true, ((mkRat (120223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [197, 36, 188, 10, 8, 196], ⟨areaIndex (3, 4, 6), true, ((mkRat (159593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [48, 58, 18, 13, 190, 193, 28], ⟨areaIndex (1, 8, 9), true, ((mkRat (37547) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [48, 58, 18, 13, 181, 183, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (74779) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [52, 36, 32, 30, 20, 185, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (103659) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [43, 198, 10], ⟨areaIndex (0, 1, 6), false, ((mkRat (743859) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [195, 14, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (341947) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [30, 22, 198], ⟨areaIndex (1, 2, 3), true, ((mkRat (306223) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [35, 39, 201], ⟨areaIndex (3, 4, 8), true, ((mkRat (167779) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [35, 0, 185, 13, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (104947) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [206, 1, 26, 8, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (141047) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [205, 14, 29, 1, 21, 8, 45], ⟨areaIndex (1, 3, 5), true, ((mkRat (15143) 100000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [206, 2, 204, 209, 12, 24, 46], ⟨areaIndex (1, 5, 8), true, ((mkRat (74513) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [191, 31, 36, 5, 10, 189, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (11691) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [178, 2, 211], ⟨areaIndex (0, 1, 6), true, ((mkRat (28689) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [210, 2, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (167513) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [36, 10, 211], ⟨areaIndex (0, 3, 5), true, ((mkRat (34941) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [194, 14, 211], ⟨areaIndex (0, 4, 6), true, ((mkRat (303617) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [39, 207, 200], ⟨areaIndex (1, 3, 8), true, ((mkRat (69627) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 6, true⟩, [42, 21, 6, 2, 215, 202, 31], ⟨areaIndex (4, 5, 6), true, ((mkRat (11709) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [43, 209, 214, 2, 204, 26, 206], ⟨areaIndex (4, 5, 8), true, ((mkRat (155957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [203, 178, 211, 2, 8, 208, 199], ⟨areaIndex (3, 4, 5), true, ((mkRat (242973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 219, 14, 214, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (653983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [220, 36, 211, 10, 0, 209], ⟨areaIndex (1, 3, 6), true, ((mkRat (3757) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [220, 36, 211, 10, 8, 219], ⟨areaIndex (3, 4, 6), true, ((mkRat (31919) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [48, 58, 18, 13, 213, 216, 28], ⟨areaIndex (1, 8, 9), true, ((mkRat (9387) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [48, 58, 18, 13, 204, 206, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (149567) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [43, 221, 10], ⟨areaIndex (0, 1, 6), false, ((mkRat (371929) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [217, 14, 211], ⟨areaIndex (0, 4, 6), true, ((mkRat (151809) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [218, 14, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (341957) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [39, 207, 223], ⟨areaIndex (1, 3, 8), true, ((mkRat (348139) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [35, 39, 224], ⟨areaIndex (3, 4, 8), true, ((mkRat (335567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [229, 1, 26, 8, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (17631) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 41, 228, 18, 213, 58, 49], ⟨areaIndex (1, 7, 9), true, ((mkRat (67777) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [43, 209, 214, 2, 227, 26, 229], ⟨areaIndex (4, 5, 8), true, ((mkRat (3899) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [225, 178, 211, 2, 8, 230, 222], ⟨areaIndex (3, 4, 5), true, ((mkRat (121487) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 233, 14, 214, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (326991) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [234, 36, 211, 10, 0, 209], ⟨areaIndex (1, 3, 6), true, ((mkRat (4809) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [48, 58, 18, 13, 227, 229, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (149569) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [43, 235, 10], ⟨areaIndex (0, 1, 6), false, ((mkRat (743857) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [232, 14, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (8549) 25000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [35, 39, 236], ⟨areaIndex (3, 4, 8), true, ((mkRat (335569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [239, 1, 26, 8, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (141049) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 41, 239, 18, 238, 58, 49], ⟨areaIndex (4, 7, 9), true, ((mkRat (76577) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [35, 58, 241], ⟨areaIndex (3, 4, 7), true, ((mkRat (341373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [237, 178, 211, 2, 8, 240, 222], ⟨areaIndex (3, 4, 5), true, ((mkRat (9719) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 243, 14, 214, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (653981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [244, 36, 211, 10, 8, 243], ⟨areaIndex (3, 4, 6), true, ((mkRat (39899) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [30, 31, 245], ⟨areaIndex (2, 3, 4), true, ((mkRat (86399) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 7⟩), [242, 10, 245, 11, 46], ⟨areaIndex (3, 6, 7), true, ((mkRat (143953) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 85 (0, 2, 7) true, [((mkRat (-302249) 1000000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 11 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 246 (2, 3, 4) true, [((mkRat (163601) 250000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 38 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 40 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 21 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 29 (2, 3, 5) true, [((mkRat (-279) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 247 (3, 6, 7) false, [((mkRat (-143953) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 35 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 241 (4, 7, 9) false, [((mkRat (-76577) 500000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 14 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 33 (2, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 9]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 226 (0, 4, 6) false, [((mkRat (-151809) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 235 (1, 3, 6) false, [((mkRat (-4809) 40000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.top .extremeSum, [((mkRat (-17029) 10000), []), (1, [8]), (1, [11])]⟩,
    ⟨.top .deficits, [((mkRat (-2029) 250), []), (2, [2]), (3, [2, 3]), (-5, [2, 8]), (2, [3]), (-5, [3, 11]), (5, [8]), (5, [11])]⟩,
    ⟨.endpoint 26 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 39 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 10 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 231 (1, 7, 9) false, [((mkRat (-67777) 500000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 212 (0, 1, 6) false, [((mkRat (-28689) 100000), []), (1, [0, 6])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩],
    [⟨0, 2, true, ((mkRat (51699) 500000))⟩,
    ⟨1, 1, true, ((mkRat (42871) 125000))⟩,
    ⟨2, 2, false, ((mkRat (152563) 500000))⟩,
    ⟨2, 9, true, ((mkRat (757461) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (179819) 200000))⟩,
    ⟨4, 10, false, ((mkRat (220111) 250000))⟩,
    ⟨5, 10, true, ((mkRat (120151) 250000))⟩,
    ⟨6, 4, false, ((mkRat (249307) 500000))⟩,
    ⟨6, 5, false, ((mkRat (360627) 500000))⟩,
    ⟨7, 5, true, ((mkRat (323119) 1000000))⟩,
    ⟨8, 6, false, ((mkRat (435251) 500000))⟩,
    ⟨9, 12, true, ((mkRat (206693) 500000))⟩,
    ⟨9, 13, true, ((mkRat (340851) 1000000))⟩,
    ⟨10, 13, false, ((mkRat (39439) 50000))⟩,
    ⟨11, 4, true, ((mkRat (62197) 500000))⟩,
    ⟨12, 6, false, ((mkRat (865871) 1000000))⟩,
    ⟨13, 6, true, ((mkRat (15791) 50000))⟩,
    ⟨14, 7, false, ((mkRat (630957) 1000000))⟩,
    ⟨15, 3, false, ((mkRat (395491) 1000000))⟩,
    ⟨16, 8, true, ((mkRat (613771) 1000000))⟩,
    ⟨17, 11, true, ((mkRat (27381) 31250))⟩,
    ⟨18, 8, true, ((mkRat (7029) 10000))⟩,
    ⟨19, 8, true, ((mkRat (176809) 250000))⟩,
    ⟨0, 2, true, ((mkRat (103437) 1000000))⟩,
    ⟨2, 2, false, ((mkRat (132399) 500000))⟩,
    ⟨2, 9, true, ((mkRat (383577) 500000))⟩,
    ⟨3, 1, false, ((mkRat (855107) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (248283) 500000))⟩,
    ⟨20, 0, false, ((mkRat (454599) 500000))⟩,
    ⟨6, 1, true, ((mkRat (43957) 125000))⟩,
    ⟨6, 4, false, ((mkRat (112231) 250000))⟩,
    ⟨6, 5, false, ((mkRat (668177) 1000000))⟩,
    ⟨7, 5, true, ((mkRat (84377) 250000))⟩,
    ⟨8, 6, false, ((mkRat (832599) 1000000))⟩,
    ⟨9, 12, true, ((mkRat (413589) 1000000))⟩,
    ⟨9, 13, true, ((mkRat (85221) 250000))⟩,
    ⟨10, 13, false, ((mkRat (788753) 1000000))⟩,
    ⟨21, 12, false, ((mkRat (27019) 31250))⟩,
    ⟨22, 7, true, ((mkRat (125667) 1000000))⟩,
    ⟨11, 4, true, ((mkRat (3931) 31250))⟩,
    ⟨23, 13, false, ((mkRat (152419) 200000))⟩,
    ⟨14, 7, false, ((mkRat (585459) 1000000))⟩,
    ⟨15, 3, false, ((mkRat (79093) 200000))⟩,
    ⟨17, 11, true, ((mkRat (177177) 200000))⟩,
    ⟨19, 8, true, ((mkRat (707247) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (54379) 500000))⟩,
    ⟨2, 9, true, ((mkRat (385459) 500000))⟩,
    ⟨24, 3, true, ((mkRat (102287) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (853261) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (175923) 200000))⟩,
    ⟨5, 9, false, ((mkRat (22009) 25000))⟩,
    ⟨5, 10, true, ((mkRat (101651) 200000))⟩,
    ⟨20, 0, false, ((mkRat (901123) 1000000))⟩,
    ⟨6, 1, true, ((mkRat (2929) 8000))⟩,
    ⟨6, 4, false, ((mkRat (17219) 40000))⟩,
    ⟨6, 5, false, ((mkRat (329641) 500000))⟩,
    ⟨7, 5, true, ((mkRat (42469) 125000))⟩,
    ⟨8, 6, false, ((mkRat (832313) 1000000))⟩,
    ⟨25, 6, true, ((mkRat (318369) 1000000))⟩,
    ⟨9, 12, true, ((mkRat (111567) 250000))⟩,
    ⟨9, 13, true, ((mkRat (34677) 100000))⟩,
    ⟨21, 12, false, ((mkRat (431751) 500000))⟩,
    ⟨22, 7, true, ((mkRat (1021) 8000))⟩,
    ⟨11, 4, true, ((mkRat (15969) 125000))⟩,
    ⟨23, 13, false, ((mkRat (47269) 62500))⟩,
    ⟨14, 7, false, ((mkRat (72289) 125000))⟩,
    ⟨15, 3, false, ((mkRat (24491) 62500))⟩,
    ⟨26, 10, false, ((mkRat (54967) 62500))⟩,
    ⟨17, 9, false, ((mkRat (440169) 500000))⟩,
    ⟨17, 11, true, ((mkRat (44529) 50000))⟩,
    ⟨19, 8, true, ((mkRat (711809) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (901123) 1000000)), ((mkRat (2929) 8000), (mkRat (853261) 1000000)), ((mkRat (54379) 500000), (mkRat (132399) 500000)), ((mkRat (102287) 1000000), (mkRat (24491) 62500)), ((mkRat (15969) 125000), (mkRat (17219) 40000)), ((mkRat (42469) 125000), (mkRat (329641) 500000)), ((mkRat (318369) 1000000), (mkRat (832313) 1000000)), ((mkRat (1021) 8000), (mkRat (72289) 125000)), ((mkRat (711809) 1000000), 1), ((mkRat (385459) 500000), (mkRat (440169) 500000)), ((mkRat (101651) 200000), (mkRat (54967) 62500)), ((mkRat (44529) 50000), 1), ((mkRat (111567) 250000), (mkRat (431751) 500000)), ((mkRat (34677) 100000), (mkRat (47269) 62500))]⟩⟩

def bittt_node_rmpppmmmmppmmmStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-29529099351) 250000000000)),
    .box (0, 4, 6) false ((mkRat (-1433655827) 15625000000)),
    .box (0, 4, 9) false ((mkRat (-36598081) 244140625)),
    .box (1, 2, 9) true ((mkRat (70865436169) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-17269506599) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-171036341) 4000000000)),
    .box (1, 6, 7) true ((mkRat (-53418033167) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-6069199123) 50000000000)),
    .box (1, 7, 9) false ((mkRat (3497244747) 125000000000)),
    .box (1, 8, 9) false ((mkRat (-2058296247) 62500000000)),
    .box (2, 5, 7) false ((mkRat (-15199270017) 250000000000)),
    .box (2, 5, 8) false ((mkRat (200763103) 12500000000)),
    .box (3, 4, 5) true ((mkRat (-6686024219) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-16241295897) 100000000000)),
    .box (4, 5, 7) true ((mkRat (-6260426781) 62500000000)),
    .box (4, 6, 7) true ((mkRat (-3401957019) 100000000000)),
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 5, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨5, 0, 7, 8, 9⟩ ((5, 8, 9), false)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (246997723) 500000000))),
    (.floor (0, 1, 8) false, ((mkRat (35272897) 100000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (2929) 8000))),
    (.floor (0, 2, 5) true, ((mkRat (124391701) 1000000000))),
    (.floor (0, 3, 4) true, ((mkRat (28007416091) 31250000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (64187254963) 500000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (6558591011) 40000000000))),
    (.floor (1, 3, 8) true, ((mkRat (2502978903) 8000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (768893112103) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (901123) 1000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (112970903139) 500000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (853261) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (494437735227) 500000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (40336746749) 62500000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (401461538389) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (94472320271) 100000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (38579) 50000))),
    (.cap (2, 3, 4) true .box, ((mkRat (175934693681) 250000000000)))], #[⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [17, 2, 19, 0, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (117687) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [21, 9, 46, 8, 37], ⟨areaIndex (3, 4, 5), true, ((mkRat (83907) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [30, 0, 21, 12, 40], ⟨areaIndex (1, 3, 9), true, ((mkRat (13941) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [47, 10, 31, 8, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (153329) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [32, 12, 33, 11, 43], ⟨areaIndex (3, 7, 9), true, ((mkRat (95783) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [32, 3, 25, 11, 44], ⟨areaIndex (0, 7, 8), true, ((mkRat (143191) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [18, 9, 23, 5, 19, 8, 37], ⟨areaIndex (2, 4, 5), true, ((mkRat (1773) 12500))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [17, 13, 26, 1, 19, 8, 39], ⟨areaIndex (1, 3, 5), true, ((mkRat (79251) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 8 9), [22, 16, 33, 3, 48, 51, 42], ⟨areaIndex (1, 8, 9), true, ((mkRat (56673) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [9, 28, 31, 6, 10, 52, 45], ⟨areaIndex (0, 5, 6), true, ((mkRat (51999) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [21, 7, 8, 19, 1, 26, 37], ⟨areaIndex (2, 4, 5), true, ((mkRat (143923) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 5), [53, 14, 9, 24, 2, 29, 37], ⟨areaIndex (4, 5, 8), true, ((mkRat (53331) 500000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [50, 14, 16, 29, 12, 34, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (48957) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [31, 10, 55], ⟨areaIndex (0, 3, 5), true, ((mkRat (144999) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [57, 13, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (146331) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [33, 48, 54], ⟨areaIndex (1, 3, 8), true, ((mkRat (158937) 500000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [27, 28, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (339329) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 33, 58], ⟨areaIndex (3, 4, 8), true, ((mkRat (141957) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [36, 19, 7, 2, 8, 21, 62], ⟨areaIndex (3, 4, 5), true, ((mkRat (136873) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [37, 53, 59, 2, 60, 24, 63], ⟨areaIndex (4, 5, 8), true, ((mkRat (73911) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 64, 13, 59, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (62213) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [66, 31, 55, 10, 0, 53], ⟨areaIndex (1, 3, 6), true, ((mkRat (127437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [66, 31, 55, 10, 8, 64], ⟨areaIndex (3, 4, 6), true, ((mkRat (10931) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [42, 50, 16, 12, 4, 61, 25], ⟨areaIndex (1, 8, 9), true, ((mkRat (15003) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [42, 50, 16, 12, 60, 63, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (138931) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [65, 13, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (166911) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [27, 20, 67], ⟨areaIndex (1, 2, 3), true, ((mkRat (313437) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [33, 48, 69], ⟨areaIndex (1, 3, 8), true, ((mkRat (177279) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [27, 28, 68], ⟨areaIndex (2, 3, 4), true, ((mkRat (5639) 15625))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 33, 70], ⟨areaIndex (3, 4, 8), true, ((mkRat (324931) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [72, 13, 26, 1, 19, 8, 39], ⟨areaIndex (1, 3, 5), true, ((mkRat (32451) 200000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [59, 28, 31, 6, 10, 56, 45], ⟨areaIndex (0, 5, 6), true, ((mkRat (105727) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [31, 10, 77], ⟨areaIndex (0, 3, 5), true, ((mkRat (291727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [36, 19, 7, 2, 8, 21, 74], ⟨areaIndex (3, 4, 5), true, ((mkRat (138177) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [37, 76, 78, 2, 71, 24, 75], ⟨areaIndex (4, 5, 8), true, ((mkRat (80149) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 79, 13, 78, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (309761) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [81, 31, 77, 10, 0, 76], ⟨areaIndex (1, 3, 6), true, ((mkRat (128537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [81, 31, 77, 10, 8, 79], ⟨areaIndex (3, 4, 6), true, ((mkRat (22003) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [42, 50, 16, 12, 4, 73, 25], ⟨areaIndex (1, 8, 9), true, ((mkRat (154279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [42, 50, 16, 12, 71, 75, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (9287) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [80, 13, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (173149) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [27, 20, 82], ⟨areaIndex (1, 2, 3), true, ((mkRat (314537) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [33, 48, 84], ⟨areaIndex (1, 3, 8), true, ((mkRat (358807) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [27, 28, 83], ⟨areaIndex (2, 3, 4), true, ((mkRat (45253) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 33, 85], ⟨areaIndex (3, 4, 8), true, ((mkRat (5228) 15625))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [87, 13, 26, 1, 19, 8, 39], ⟨areaIndex (1, 3, 5), true, ((mkRat (1299) 8000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [78, 28, 31, 6, 10, 56, 45], ⟨areaIndex (0, 5, 6), true, ((mkRat (21191) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [89, 38, 40], ⟨areaIndex (0, 2, 4), false, ((mkRat (426397) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [31, 10, 92], ⟨areaIndex (0, 3, 5), true, ((mkRat (58391) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [36, 19, 7, 2, 8, 21, 89], ⟨areaIndex (3, 4, 5), true, ((mkRat (276491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [37, 91, 94, 2, 86, 24, 90], ⟨areaIndex (4, 5, 8), true, ((mkRat (6543) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 95, 13, 94, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (123877) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [97, 31, 92, 10, 0, 91], ⟨areaIndex (1, 3, 6), true, ((mkRat (128583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [97, 31, 92, 10, 8, 95], ⟨areaIndex (3, 4, 6), true, ((mkRat (176083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [42, 50, 16, 12, 4, 88, 25], ⟨areaIndex (1, 8, 9), true, ((mkRat (154771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [42, 50, 16, 12, 86, 90, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (151199) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [96, 13, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (13983) 40000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [27, 20, 98], ⟨areaIndex (1, 2, 3), true, ((mkRat (314583) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [33, 48, 100], ⟨areaIndex (1, 3, 8), true, ((mkRat (359299) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [27, 28, 99], ⟨areaIndex (2, 3, 4), true, ((mkRat (362083) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 33, 101], ⟨areaIndex (3, 4, 8), true, ((mkRat (337199) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [103, 13, 26, 1, 19, 8, 93], ⟨areaIndex (1, 3, 5), true, ((mkRat (162469) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [94, 28, 31, 6, 10, 56, 45], ⟨areaIndex (0, 5, 6), true, ((mkRat (21197) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [105, 38, 40], ⟨areaIndex (0, 2, 4), false, ((mkRat (170547) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [31, 10, 108], ⟨areaIndex (0, 3, 5), true, ((mkRat (58397) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [36, 19, 7, 2, 8, 21, 105], ⟨areaIndex (3, 4, 5), true, ((mkRat (138249) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [37, 107, 110, 2, 102, 24, 106], ⟨areaIndex (4, 5, 8), true, ((mkRat (164461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [40, 111, 13, 110, 40], ⟨areaIndex (0, 3, 5), false, ((mkRat (309689) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [113, 31, 108, 10, 0, 107], ⟨areaIndex (1, 3, 6), true, ((mkRat (128599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [113, 31, 108, 10, 8, 111], ⟨areaIndex (3, 4, 6), true, ((mkRat (88043) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [42, 50, 16, 12, 4, 104, 25], ⟨areaIndex (1, 8, 9), true, ((mkRat (38707) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [42, 50, 16, 12, 102, 106, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (37973) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [112, 13, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (350461) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [27, 20, 114], ⟨areaIndex (1, 2, 3), true, ((mkRat (314599) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [33, 48, 116], ⟨areaIndex (1, 3, 8), true, ((mkRat (89839) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [27, 28, 115], ⟨areaIndex (2, 3, 4), true, ((mkRat (181043) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 33, 117], ⟨areaIndex (3, 4, 8), true, ((mkRat (84473) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [119, 13, 26, 1, 19, 8, 109], ⟨areaIndex (1, 3, 5), true, ((mkRat (81241) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [110, 28, 31, 6, 10, 56, 45], ⟨areaIndex (0, 5, 6), true, ((mkRat (105989) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 35, 120, 16, 4, 50, 43], ⟨areaIndex (1, 7, 9), true, ((mkRat (2179) 15625))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [121, 38, 40], ⟨areaIndex (0, 2, 4), false, ((mkRat (213183) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [31, 10, 124], ⟨areaIndex (0, 3, 5), true, ((mkRat (291989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [37, 123, 127, 2, 118, 24, 122], ⟨areaIndex (4, 5, 8), true, ((mkRat (20587) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [113, 31, 124, 10, 0, 123], ⟨areaIndex (1, 3, 6), true, ((mkRat (128601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [42, 50, 16, 12, 118, 122, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (76039) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [45, 115, 28, 27, 19, 123, 23], ⟨areaIndex (1, 5, 6), true, ((mkRat (51091) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [128, 13, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (43837) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [27, 20, 129], ⟨areaIndex (1, 2, 3), true, ((mkRat (314601) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 33, 130], ⟨areaIndex (3, 4, 8), true, ((mkRat (169039) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [133, 13, 26, 1, 19, 8, 126], ⟨areaIndex (1, 3, 5), true, ((mkRat (162483) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [127, 28, 31, 6, 10, 56, 45], ⟨areaIndex (0, 5, 6), true, ((mkRat (10599) 100000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [21, 136, 8, 131, 1, 31, 37], ⟨areaIndex (4, 5, 6), true, ((mkRat (130511) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [131, 2, 136], ⟨areaIndex (0, 1, 6), true, ((mkRat (75293) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [31, 10, 136], ⟨areaIndex (0, 3, 5), true, ((mkRat (29199) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [137, 13, 136], ⟨areaIndex (0, 4, 6), true, ((mkRat (329501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [37, 135, 139, 2, 132, 24, 134], ⟨areaIndex (4, 5, 8), true, ((mkRat (82379) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [42, 50, 16, 12, 132, 134, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (152127) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [141, 13, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (175379) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 33, 142], ⟨areaIndex (3, 4, 8), true, ((mkRat (338127) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 35, 144, 16, 143, 50, 43], ⟨areaIndex (4, 7, 9), true, ((mkRat (6283) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 50, 145], ⟨areaIndex (3, 4, 7), true, ((mkRat (172929) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, false⟩, [40, 115, 140, 10, 11, 146], ⟨areaIndex (3, 6, 7), true, ((mkRat (31221) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 126 (0, 2, 4) true, [((mkRat (213183) 250000), []), (-1, [1])]⟩,
    ⟨.endpoint 11 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 121 (2, 3, 4) true, [((mkRat (318957) 500000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 32 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 34 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 24 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 19 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 26 (2, 3, 5) true, [((mkRat (-279) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 147 (3, 6, 7) false, [((mkRat (-31221) 200000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 138 (0, 1, 6) false, [((mkRat (-75293) 250000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 30 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 33 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 31 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 10 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 13 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 140 (0, 4, 6) false, [((mkRat (-329501) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 125 (1, 7, 9) false, [((mkRat (-2179) 15625), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 129 (1, 3, 6) false, [((mkRat (-128601) 1000000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (0, 2, 3, 9) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.top .deficits, [((mkRat (-2029) 250), []), (2, [2]), (3, [2, 3]), (-5, [2, 8]), (2, [3]), (-5, [3, 11]), (5, [8]), (5, [11])]⟩],
    [⟨0, 2, true, ((mkRat (108993) 1000000))⟩,
    ⟨1, 1, false, ((mkRat (213183) 250000))⟩,
    ⟨2, 2, false, ((mkRat (261781) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (385791) 500000))⟩,
    ⟨3, 3, true, ((mkRat (25801) 250000))⟩,
    ⟨4, 1, false, ((mkRat (827529) 1000000))⟩,
    ⟨5, 10, false, ((mkRat (109929) 125000))⟩,
    ⟨6, 9, false, ((mkRat (88019) 100000))⟩,
    ⟨6, 10, true, ((mkRat (31897) 62500))⟩,
    ⟨7, 0, false, ((mkRat (2243) 2500))⟩,
    ⟨8, 1, true, ((mkRat (74489) 200000))⟩,
    ⟨8, 4, false, ((mkRat (82101) 200000))⟩,
    ⟨8, 5, false, ((mkRat (64631) 100000))⟩,
    ⟨9, 5, true, ((mkRat (34251) 100000))⟩,
    ⟨10, 6, false, ((mkRat (81009) 100000))⟩,
    ⟨11, 6, true, ((mkRat (335679) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (452859) 1000000))⟩,
    ⟨12, 13, true, ((mkRat (43539) 125000))⟩,
    ⟨13, 12, false, ((mkRat (21581) 25000))⟩,
    ⟨14, 7, false, ((mkRat (556751) 1000000))⟩,
    ⟨15, 7, true, ((mkRat (64793) 500000))⟩,
    ⟨16, 4, true, ((mkRat (32087) 250000))⟩,
    ⟨17, 6, true, ((mkRat (171437) 500000))⟩,
    ⟨18, 13, false, ((mkRat (750041) 1000000))⟩,
    ⟨19, 7, false, ((mkRat (550731) 1000000))⟩,
    ⟨20, 3, false, ((mkRat (24481) 62500))⟩,
    ⟨21, 13, true, ((mkRat (175459) 500000))⟩,
    ⟨22, 10, false, ((mkRat (879409) 1000000))⟩,
    ⟨23, 11, true, ((mkRat (178279) 200000))⟩,
    ⟨24, 8, true, ((mkRat (28497) 40000))⟩,
    ⟨0, 2, true, ((mkRat (56191) 500000))⟩,
    ⟨2, 2, false, ((mkRat (261347) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (774063) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (20731) 200000))⟩,
    ⟨4, 1, false, ((mkRat (12921) 15625))⟩,
    ⟨5, 10, false, ((mkRat (219719) 250000))⟩,
    ⟨6, 9, false, ((mkRat (176007) 200000))⟩,
    ⟨6, 10, true, ((mkRat (257637) 500000))⟩,
    ⟨7, 0, false, ((mkRat (35857) 40000))⟩,
    ⟨8, 1, true, ((mkRat (375607) 1000000))⟩,
    ⟨8, 4, false, ((mkRat (407237) 1000000))⟩,
    ⟨8, 5, false, ((mkRat (644831) 1000000))⟩,
    ⟨9, 5, true, ((mkRat (17167) 50000))⟩,
    ⟨10, 6, false, ((mkRat (808929) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (230423) 500000))⟩,
    ⟨12, 13, true, ((mkRat (70313) 200000))⟩,
    ⟨13, 12, false, ((mkRat (862587) 1000000))⟩,
    ⟨14, 7, false, ((mkRat (545753) 1000000))⟩,
    ⟨15, 7, true, ((mkRat (32883) 250000))⟩,
    ⟨16, 4, true, ((mkRat (32147) 250000))⟩,
    ⟨17, 6, true, ((mkRat (171567) 500000))⟩,
    ⟨18, 13, false, ((mkRat (93677) 125000))⟩,
    ⟨20, 3, false, ((mkRat (389373) 1000000))⟩,
    ⟨21, 13, true, ((mkRat (353321) 1000000))⟩,
    ⟨22, 10, false, ((mkRat (219713) 250000))⟩,
    ⟨23, 11, true, ((mkRat (55877) 62500))⟩,
    ⟨24, 8, true, ((mkRat (178413) 250000))⟩,
    ⟨0, 2, true, ((mkRat (56231) 500000))⟩,
    ⟨2, 2, false, ((mkRat (260681) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (387129) 500000))⟩,
    ⟨3, 3, true, ((mkRat (20749) 200000))⟩,
    ⟨4, 1, false, ((mkRat (41313) 50000))⟩,
    ⟨5, 10, false, ((mkRat (878839) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (176003) 200000))⟩,
    ⟨6, 10, true, ((mkRat (515719) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (111787) 125000))⟩,
    ⟨8, 1, true, ((mkRat (377517) 1000000))⟩,
    ⟨8, 4, false, ((mkRat (405049) 1000000))⟩,
    ⟨8, 5, false, ((mkRat (128513) 200000))⟩,
    ⟨9, 5, true, ((mkRat (343959) 1000000))⟩,
    ⟨10, 6, false, ((mkRat (807659) 1000000))⟩,
    ⟨12, 12, true, ((mkRat (230787) 500000))⟩,
    ⟨13, 12, false, ((mkRat (13474) 15625))⟩,
    ⟨14, 7, false, ((mkRat (541417) 1000000))⟩,
    ⟨15, 7, true, ((mkRat (131589) 1000000))⟩,
    ⟨16, 4, true, ((mkRat (32171) 250000))⟩,
    ⟨17, 6, true, ((mkRat (21447) 62500))⟩,
    ⟨18, 13, false, ((mkRat (748249) 1000000))⟩,
    ⟨20, 3, false, ((mkRat (194659) 500000))⟩,
    ⟨21, 13, true, ((mkRat (353933) 1000000))⟩,
    ⟨23, 11, true, ((mkRat (894243) 1000000))⟩,
    ⟨24, 8, true, ((mkRat (713729) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (111787) 125000)), ((mkRat (377517) 1000000), (mkRat (41313) 50000)), ((mkRat (56231) 500000), (mkRat (260681) 1000000)), ((mkRat (20749) 200000), (mkRat (194659) 500000)), ((mkRat (32171) 250000), (mkRat (405049) 1000000)), ((mkRat (343959) 1000000), (mkRat (128513) 200000)), ((mkRat (21447) 62500), (mkRat (807659) 1000000)), ((mkRat (131589) 1000000), (mkRat (541417) 1000000)), ((mkRat (713729) 1000000), 1), ((mkRat (387129) 500000), (mkRat (176003) 200000)), ((mkRat (515719) 1000000), (mkRat (878839) 1000000)), ((mkRat (894243) 1000000), 1), ((mkRat (230787) 500000), (mkRat (13474) 15625)), ((mkRat (353933) 1000000), (mkRat (748249) 1000000))]⟩⟩

def bittt_node_rmpppmmmmppmmmEnd : WeightedLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (-2017787331) 15625000000)),
    .box (0, 4, 6) false ((mkRat (-66184308197) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-85133597909) 500000000000)),
    .box (1, 2, 9) true ((mkRat (8424137619) 250000000000)),
    .box (1, 5, 7) true ((mkRat (-47038571587) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-52294076977) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (-136443605223) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-147403738113) 1000000000000)),
    .box (1, 7, 9) false ((mkRat (4300998477) 250000000000)),
    .box (1, 8, 9) false ((mkRat (-44750825571) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-11426821291) 125000000000)),
    .box (2, 5, 8) false ((mkRat (-10001910859) 500000000000)),
    .box (2, 5, 9) false ((mkRat (85253986727) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-52934156373) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-95999590029) 500000000000)),
    .box (3, 6, 8) false ((mkRat (28683108517) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-112404698383) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (66761962753) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-54332235591) 1000000000000)),
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 5, .triangle (0, 1, 2), 5, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨5, 0, 7, 8, 9⟩ ((5, 8, 9), false)], ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (377517) 1000000))),
    (.floor (0, 2, 5) true, ((mkRat (129850369803) 1000000000000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (449256097221) 500000000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (4146368609) 31250000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (6857535527) 40000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (4618256331) 6250000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (111787) 125000))),
    (.cap (0, 2, 4) true .box, ((mkRat (41313) 50000))),
    (.cap (0, 3, 4) true .box, ((mkRat (98833262981) 100000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (78511617499) 125000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (399873804601) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (471000604911) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (133100802771) 250000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (173462539683) 250000000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [41, 32, 11], ⟨areaIndex (0, 8, 9), false, ((mkRat (285001) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [16, 2, 18, 0, 35], ⟨areaIndex (1, 3, 5), true, ((mkRat (6123) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [20, 8, 45, 7, 36], ⟨areaIndex (3, 4, 5), true, ((mkRat (88261) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [46, 9, 30, 7, 39], ⟨areaIndex (3, 4, 6), true, ((mkRat (159177) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [31, 11, 32, 10, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (4803) 50000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [17, 8, 21, 3, 18, 7, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (18063) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [16, 12, 23, 1, 18, 7, 37], ⟨areaIndex (1, 3, 5), true, ((mkRat (81969) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [8, 25, 30, 4, 9, 49, 43], ⟨areaIndex (0, 5, 6), true, ((mkRat (26841) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [20, 5, 7, 18, 1, 23, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (9209) 62500))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 5), [50, 13, 8, 22, 2, 28, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (27293) 250000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [48, 13, 15, 28, 11, 33, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (98399) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [30, 9, 51], ⟨areaIndex (0, 3, 5), true, ((mkRat (73341) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [53, 12, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (73793) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [24, 25, 47], ⟨areaIndex (2, 3, 4), true, ((mkRat (345177) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 32, 54], ⟨areaIndex (3, 4, 8), true, ((mkRat (284399) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [35, 18, 5, 2, 7, 20, 57], ⟨areaIndex (3, 4, 5), true, ((mkRat (284813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [36, 50, 55, 2, 56, 22, 58], ⟨areaIndex (4, 5, 8), true, ((mkRat (29993) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [38, 59, 12, 55, 38], ⟨areaIndex (0, 3, 5), false, ((mkRat (15263) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [61, 30, 51, 9, 0, 50], ⟨areaIndex (1, 3, 6), true, ((mkRat (2042) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [61, 30, 51, 9, 7, 59], ⟨areaIndex (3, 4, 6), true, ((mkRat (90127) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [40, 48, 15, 11, 56, 58, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (6977) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [60, 12, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (67193) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 19, 62], ⟨areaIndex (1, 2, 3), true, ((mkRat (19793) 62500))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [24, 25, 63], ⟨areaIndex (2, 3, 4), true, ((mkRat (183127) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 32, 64], ⟨areaIndex (3, 4, 8), true, ((mkRat (16277) 50000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [66, 12, 23, 1, 18, 7, 37], ⟨areaIndex (1, 3, 5), true, ((mkRat (8409) 50000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [55, 25, 30, 4, 9, 52, 43], ⟨areaIndex (0, 5, 6), true, ((mkRat (10967) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [30, 9, 70], ⟨areaIndex (0, 3, 5), true, ((mkRat (29567) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [35, 18, 5, 2, 7, 20, 67], ⟨areaIndex (3, 4, 5), true, ((mkRat (143733) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [36, 69, 71, 2, 65, 22, 68], ⟨areaIndex (4, 5, 8), true, ((mkRat (81437) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [38, 72, 12, 71, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (149) 1600))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [38, 72, 12, 71, 38], ⟨areaIndex (0, 3, 5), false, ((mkRat (607867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [75, 30, 70, 9, 0, 69], ⟨areaIndex (1, 3, 6), true, ((mkRat (32977) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [75, 30, 70, 9, 7, 72], ⟨areaIndex (3, 4, 6), true, ((mkRat (181447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [40, 48, 15, 11, 65, 68, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (18653) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [73, 12, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (174437) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 19, 76], ⟨areaIndex (1, 2, 3), true, ((mkRat (79477) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [24, 25, 77], ⟨areaIndex (2, 3, 4), true, ((mkRat (367447) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 32, 78], ⟨areaIndex (3, 4, 8), true, ((mkRat (41903) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [80, 12, 23, 1, 18, 7, 37], ⟨areaIndex (1, 3, 5), true, ((mkRat (168317) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [71, 25, 30, 4, 9, 52, 43], ⟨areaIndex (0, 5, 6), true, ((mkRat (109979) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [30, 9, 84], ⟨areaIndex (0, 3, 5), true, ((mkRat (295979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [35, 18, 5, 74, 7, 20, 81], ⟨areaIndex (3, 4, 5), true, ((mkRat (287649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [36, 83, 85, 74, 79, 22, 82], ⟨areaIndex (4, 5, 8), true, ((mkRat (166381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [38, 86, 12, 85, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (46577) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [38, 86, 12, 85, 38], ⟨areaIndex (0, 3, 5), false, ((mkRat (151921) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [89, 30, 84, 9, 0, 83], ⟨areaIndex (1, 3, 6), true, ((mkRat (131969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [89, 30, 84, 9, 7, 86], ⟨areaIndex (3, 4, 6), true, ((mkRat (18153) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [40, 48, 15, 11, 79, 82, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (151901) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [87, 12, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (352381) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 19, 90], ⟨areaIndex (1, 2, 3), true, ((mkRat (317969) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [24, 25, 91], ⟨areaIndex (2, 3, 4), true, ((mkRat (36753) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 32, 92], ⟨areaIndex (3, 4, 8), true, ((mkRat (337901) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [94, 12, 23, 1, 18, 7, 37], ⟨areaIndex (1, 3, 5), true, ((mkRat (42081) 250000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [85, 25, 30, 4, 9, 52, 43], ⟨areaIndex (0, 5, 6), true, ((mkRat (110021) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [30, 9, 98], ⟨areaIndex (0, 3, 5), true, ((mkRat (296021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [35, 18, 5, 88, 7, 20, 95], ⟨areaIndex (3, 4, 5), true, ((mkRat (71917) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [36, 97, 99, 88, 93, 22, 96], ⟨areaIndex (4, 5, 8), true, ((mkRat (16733) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [38, 100, 12, 99, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (46579) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [38, 100, 12, 99, 38], ⟨areaIndex (0, 3, 5), false, ((mkRat (121533) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [103, 30, 98, 9, 0, 97], ⟨areaIndex (1, 3, 6), true, ((mkRat (65987) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [103, 30, 98, 9, 7, 100], ⟨areaIndex (3, 4, 6), true, ((mkRat (90769) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [40, 48, 15, 11, 93, 96, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (152633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 5, false⟩, [43, 105, 25, 24, 18, 97, 21], ⟨areaIndex (1, 5, 6), true, ((mkRat (12887) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [101, 12, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (35333) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 19, 104], ⟨areaIndex (1, 2, 3), true, ((mkRat (158987) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [24, 25, 105], ⟨areaIndex (2, 3, 4), true, ((mkRat (183769) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 32, 106], ⟨areaIndex (3, 4, 8), true, ((mkRat (338633) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [109, 12, 23, 1, 18, 7, 37], ⟨areaIndex (1, 3, 5), true, ((mkRat (6733) 40000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [99, 25, 30, 4, 9, 52, 43], ⟨areaIndex (0, 5, 6), true, ((mkRat (55013) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [30, 9, 113], ⟨areaIndex (0, 3, 5), true, ((mkRat (148013) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [35, 18, 5, 102, 7, 20, 110], ⟨areaIndex (3, 4, 5), true, ((mkRat (28767) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [36, 112, 114, 102, 108, 22, 111], ⟨areaIndex (4, 5, 8), true, ((mkRat (83793) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [38, 115, 12, 114, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (93159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [40, 48, 15, 11, 108, 111, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (2388) 15625))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [116, 12, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (176793) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 32, 118], ⟨areaIndex (3, 4, 8), true, ((mkRat (21177) 62500))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [114, 25, 30, 4, 9, 52, 43], ⟨areaIndex (0, 5, 6), true, ((mkRat (110027) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [30, 9, 121], ⟨areaIndex (0, 3, 5), true, ((mkRat (296027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [36, 112, 122, 117, 119, 22, 120], ⟨areaIndex (4, 5, 8), true, ((mkRat (20957) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [40, 48, 15, 11, 119, 120, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (76443) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [123, 12, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (44207) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 32, 124], ⟨areaIndex (3, 4, 8), true, ((mkRat (169443) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [36, 112, 122, 117, 125, 22, 126], ⟨areaIndex (4, 5, 8), true, ((mkRat (83837) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [40, 48, 15, 11, 125, 126, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (152901) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [127, 12, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (176837) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 32, 128], ⟨areaIndex (3, 4, 8), true, ((mkRat (338901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [36, 112, 122, 117, 129, 22, 130], ⟨areaIndex (4, 5, 8), true, ((mkRat (167679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [40, 48, 15, 11, 129, 130, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (30581) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [131, 12, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (353679) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 32, 132], ⟨areaIndex (3, 4, 8), true, ((mkRat (67781) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 34, 134, 15, 133, 48, 41], ⟨areaIndex (4, 7, 9), true, ((mkRat (158231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [36, 112, 122, 117, 133, 22, 134], ⟨areaIndex (4, 5, 8), true, ((mkRat (167681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [40, 48, 15, 11, 133, 134, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (76453) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [136, 12, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (353681) 1000000))⟩⟩]⟩, .unit ⟨[.physical ⟨.width, [(1, [1]), (-1, [3])]⟩,
    .endpoint 11 false,
    .physical ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    .endpoint 0 true,
    .endpoint 1 true,
    .endpoint 2 true,
    .endpoint 5 true,
    .endpoint 7 true,
    .endpoint 8 false,
    .endpoint 9 true,
    .endpoint 10 false,
    .endpoint 12 false,
    .endpoint 13 false,
    .physical ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    .endpoint 0 false,
    .endpoint 2 false,
    .endpoint 6 true,
    .physical ⟨.endpoint 6 (0, 2, 6) true, [((mkRat (-93) 1000), []), (1, [1, 7])]⟩,
    .endpoint 4 true,
    .physical ⟨.endpoint 9 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    .physical ⟨.endpoint 10 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    .endpoint 3 false,
    .endpoint 4 false,
    .endpoint 6 false,
    .endpoint 10 true,
    .physical ⟨.endpoint 12 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    .endpoint 1 false,
    .endpoint 13 true,
    .physical ⟨.endpoint 138 (0, 4, 8) false, [((mkRat (-353681) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    .physical ⟨.endpoint 15 (0, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [8, 13]), (1, [9, 12])]⟩,
    .physical ⟨.endpoint 44 (0, 8, 9) false, [((mkRat (285001) 500000), []), (1, [10, 13]), (-1, [11, 12])]⟩,
    .physical ⟨.endpoint 18 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    .endpoint 9 false,
    .physical ⟨.endpoint 42 (1, 3, 4) true, [((mkRat (-116899197229) 250000000000), []), (1, [0]), (-1, [0, 3]), (1, [2, 3])]⟩,
    .physical ⟨.endpoint 21 (1, 4, 5) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    .endpoint 3 true,
    .endpoint 11 true,
    .physical ⟨.endpoint 22 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    .endpoint 5 false,
    .endpoint 7 false,
    .physical ⟨.endpoint 107 (1, 5, 6) true, [((mkRat (-12887) 125000), []), (-1, [0, 4]), (1, [0, 6]), (1, [4, 7]), (-1, [5, 6])]⟩,
    .physical ⟨.endpoint 23 (2, 3, 5) true, [((mkRat (-279) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    .physical ⟨.endpoint 24 (2, 3, 6) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 7]), (-1, [2, 6]), (1, [7])]⟩,
    .physical ⟨.endpoint 25 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    .physical ⟨.endpoint 26 (2, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [1, 5]), (1, [1, 7]), (-1, [4, 7]), (1, [5, 6])]⟩,
    .physical ⟨.endpoint 27 (2, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [1, 7]), (1, [1, 9]), (-1, [6, 9]), (1, [7, 8])]⟩,
    .physical ⟨.endpoint 29 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    .endpoint 8 true,
    .physical ⟨.endpoint 30 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    .physical ⟨.endpoint 31 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    .physical ⟨.endpoint 48 (3, 7, 9) true, [((mkRat (-4803) 50000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    .physical ⟨.endpoint 33 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    .physical ⟨.endpoint 135 (4, 7, 9) false, [((mkRat (-158231) 1000000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    .physical ⟨.endpoint 137 (4, 8, 9) false, [((mkRat (-76453) 500000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    .physical ⟨.endpoint 34 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    .physical ⟨.relation (.quad (0, 2, 3, 9) [6] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 12]), (1, [13])]⟩,
    .physical ⟨.relation (.quad (0, 2, 7, 4) [5, 6] false), [((mkRat (-93) 125), []), (1, [1, 9]), (-1, [3, 9]), (1, [8])]⟩,
    .physical ⟨.relation (.contact 2), [(1, [0, 1]), (-1, [0, 3])]⟩,
    .endpoint 12 true], [(25, [0, 1]), (1435, [2]), (2128, [2, 3]), (7966, [2, 4]), (308, [2, 5]), (2161, [2, 6]), (52, [2, 7]), (3109, [2, 8]), (551, [2, 9]), (2698, [2, 10]), (512, [2, 11]), (1445, [2, 12]), (3532, [13, 14]), (1855, [13, 15]), (8639, [13, 6]), (264, [13, 16]), (321, [13, 10]), (81, [17, 18]), (5, [17, 1]), (370, [19, 8]), (276, [20, 14]), (7064, [20, 4]), (286, [20, 15]), (2317, [20, 21]), (1476, [20, 22]), (2743, [20, 6]), (255, [20, 23]), (1813, [20, 8]), (386, [20, 24]), (170, [20, 11]), (3975, [25, 3]), (1083, [25, 26]), (2789, [25, 5]), (26, [25, 21]), (710, [25, 7]), (277, [25, 9]), (23, [25, 24]), (162, [25, 1]), (7, [25, 27]), (34, [28, 1]), (2, [29, 6]), (391, [29, 8]), (19, [29, 24]), (187, [30, 1]), (3612, [31]), (277, [31, 14]), (1124, [31, 26]), (2613, [31, 5]), (26, [31, 21]), (487, [31, 6]), (291, [31, 32]), (220, [33, 1]), (5660, [34]), (1124, [34, 4]), (283, [34, 15]), (26, [34, 35]), (6573, [34, 6]), (1834, [34, 7]), (914, [34, 8]), (291, [34, 9]), (222, [34, 10]), (602, [34, 36]), (64, [34, 12]), (1237, [37]), (121, [37, 4]), (161, [37, 15]), (219, [37, 35]), (647, [37, 38]), (59, [37, 39]), (1415, [37, 32]), (221, [37, 36]), (2, [37, 27]), (185, [40, 8]), (3, [40, 1]), (1855, [41, 5]), (7952, [41, 38]), (9561, [41, 7]), (1034, [42, 38]), (936, [43, 5]), (1853, [43, 38]), (57, [43, 8]), (13, [43, 9]), (691, [44, 4]), (4640, [44, 15]), (10000, [44, 6]), (5, [44, 36]), (1669, [45]), (691, [45, 4]), (246, [45, 15]), (2214, [45, 6]), (235, [45, 32]), (51, [46, 6]), (363, [46, 47]), (551, [46, 32]), (226, [46, 10]), (10, [46, 36]), (2251, [48]), (255, [48, 26]), (219, [48, 15]), (7873, [48, 6]), (185, [48, 47]), (175, [48, 32]), (8, [48, 36]), (1101, [49, 4]), (911, [49, 8]), (91, [49, 10]), (190, [50, 1]), (609, [51, 12]), (353, [52, 1]), (187, [53, 1]), (2641, [54]), (365, [54, 35]), (395, [54, 6]), (366, [54, 8]), (551, [54, 32]), (483, [54, 10]), (570, [55, 10]), (67, [56, 1]), (81, [57, 1]), (25, [14, 14, 4]), (2, [3, 14, 18]), (14, [14, 14, 22]), (101, [14, 4, 26]), (69, [14, 4, 35]), (81, [14, 4, 6]), (26, [14, 4, 32]), (9, [14, 4, 10]), (7, [14, 4, 1]), (25, [14, 15, 35]), (129, [14, 15, 18]), (12, [14, 15, 8]), (12, [14, 15, 10]), (14, [14, 35, 35]), (102, [14, 35, 7]), (52, [14, 35, 8]), (29, [14, 35, 10]), (4, [14, 35, 12]), (391, [14, 18, 38]), (61, [3, 18, 8]), (12, [14, 22, 10]), (27, [3, 22, 1]), (6, [14, 18, 1]), (4, [14, 18, 27]), (47, [14, 38, 10]), (17, [3, 23, 8]), (4, [14, 39, 10]), (21, [14, 32, 10]), (66, [3, 24, 1]), (111, [26, 26, 38]), (33, [4, 4, 32]), (10, [4, 15, 18]), (138, [4, 15, 8]), (208, [26, 5, 8]), (12, [4, 15, 32]), (241, [4, 35, 32]), (244, [4, 21, 1]), (131, [26, 38, 23]), (144, [4, 6, 32]), (1, [4, 38, 1]), (34, [4, 23, 32]), (33, [4, 7, 8]), (38, [26, 39, 8]), (46, [4, 7, 32]), (33, [4, 47, 1]), (11, [4, 32, 32]), (348, [4, 32, 10]), (3, [26, 9, 1]), (306, [4, 24, 1]), (12, [15, 15, 8]), (114, [5, 35, 8]), (14, [15, 35, 32]), (10, [15, 35, 10]), (13, [5, 21, 1]), (3, [15, 18, 6]), (109, [15, 18, 7]), (55, [5, 18, 8]), (7, [5, 18, 32]), (10, [5, 38, 8]), (107, [15, 6, 8]), (3, [5, 38, 11]), (49, [15, 23, 8]), (1, [15, 23, 1]), (29, [15, 7, 8]), (116, [15, 8, 8]), (62, [15, 8, 24]), (2, [5, 47, 1]), (6, [15, 8, 1]), (14, [15, 8, 58]), (12, [5, 32, 10]), (33, [15, 32, 11]), (5, [5, 10, 10]), (12, [5, 24, 1]), (47, [15, 10, 11]), (12, [5, 1, 11]), (7, [35, 21, 1]), (78, [35, 6, 8]), (17, [35, 6, 32]), (17, [35, 6, 10]), (83, [21, 6, 1]), (7, [35, 7, 8]), (94, [35, 8, 32]), (105, [21, 8, 1]), (82, [35, 8, 12]), (6, [35, 9, 32]), (10, [21, 32, 32]), (96, [35, 32, 10]), (34, [35, 9, 1]), (5, [21, 32, 1]), (81, [21, 10, 1]), (78, [35, 10, 27]), (295, [38, 38, 23]), (84, [6, 23, 32]), (260, [6, 7, 8]), (12, [6, 47, 1]), (45, [6, 8, 12]), (98, [6, 32, 10]), (17, [6, 32, 58]), (83, [6, 24, 1]), (57, [6, 10, 27]), (17, [6, 1, 11]), (12, [23, 32, 32]), (28, [7, 8, 32]), (2, [7, 32, 10]), (2, [7, 24, 1]), (39, [47, 8, 1]), (85, [8, 8, 12]), (168, [8, 32, 10]), (17, [8, 9, 1]), (32, [8, 32, 58]), (62, [8, 32, 12]), (44, [47, 10, 1]), (93, [8, 24, 1]), (16, [8, 1, 11]), (23, [32, 32, 58]), (126, [32, 10, 10]), (21, [9, 24, 1]), (16, [32, 1, 11]), (104, [24, 10, 1]), (69, [10, 10, 27]), (1, [10, 1, 11]), (55, [24, 1, 12])]⟩⟩

def bittt_node_rmpppmmmmppmmmStage0Input : Box := [((mkRat (347) 500), (mkRat (478541) 500000)), ((mkRat (167141) 500000), (mkRat (899437) 1000000)), ((mkRat (5169) 50000), (mkRat (152573) 500000)), ((mkRat (97161) 1000000), (mkRat (24719) 62500)), ((mkRat (12437) 100000), (mkRat (62361) 125000)), ((mkRat (322873) 1000000), (mkRat (144271) 200000)), ((mkRat (78819) 250000), (mkRat (43543) 50000)), ((mkRat (125593) 1000000), (mkRat (631489) 1000000)), ((mkRat (1918) 3125), 1), ((mkRat (378723) 500000), (mkRat (440637) 500000)), ((mkRat (24029) 50000), (mkRat (440227) 500000)), ((mkRat (81749) 100000), 1), ((mkRat (82669) 200000), (mkRat (43231) 50000)), ((mkRat (340821) 1000000), (mkRat (788967) 1000000))]

def bittt_node_rmpppmmmmppmmmStage0Facts0 : List SFact := (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))

def bittt_node_rmpppmmmmppmmmStage0SignData1 : List SignStep := (bittt_node_rmpppmmmmppmmmStage0.signs.drop 0).take 8
def bittt_node_rmpppmmmmppmmmStage0Facts1 : List SFact := bittt_node_rmpppmmmmppmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmmStage0Facts0
theorem bittt_node_rmpppmmmmppmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts0 bittt_node_rmpppmmmmppmmmStage0SignData1 = some bittt_node_rmpppmmmmppmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage0SignData2 : List SignStep := (bittt_node_rmpppmmmmppmmmStage0.signs.drop 8).take 8
def bittt_node_rmpppmmmmppmmmStage0Facts2 : List SFact := bittt_node_rmpppmmmmppmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmmStage0Facts1
theorem bittt_node_rmpppmmmmppmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts1 bittt_node_rmpppmmmmppmmmStage0SignData2 = some bittt_node_rmpppmmmmppmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage0SignData3 : List SignStep := (bittt_node_rmpppmmmmppmmmStage0.signs.drop 16).take 8
def bittt_node_rmpppmmmmppmmmStage0Facts3 : List SFact := bittt_node_rmpppmmmmppmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmmStage0Facts2
theorem bittt_node_rmpppmmmmppmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts2 bittt_node_rmpppmmmmppmmmStage0SignData3 = some bittt_node_rmpppmmmmppmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage0SignData4 : List SignStep := (bittt_node_rmpppmmmmppmmmStage0.signs.drop 24).take 8
def bittt_node_rmpppmmmmppmmmStage0Facts4 : List SFact := bittt_node_rmpppmmmmppmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmmStage0Facts3
theorem bittt_node_rmpppmmmmppmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts3 bittt_node_rmpppmmmmppmmmStage0SignData4 = some bittt_node_rmpppmmmmppmmmStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage0SignData5 : List SignStep := (bittt_node_rmpppmmmmppmmmStage0.signs.drop 32).take 7
def bittt_node_rmpppmmmmppmmmStage0Facts5 : List SFact := bittt_node_rmpppmmmmppmmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmmStage0Facts4
theorem bittt_node_rmpppmmmmppmmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts4 bittt_node_rmpppmmmmppmmmStage0SignData5 = some bittt_node_rmpppmmmmppmmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts0 bittt_node_rmpppmmmmppmmmStage0.signs = some bittt_node_rmpppmmmmppmmmStage0Facts5 := by
  let chunks := bittt_node_rmpppmmmmppmmmStage0SignData1 ++ (bittt_node_rmpppmmmmppmmmStage0SignData2 ++ (bittt_node_rmpppmmmmppmmmStage0SignData3 ++ (bittt_node_rmpppmmmmppmmmStage0SignData4 ++ (bittt_node_rmpppmmmmppmmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmppmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts0 steps = some bittt_node_rmpppmmmmppmmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmppmmmStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmppmmmStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmppmmmStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmppmmmStage0Signs4_checked (bittt_node_rmpppmmmmppmmmStage0Signs5_checked)))))

theorem bittt_node_rmpppmmmmppmmmStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmppmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmppmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmppmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmppmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmppmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmppmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmppmmmStage0.area.seeds (48,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Seeds_checked : bittt_node_rmpppmmmmppmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppmmmStage0Seeds0_checked, bittt_node_rmpppmmmmppmmmStage0Seeds1_checked, bittt_node_rmpppmmmmppmmmStage0Seeds2_checked, bittt_node_rmpppmmmmppmmmStage0Seeds3_checked, bittt_node_rmpppmmmmppmmmStage0Seeds4_checked, bittt_node_rmpppmmmmppmmmStage0Seeds5_checked, bittt_node_rmpppmmmmppmmmStage0Seeds6_checked]

def bittt_node_rmpppmmmmppmmmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (8338063) 25000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (167141) 500000))⟩,
    ⟨25, true, ((mkRat (53965316093) 500000000000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (27478548013) 31250000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (53668879539) 500000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (430417481417) 500000000000))⟩,
    ⟨13, false, ((mkRat (478541) 500000))⟩,
    ⟨18, false, ((mkRat (210666668807) 250000000000))⟩,
    ⟨24, false, ((mkRat (899437) 1000000))⟩,
    ⟨34, false, ((mkRat (49497774791) 50000000000))⟩,
    ⟨35, false, ((mkRat (3542488147) 5000000000))⟩,
    ⟨37, false, ((mkRat (255569841) 312500000))⟩,
    ⟨38, false, ((mkRat (2375794099) 2500000000))⟩,
    ⟨48, false, ((mkRat (80102585411) 100000000000))⟩,
    ⟨234, false, ((mkRat (369037262333) 500000000000))⟩,
    ⟨235, false, ((mkRat (272136407521) 500000000000))⟩,
    ⟨135, true, ((mkRat (105117) 1000000))⟩,
    ⟨134, true, ((mkRat (13423) 125000))⟩,
    ⟨345, true, ((mkRat (127879) 1000000))⟩,
    ⟨139, true, ((mkRat (4773) 50000))⟩,
    ⟨346, true, ((mkRat (132207) 1000000))⟩,
    ⟨379, true, ((mkRat (95219) 1000000))⟩,
    ⟨134, true, ((mkRat (134481) 1000000))⟩,
    ⟨245, true, ((mkRat (12577) 100000))⟩,
    ⟨135, true, ((mkRat (29723) 200000))⟩,
    ⟨189, true, ((mkRat (20457) 200000))⟩,
    ⟨56, true, ((mkRat (93123) 1000000))⟩,
    ⟨245, true, ((mkRat (127719) 1000000))⟩,
    ⟨458, true, ((mkRat (97543) 1000000))⟩,
    ⟨489, true, ((mkRat (95937) 1000000))⟩,
    ⟨456, true, ((mkRat (26891) 250000))⟩,
    ⟨35, true, ((mkRat (279123) 1000000))⟩,
    ⟨39, false, ((mkRat (125921) 200000))⟩,
    ⟨46, true, ((mkRat (293687) 1000000))⟩,
    ⟨48, true, ((mkRat (283543) 1000000))⟩,
    ⟨138, true, ((mkRat (58149) 200000))⟩,
    ⟨234, true, ((mkRat (318207) 1000000))⟩,
    ⟨348, true, ((mkRat (281937) 1000000))⟩,
    ⟨345, true, ((mkRat (234797) 1000000))⟩,
    ⟨456, true, ((mkRat (114681) 1000000))⟩,
    ⟨458, true, ((mkRat (70473) 500000))⟩,
    ⟨35, false, ((mkRat (662159) 1000000))⟩,
    ⟨136, true, ((mkRat (14793) 125000))⟩,
    ⟨346, true, ((mkRat (39119) 250000))⟩,
    ⟨189, true, ((mkRat (14349) 100000))⟩,
    ⟨489, true, ((mkRat (13667) 100000))⟩,
    ⟨67, true, ((mkRat (116249) 1000000))⟩,
    ⟨146, true, ((mkRat (102537) 1000000))⟩,
    ⟨27, true, ((mkRat (302249) 1000000))⟩,
    ⟨48, true, ((mkRat (163473) 500000))⟩,
    ⟨123, true, ((mkRat (38043) 125000))⟩,
    ⟨234, true, ((mkRat (85619) 250000))⟩,
    ⟨348, true, ((mkRat (32267) 100000))⟩,
    ⟨139, true, ((mkRat (103097) 1000000))⟩,
    ⟨134, true, ((mkRat (139551) 1000000))⟩,
    ⟨135, true, ((mkRat (30247) 200000))⟩,
    ⟨56, true, ((mkRat (11673) 125000))⟩,
    ⟨245, true, ((mkRat (12829) 100000))⟩,
    ⟨35, true, ((mkRat (34923) 125000))⟩,
    ⟨46, true, ((mkRat (60213) 200000))⟩,
    ⟨138, true, ((mkRat (339587) 1000000))⟩,
    ⟨345, true, ((mkRat (241393) 1000000))⟩,
    ⟨456, true, ((mkRat (116673) 1000000))⟩,
    ⟨458, true, ((mkRat (38071) 250000))⟩,
    ⟨35, false, ((mkRat (655563) 1000000))⟩,
    ⟨136, true, ((mkRat (119907) 1000000))⟩,
    ⟨346, true, ((mkRat (79493) 500000))⟩,
    ⟨189, true, ((mkRat (37261) 250000))⟩,
    ⟨489, true, ((mkRat (29271) 200000))⟩,
    ⟨156, true, ((mkRat (100337) 1000000))⟩,
    ⟨146, true, ((mkRat (25851) 250000))⟩,
    ⟨16, false, ((mkRat (29767) 40000))⟩,
    ⟨48, true, ((mkRat (84571) 250000))⟩,
    ⟨123, true, ((mkRat (305907) 1000000))⟩,
    ⟨348, true, ((mkRat (66471) 200000))⟩,
    ⟨139, true, ((mkRat (52263) 500000))⟩,
    ⟨134, true, ((mkRat (35169) 250000))⟩,
    ⟨135, true, ((mkRat (151397) 1000000))⟩,
    ⟨158, true, ((mkRat (74077) 500000))⟩,
    ⟨56, true, ((mkRat (93489) 1000000))⟩,
    ⟨245, true, ((mkRat (128417) 1000000))⟩,
    ⟨18, true, ((mkRat (167077) 500000))⟩,
    ⟨35, true, ((mkRat (279489) 1000000))⟩,
    ⟨46, true, ((mkRat (151581) 500000))⟩,
    ⟨138, true, ((mkRat (34657) 100000))⟩,
    ⟨456, true, ((mkRat (117009) 1000000))⟩,
    ⟨458, true, ((mkRat (77529) 500000))⟩,
    ⟨345, true, ((mkRat (121277) 500000))⟩,
    ⟨35, false, ((mkRat (327201) 500000))⟩,
    ⟨136, true, ((mkRat (120143) 1000000))⟩,
    ⟨346, true, ((mkRat (159433) 1000000))⟩,
    ⟨189, true, ((mkRat (18739) 125000))⟩,
    ⟨489, true, ((mkRat (18597) 125000))⟩,
    ⟨156, true, ((mkRat (50179) 500000))⟩,
    ⟨146, true, ((mkRat (25899) 250000))⟩,
    ⟨16, false, ((mkRat (743939) 1000000))⟩,
    ⟨48, true, ((mkRat (170529) 500000))⟩,
    ⟨123, true, ((mkRat (306143) 1000000))⟩,
    ⟨348, true, ((mkRat (41847) 125000))⟩,
    ⟨139, true, ((mkRat (104843) 1000000))⟩,
    ⟨134, true, ((mkRat (140957) 1000000))⟩,
    ⟨135, true, ((mkRat (151421) 1000000))⟩,
    ⟨158, true, ((mkRat (74407) 500000))⟩,
    ⟨56, true, ((mkRat (46759) 500000))⟩,
    ⟨245, true, ((mkRat (128449) 1000000))⟩,
    ⟨18, true, ((mkRat (167407) 500000))⟩,
    ⟨35, true, ((mkRat (139759) 500000))⟩,
    ⟨46, true, ((mkRat (303527) 1000000))⟩,
    ⟨138, true, ((mkRat (69551) 200000))⟩,
    ⟨456, true, ((mkRat (7317) 62500))⟩,
    ⟨458, true, ((mkRat (77869) 500000))⟩,
    ⟨345, true, ((mkRat (242871) 1000000))⟩,
    ⟨35, false, ((mkRat (130817) 200000))⟩,
    ⟨136, true, ((mkRat (30051) 250000))⟩,
    ⟨346, true, ((mkRat (31911) 200000))⟩,
    ⟨189, true, ((mkRat (37531) 250000))⟩,
    ⟨489, true, ((mkRat (239) 1600))⟩,
    ⟨156, true, ((mkRat (100361) 1000000))⟩,
    ⟨146, true, ((mkRat (25911) 250000))⟩,
    ⟨16, false, ((mkRat (371939) 500000))⟩,
    ⟨48, true, ((mkRat (170869) 500000))⟩,
    ⟨123, true, ((mkRat (76551) 250000))⟩,
    ⟨348, true, ((mkRat (2683) 8000))⟩,
    ⟨139, true, ((mkRat (52461) 500000))⟩,
    ⟨134, true, ((mkRat (70513) 500000))⟩,
    ⟨135, true, ((mkRat (37857) 250000))⟩,
    ⟨158, true, ((mkRat (9311) 62500))⟩,
    ⟨56, true, ((mkRat (3741) 40000))⟩,
    ⟨245, true, ((mkRat (128457) 1000000))⟩,
    ⟨18, true, ((mkRat (5234) 15625))⟩,
    ⟨35, true, ((mkRat (11181) 40000))⟩,
    ⟨46, true, ((mkRat (303597) 1000000))⟩,
    ⟨138, true, ((mkRat (174023) 500000))⟩,
    ⟨456, true, ((mkRat (58543) 500000))⟩,
    ⟨458, true, ((mkRat (77953) 500000))⟩,
    ⟨345, true, ((mkRat (242949) 1000000))⟩,
    ⟨35, false, ((mkRat (654007) 1000000))⟩,
    ⟨136, true, ((mkRat (6011) 50000))⟩,
    ⟨346, true, ((mkRat (79793) 500000))⟩,
    ⟨189, true, ((mkRat (4693) 31250))⟩,
    ⟨489, true, ((mkRat (74761) 500000))⟩,
    ⟨156, true, ((mkRat (50181) 500000))⟩,
    ⟨146, true, ((mkRat (12957) 125000))⟩,
    ⟨16, false, ((mkRat (371931) 500000))⟩,
    ⟨48, true, ((mkRat (170953) 500000))⟩,
    ⟨123, true, ((mkRat (15311) 50000))⟩,
    ⟨348, true, ((mkRat (167761) 500000))⟩,
    ⟨139, true, ((mkRat (52471) 500000))⟩,
    ⟨134, true, ((mkRat (141043) 1000000))⟩,
    ⟨135, true, ((mkRat (151429) 1000000))⟩,
    ⟨158, true, ((mkRat (18627) 125000))⟩,
    ⟨56, true, ((mkRat (93527) 1000000))⟩,
    ⟨245, true, ((mkRat (128459) 1000000))⟩,
    ⟨18, true, ((mkRat (41877) 125000))⟩,
    ⟨35, true, ((mkRat (279527) 1000000))⟩,
    ⟨46, true, ((mkRat (303613) 1000000))⟩,
    ⟨138, true, ((mkRat (174059) 500000))⟩,
    ⟨456, true, ((mkRat (117089) 1000000))⟩,
    ⟨458, true, ((mkRat (155947) 1000000))⟩,
    ⟨345, true, ((mkRat (30371) 125000))⟩,
    ⟨35, false, ((mkRat (163497) 250000))⟩,
    ⟨136, true, ((mkRat (120223) 1000000))⟩,
    ⟨346, true, ((mkRat (159593) 1000000))⟩,
    ⟨189, true, ((mkRat (37547) 250000))⟩,
    ⟨489, true, ((mkRat (74779) 500000))⟩,
    ⟨146, true, ((mkRat (103659) 1000000))⟩,
    ⟨16, false, ((mkRat (743859) 1000000))⟩,
    ⟨48, true, ((mkRat (341947) 1000000))⟩,
    ⟨123, true, ((mkRat (306223) 1000000))⟩,
    ⟨348, true, ((mkRat (167779) 500000))⟩,
    ⟨139, true, ((mkRat (104947) 1000000))⟩,
    ⟨134, true, ((mkRat (141047) 1000000))⟩,
    ⟨135, true, ((mkRat (15143) 100000))⟩,
    ⟨158, true, ((mkRat (74513) 500000))⟩,
    ⟨56, true, ((mkRat (11691) 125000))⟩,
    ⟨16, true, ((mkRat (28689) 100000))⟩,
    ⟨18, true, ((mkRat (167513) 500000))⟩,
    ⟨35, true, ((mkRat (34941) 125000))⟩,
    ⟨46, true, ((mkRat (303617) 1000000))⟩,
    ⟨138, true, ((mkRat (69627) 200000))⟩,
    ⟨456, true, ((mkRat (11709) 100000))⟩,
    ⟨458, true, ((mkRat (155957) 1000000))⟩,
    ⟨345, true, ((mkRat (242973) 1000000))⟩,
    ⟨35, false, ((mkRat (653983) 1000000))⟩,
    ⟨136, true, ((mkRat (3757) 31250))⟩,
    ⟨346, true, ((mkRat (31919) 200000))⟩,
    ⟨189, true, ((mkRat (9387) 62500))⟩,
    ⟨489, true, ((mkRat (149567) 1000000))⟩,
    ⟨16, false, ((mkRat (371929) 500000))⟩,
    ⟨46, true, ((mkRat (151809) 500000))⟩,
    ⟨48, true, ((mkRat (341957) 1000000))⟩,
    ⟨138, true, ((mkRat (348139) 1000000))⟩,
    ⟨348, true, ((mkRat (335567) 1000000))⟩,
    ⟨134, true, ((mkRat (17631) 125000))⟩,
    ⟨179, true, ((mkRat (67777) 500000))⟩,
    ⟨458, true, ((mkRat (3899) 25000))⟩,
    ⟨345, true, ((mkRat (121487) 500000))⟩,
    ⟨35, false, ((mkRat (326991) 500000))⟩,
    ⟨136, true, ((mkRat (4809) 40000))⟩,
    ⟨489, true, ((mkRat (149569) 1000000))⟩,
    ⟨16, false, ((mkRat (743857) 1000000))⟩,
    ⟨48, true, ((mkRat (8549) 25000))⟩,
    ⟨348, true, ((mkRat (335569) 1000000))⟩,
    ⟨134, true, ((mkRat (141049) 1000000))⟩,
    ⟨479, true, ((mkRat (76577) 500000))⟩,
    ⟨347, true, ((mkRat (341373) 1000000))⟩,
    ⟨345, true, ((mkRat (9719) 40000))⟩,
    ⟨35, false, ((mkRat (653981) 1000000))⟩,
    ⟨346, true, ((mkRat (39899) 250000))⟩,
    ⟨234, true, ((mkRat (86399) 250000))⟩,
    ⟨367, true, ((mkRat (143953) 1000000))⟩]
theorem bittt_node_rmpppmmmmppmmmStage0Records_eq : bittt_node_rmpppmmmmppmmmStage0Records = bittt_node_rmpppmmmmppmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmppmmmStage0Area0_checked :
    bittt_node_rmpppmmmmppmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 bittt_node_rmpppmmmmppmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Area1_checked :
    bittt_node_rmpppmmmmppmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 bittt_node_rmpppmmmmppmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Area2_checked :
    bittt_node_rmpppmmmmppmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 bittt_node_rmpppmmmmppmmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Area3_checked :
    bittt_node_rmpppmmmmppmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 bittt_node_rmpppmmmmppmmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Area4_checked :
    bittt_node_rmpppmmmmppmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 bittt_node_rmpppmmmmppmmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Area5_checked :
    bittt_node_rmpppmmmmppmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 bittt_node_rmpppmmmmppmmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Area6_checked :
    bittt_node_rmpppmmmmppmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 bittt_node_rmpppmmmmppmmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Area7_checked :
    bittt_node_rmpppmmmmppmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 bittt_node_rmpppmmmmppmmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Area8_checked :
    bittt_node_rmpppmmmmppmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 bittt_node_rmpppmmmmppmmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Area9_checked :
    bittt_node_rmpppmmmmppmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 bittt_node_rmpppmmmmppmmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Area10_checked :
    bittt_node_rmpppmmmmppmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 bittt_node_rmpppmmmmppmmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Area11_checked :
    bittt_node_rmpppmmmmppmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 bittt_node_rmpppmmmmppmmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Area12_checked :
    bittt_node_rmpppmmmmppmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 bittt_node_rmpppmmmmppmmmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Area13_checked :
    bittt_node_rmpppmmmmppmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 bittt_node_rmpppmmmmppmmmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Area14_checked :
    bittt_node_rmpppmmmmppmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 bittt_node_rmpppmmmmppmmmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Area15_checked :
    bittt_node_rmpppmmmmppmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 bittt_node_rmpppmmmmppmmmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Area16_checked :
    bittt_node_rmpppmmmmppmmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 bittt_node_rmpppmmmmppmmmStage0Records (192,3) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Area_checked :
    bittt_node_rmpppmmmmppmmmStage0.area.check .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmppmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 3)] bittt_node_rmpppmmmmppmmmStage0Records_eq (by decide +kernel) bittt_node_rmpppmmmmppmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppmmmStage0Area0_checked, bittt_node_rmpppmmmmppmmmStage0Area1_checked, bittt_node_rmpppmmmmppmmmStage0Area2_checked, bittt_node_rmpppmmmmppmmmStage0Area3_checked, bittt_node_rmpppmmmmppmmmStage0Area4_checked, bittt_node_rmpppmmmmppmmmStage0Area5_checked, bittt_node_rmpppmmmmppmmmStage0Area6_checked, bittt_node_rmpppmmmmppmmmStage0Area7_checked, bittt_node_rmpppmmmmppmmmStage0Area8_checked, bittt_node_rmpppmmmmppmmmStage0Area9_checked, bittt_node_rmpppmmmmppmmmStage0Area10_checked, bittt_node_rmpppmmmmppmmmStage0Area11_checked, bittt_node_rmpppmmmmppmmmStage0Area12_checked, bittt_node_rmpppmmmmppmmmStage0Area13_checked, bittt_node_rmpppmmmmppmmmStage0Area14_checked, bittt_node_rmpppmmmmppmmmStage0Area15_checked, bittt_node_rmpppmmmmppmmmStage0Area16_checked]

theorem bittt_node_rmpppmmmmppmmmStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmmmppmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 bittt_node_rmpppmmmmppmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Factors1_checked :
    (listSlice bittt_node_rmpppmmmmppmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 bittt_node_rmpppmmmmppmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Factors2_checked :
    (listSlice bittt_node_rmpppmmmmppmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 bittt_node_rmpppmmmmppmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Factors3_checked :
    (listSlice bittt_node_rmpppmmmmppmmmStage0.coordinate.factors (24,3)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 bittt_node_rmpppmmmmppmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Factors_checked : bittt_node_rmpppmmmmppmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 bittt_node_rmpppmmmmppmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppmmmStage0Factors0_checked, bittt_node_rmpppmmmmppmmmStage0Factors1_checked, bittt_node_rmpppmmmmppmmmStage0Factors2_checked, bittt_node_rmpppmmmmppmmmStage0Factors3_checked]

def bittt_node_rmpppmmmmppmmmStage0CutData1 : List Cut := (bittt_node_rmpppmmmmppmmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmppmmmStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (478541) 500000)), ((mkRat (42871) 125000), (mkRat (179819) 200000)), ((mkRat (51699) 500000), (mkRat (152563) 500000)), ((mkRat (97161) 1000000), (mkRat (24719) 62500)), ((mkRat (12437) 100000), (mkRat (62361) 125000)), ((mkRat (322873) 1000000), (mkRat (144271) 200000)), ((mkRat (78819) 250000), (mkRat (43543) 50000)), ((mkRat (125593) 1000000), (mkRat (631489) 1000000)), ((mkRat (1918) 3125), 1), ((mkRat (757461) 1000000), (mkRat (440637) 500000)), ((mkRat (24029) 50000), (mkRat (440227) 500000)), ((mkRat (81749) 100000), 1), ((mkRat (82669) 200000), (mkRat (43231) 50000)), ((mkRat (340821) 1000000), (mkRat (788967) 1000000))]
theorem bittt_node_rmpppmmmmppmmmStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0CutData1 = some bittt_node_rmpppmmmmppmmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage0CutData2 : List Cut := (bittt_node_rmpppmmmmppmmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmppmmmStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (478541) 500000)), ((mkRat (42871) 125000), (mkRat (179819) 200000)), ((mkRat (51699) 500000), (mkRat (152563) 500000)), ((mkRat (97161) 1000000), (mkRat (24719) 62500)), ((mkRat (12437) 100000), (mkRat (249307) 500000)), ((mkRat (323119) 1000000), (mkRat (360627) 500000)), ((mkRat (78819) 250000), (mkRat (43543) 50000)), ((mkRat (125593) 1000000), (mkRat (631489) 1000000)), ((mkRat (1918) 3125), 1), ((mkRat (757461) 1000000), (mkRat (440637) 500000)), ((mkRat (120151) 250000), (mkRat (220111) 250000)), ((mkRat (81749) 100000), 1), ((mkRat (82669) 200000), (mkRat (43231) 50000)), ((mkRat (340821) 1000000), (mkRat (788967) 1000000))]
theorem bittt_node_rmpppmmmmppmmmStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage0CutBox1 bittt_node_rmpppmmmmppmmmStage0CutData2 = some bittt_node_rmpppmmmmppmmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage0CutData3 : List Cut := (bittt_node_rmpppmmmmppmmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmppmmmStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (478541) 500000)), ((mkRat (42871) 125000), (mkRat (179819) 200000)), ((mkRat (51699) 500000), (mkRat (152563) 500000)), ((mkRat (97161) 1000000), (mkRat (24719) 62500)), ((mkRat (62197) 500000), (mkRat (249307) 500000)), ((mkRat (323119) 1000000), (mkRat (360627) 500000)), ((mkRat (78819) 250000), (mkRat (435251) 500000)), ((mkRat (125593) 1000000), (mkRat (631489) 1000000)), ((mkRat (1918) 3125), 1), ((mkRat (757461) 1000000), (mkRat (440637) 500000)), ((mkRat (120151) 250000), (mkRat (220111) 250000)), ((mkRat (81749) 100000), 1), ((mkRat (206693) 500000), (mkRat (43231) 50000)), ((mkRat (340851) 1000000), (mkRat (39439) 50000))]
theorem bittt_node_rmpppmmmmppmmmStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage0CutBox2 bittt_node_rmpppmmmmppmmmStage0CutData3 = some bittt_node_rmpppmmmmppmmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage0CutData4 : List Cut := (bittt_node_rmpppmmmmppmmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmppmmmStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (478541) 500000)), ((mkRat (42871) 125000), (mkRat (179819) 200000)), ((mkRat (51699) 500000), (mkRat (152563) 500000)), ((mkRat (97161) 1000000), (mkRat (395491) 1000000)), ((mkRat (62197) 500000), (mkRat (249307) 500000)), ((mkRat (323119) 1000000), (mkRat (360627) 500000)), ((mkRat (15791) 50000), (mkRat (865871) 1000000)), ((mkRat (125593) 1000000), (mkRat (630957) 1000000)), ((mkRat (613771) 1000000), 1), ((mkRat (757461) 1000000), (mkRat (440637) 500000)), ((mkRat (120151) 250000), (mkRat (220111) 250000)), ((mkRat (81749) 100000), 1), ((mkRat (206693) 500000), (mkRat (43231) 50000)), ((mkRat (340851) 1000000), (mkRat (39439) 50000))]
theorem bittt_node_rmpppmmmmppmmmStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage0CutBox3 bittt_node_rmpppmmmmppmmmStage0CutData4 = some bittt_node_rmpppmmmmppmmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage0CutData5 : List Cut := (bittt_node_rmpppmmmmppmmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmppmmmStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (478541) 500000)), ((mkRat (42871) 125000), (mkRat (179819) 200000)), ((mkRat (103437) 1000000), (mkRat (132399) 500000)), ((mkRat (97161) 1000000), (mkRat (395491) 1000000)), ((mkRat (62197) 500000), (mkRat (249307) 500000)), ((mkRat (323119) 1000000), (mkRat (360627) 500000)), ((mkRat (15791) 50000), (mkRat (865871) 1000000)), ((mkRat (125593) 1000000), (mkRat (630957) 1000000)), ((mkRat (176809) 250000), 1), ((mkRat (757461) 1000000), (mkRat (440637) 500000)), ((mkRat (120151) 250000), (mkRat (220111) 250000)), ((mkRat (27381) 31250), 1), ((mkRat (206693) 500000), (mkRat (43231) 50000)), ((mkRat (340851) 1000000), (mkRat (39439) 50000))]
theorem bittt_node_rmpppmmmmppmmmStage0Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage0CutBox4 bittt_node_rmpppmmmmppmmmStage0CutData5 = some bittt_node_rmpppmmmmppmmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage0CutData6 : List Cut := (bittt_node_rmpppmmmmppmmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmppmmmStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (454599) 500000)), ((mkRat (43957) 125000), (mkRat (855107) 1000000)), ((mkRat (103437) 1000000), (mkRat (132399) 500000)), ((mkRat (97161) 1000000), (mkRat (395491) 1000000)), ((mkRat (62197) 500000), (mkRat (249307) 500000)), ((mkRat (323119) 1000000), (mkRat (360627) 500000)), ((mkRat (15791) 50000), (mkRat (865871) 1000000)), ((mkRat (125593) 1000000), (mkRat (630957) 1000000)), ((mkRat (176809) 250000), 1), ((mkRat (383577) 500000), (mkRat (440637) 500000)), ((mkRat (248283) 500000), (mkRat (220111) 250000)), ((mkRat (27381) 31250), 1), ((mkRat (206693) 500000), (mkRat (43231) 50000)), ((mkRat (340851) 1000000), (mkRat (39439) 50000))]
theorem bittt_node_rmpppmmmmppmmmStage0Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage0CutBox5 bittt_node_rmpppmmmmppmmmStage0CutData6 = some bittt_node_rmpppmmmmppmmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage0CutData7 : List Cut := (bittt_node_rmpppmmmmppmmmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmppmmmStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (454599) 500000)), ((mkRat (43957) 125000), (mkRat (855107) 1000000)), ((mkRat (103437) 1000000), (mkRat (132399) 500000)), ((mkRat (97161) 1000000), (mkRat (395491) 1000000)), ((mkRat (62197) 500000), (mkRat (112231) 250000)), ((mkRat (84377) 250000), (mkRat (668177) 1000000)), ((mkRat (15791) 50000), (mkRat (832599) 1000000)), ((mkRat (125593) 1000000), (mkRat (630957) 1000000)), ((mkRat (176809) 250000), 1), ((mkRat (383577) 500000), (mkRat (440637) 500000)), ((mkRat (248283) 500000), (mkRat (220111) 250000)), ((mkRat (27381) 31250), 1), ((mkRat (413589) 1000000), (mkRat (43231) 50000)), ((mkRat (340851) 1000000), (mkRat (39439) 50000))]
theorem bittt_node_rmpppmmmmppmmmStage0Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage0CutBox6 bittt_node_rmpppmmmmppmmmStage0CutData7 = some bittt_node_rmpppmmmmppmmmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage0CutData8 : List Cut := (bittt_node_rmpppmmmmppmmmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmppmmmStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (454599) 500000)), ((mkRat (43957) 125000), (mkRat (855107) 1000000)), ((mkRat (103437) 1000000), (mkRat (132399) 500000)), ((mkRat (97161) 1000000), (mkRat (395491) 1000000)), ((mkRat (3931) 31250), (mkRat (112231) 250000)), ((mkRat (84377) 250000), (mkRat (668177) 1000000)), ((mkRat (15791) 50000), (mkRat (832599) 1000000)), ((mkRat (125667) 1000000), (mkRat (630957) 1000000)), ((mkRat (176809) 250000), 1), ((mkRat (383577) 500000), (mkRat (440637) 500000)), ((mkRat (248283) 500000), (mkRat (220111) 250000)), ((mkRat (27381) 31250), 1), ((mkRat (413589) 1000000), (mkRat (27019) 31250)), ((mkRat (85221) 250000), (mkRat (788753) 1000000))]
theorem bittt_node_rmpppmmmmppmmmStage0Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage0CutBox7 bittt_node_rmpppmmmmppmmmStage0CutData8 = some bittt_node_rmpppmmmmppmmmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage0CutData9 : List Cut := (bittt_node_rmpppmmmmppmmmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmmppmmmStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (454599) 500000)), ((mkRat (43957) 125000), (mkRat (855107) 1000000)), ((mkRat (103437) 1000000), (mkRat (132399) 500000)), ((mkRat (97161) 1000000), (mkRat (79093) 200000)), ((mkRat (3931) 31250), (mkRat (112231) 250000)), ((mkRat (84377) 250000), (mkRat (668177) 1000000)), ((mkRat (15791) 50000), (mkRat (832599) 1000000)), ((mkRat (125667) 1000000), (mkRat (585459) 1000000)), ((mkRat (707247) 1000000), 1), ((mkRat (383577) 500000), (mkRat (440637) 500000)), ((mkRat (248283) 500000), (mkRat (220111) 250000)), ((mkRat (177177) 200000), 1), ((mkRat (413589) 1000000), (mkRat (27019) 31250)), ((mkRat (85221) 250000), (mkRat (152419) 200000))]
theorem bittt_node_rmpppmmmmppmmmStage0Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage0CutBox8 bittt_node_rmpppmmmmppmmmStage0CutData9 = some bittt_node_rmpppmmmmppmmmStage0CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage0CutData10 : List Cut := (bittt_node_rmpppmmmmppmmmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmmmppmmmStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (454599) 500000)), ((mkRat (43957) 125000), (mkRat (853261) 1000000)), ((mkRat (54379) 500000), (mkRat (132399) 500000)), ((mkRat (102287) 1000000), (mkRat (79093) 200000)), ((mkRat (3931) 31250), (mkRat (112231) 250000)), ((mkRat (84377) 250000), (mkRat (668177) 1000000)), ((mkRat (15791) 50000), (mkRat (832599) 1000000)), ((mkRat (125667) 1000000), (mkRat (585459) 1000000)), ((mkRat (707247) 1000000), 1), ((mkRat (385459) 500000), (mkRat (440637) 500000)), ((mkRat (248283) 500000), (mkRat (175923) 200000)), ((mkRat (177177) 200000), 1), ((mkRat (413589) 1000000), (mkRat (27019) 31250)), ((mkRat (85221) 250000), (mkRat (152419) 200000))]
theorem bittt_node_rmpppmmmmppmmmStage0Cut10_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage0CutBox9 bittt_node_rmpppmmmmppmmmStage0CutData10 = some bittt_node_rmpppmmmmppmmmStage0CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage0CutData11 : List Cut := (bittt_node_rmpppmmmmppmmmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmmmppmmmStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (901123) 1000000)), ((mkRat (2929) 8000), (mkRat (853261) 1000000)), ((mkRat (54379) 500000), (mkRat (132399) 500000)), ((mkRat (102287) 1000000), (mkRat (79093) 200000)), ((mkRat (3931) 31250), (mkRat (17219) 40000)), ((mkRat (84377) 250000), (mkRat (668177) 1000000)), ((mkRat (15791) 50000), (mkRat (832599) 1000000)), ((mkRat (125667) 1000000), (mkRat (585459) 1000000)), ((mkRat (707247) 1000000), 1), ((mkRat (385459) 500000), (mkRat (22009) 25000)), ((mkRat (101651) 200000), (mkRat (175923) 200000)), ((mkRat (177177) 200000), 1), ((mkRat (413589) 1000000), (mkRat (27019) 31250)), ((mkRat (85221) 250000), (mkRat (152419) 200000))]
theorem bittt_node_rmpppmmmmppmmmStage0Cut11_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage0CutBox10 bittt_node_rmpppmmmmppmmmStage0CutData11 = some bittt_node_rmpppmmmmppmmmStage0CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage0CutData12 : List Cut := (bittt_node_rmpppmmmmppmmmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmmmppmmmStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (901123) 1000000)), ((mkRat (2929) 8000), (mkRat (853261) 1000000)), ((mkRat (54379) 500000), (mkRat (132399) 500000)), ((mkRat (102287) 1000000), (mkRat (79093) 200000)), ((mkRat (3931) 31250), (mkRat (17219) 40000)), ((mkRat (42469) 125000), (mkRat (329641) 500000)), ((mkRat (318369) 1000000), (mkRat (832313) 1000000)), ((mkRat (125667) 1000000), (mkRat (585459) 1000000)), ((mkRat (707247) 1000000), 1), ((mkRat (385459) 500000), (mkRat (22009) 25000)), ((mkRat (101651) 200000), (mkRat (175923) 200000)), ((mkRat (177177) 200000), 1), ((mkRat (111567) 250000), (mkRat (27019) 31250)), ((mkRat (85221) 250000), (mkRat (152419) 200000))]
theorem bittt_node_rmpppmmmmppmmmStage0Cut12_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage0CutBox11 bittt_node_rmpppmmmmppmmmStage0CutData12 = some bittt_node_rmpppmmmmppmmmStage0CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage0CutData13 : List Cut := (bittt_node_rmpppmmmmppmmmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmpppmmmmppmmmStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (901123) 1000000)), ((mkRat (2929) 8000), (mkRat (853261) 1000000)), ((mkRat (54379) 500000), (mkRat (132399) 500000)), ((mkRat (102287) 1000000), (mkRat (79093) 200000)), ((mkRat (15969) 125000), (mkRat (17219) 40000)), ((mkRat (42469) 125000), (mkRat (329641) 500000)), ((mkRat (318369) 1000000), (mkRat (832313) 1000000)), ((mkRat (1021) 8000), (mkRat (585459) 1000000)), ((mkRat (707247) 1000000), 1), ((mkRat (385459) 500000), (mkRat (22009) 25000)), ((mkRat (101651) 200000), (mkRat (175923) 200000)), ((mkRat (177177) 200000), 1), ((mkRat (111567) 250000), (mkRat (431751) 500000)), ((mkRat (34677) 100000), (mkRat (47269) 62500))]
theorem bittt_node_rmpppmmmmppmmmStage0Cut13_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage0CutBox12 bittt_node_rmpppmmmmppmmmStage0CutData13 = some bittt_node_rmpppmmmmppmmmStage0CutBox13 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage0CutData14 : List Cut := (bittt_node_rmpppmmmmppmmmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmpppmmmmppmmmStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (901123) 1000000)), ((mkRat (2929) 8000), (mkRat (853261) 1000000)), ((mkRat (54379) 500000), (mkRat (132399) 500000)), ((mkRat (102287) 1000000), (mkRat (24491) 62500)), ((mkRat (15969) 125000), (mkRat (17219) 40000)), ((mkRat (42469) 125000), (mkRat (329641) 500000)), ((mkRat (318369) 1000000), (mkRat (832313) 1000000)), ((mkRat (1021) 8000), (mkRat (72289) 125000)), ((mkRat (707247) 1000000), 1), ((mkRat (385459) 500000), (mkRat (440169) 500000)), ((mkRat (101651) 200000), (mkRat (54967) 62500)), ((mkRat (44529) 50000), 1), ((mkRat (111567) 250000), (mkRat (431751) 500000)), ((mkRat (34677) 100000), (mkRat (47269) 62500))]
theorem bittt_node_rmpppmmmmppmmmStage0Cut14_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage0CutBox13 bittt_node_rmpppmmmmppmmmStage0CutData14 = some bittt_node_rmpppmmmmppmmmStage0CutBox14 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage0CutData15 : List Cut := (bittt_node_rmpppmmmmppmmmStage0.coordinate.updates.drop 70).take 1
def bittt_node_rmpppmmmmppmmmStage0CutBox15 : Box := [((mkRat (347) 500), (mkRat (901123) 1000000)), ((mkRat (2929) 8000), (mkRat (853261) 1000000)), ((mkRat (54379) 500000), (mkRat (132399) 500000)), ((mkRat (102287) 1000000), (mkRat (24491) 62500)), ((mkRat (15969) 125000), (mkRat (17219) 40000)), ((mkRat (42469) 125000), (mkRat (329641) 500000)), ((mkRat (318369) 1000000), (mkRat (832313) 1000000)), ((mkRat (1021) 8000), (mkRat (72289) 125000)), ((mkRat (711809) 1000000), 1), ((mkRat (385459) 500000), (mkRat (440169) 500000)), ((mkRat (101651) 200000), (mkRat (54967) 62500)), ((mkRat (44529) 50000), 1), ((mkRat (111567) 250000), (mkRat (431751) 500000)), ((mkRat (34677) 100000), (mkRat (47269) 62500))]
theorem bittt_node_rmpppmmmmppmmmStage0Cut15_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage0CutBox14 bittt_node_rmpppmmmmppmmmStage0CutData15 = some bittt_node_rmpppmmmmppmmmStage0CutBox15 := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0.coordinate.updates = some bittt_node_rmpppmmmmppmmmStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmppmmmStage0CutData1 ++ (bittt_node_rmpppmmmmppmmmStage0CutData2 ++ (bittt_node_rmpppmmmmppmmmStage0CutData3 ++ (bittt_node_rmpppmmmmppmmmStage0CutData4 ++ (bittt_node_rmpppmmmmppmmmStage0CutData5 ++ (bittt_node_rmpppmmmmppmmmStage0CutData6 ++ (bittt_node_rmpppmmmmppmmmStage0CutData7 ++ (bittt_node_rmpppmmmmppmmmStage0CutData8 ++ (bittt_node_rmpppmmmmppmmmStage0CutData9 ++ (bittt_node_rmpppmmmmppmmmStage0CutData10 ++ (bittt_node_rmpppmmmmppmmmStage0CutData11 ++ (bittt_node_rmpppmmmmppmmmStage0CutData12 ++ (bittt_node_rmpppmmmmppmmmStage0CutData13 ++ (bittt_node_rmpppmmmmppmmmStage0CutData14 ++ (bittt_node_rmpppmmmmppmmmStage0CutData15))))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmppmmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmppmmmStage0CutBox15 = bittt_node_rmpppmmmmppmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage0Input updates = some bittt_node_rmpppmmmmppmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage0Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage0Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage0Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage0Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage0Cut12_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage0Cut13_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage0Cut14_checked (bittt_node_rmpppmmmmppmmmStage0Cut15_checked))))))))))))))))

theorem bittt_node_rmpppmmmmppmmmStage0Coordinate_checked :
    bittt_node_rmpppmmmmppmmmStage0.coordinate.check .bittt bittt_node_rmpppmmmmppmmmStage0Input bittt_node_rmpppmmmmppmmmStage0Facts5 bittt_node_rmpppmmmmppmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmppmmmStage0Factors_checked bittt_node_rmpppmmmmppmmmStage0Cuts_checked

theorem bittt_node_rmpppmmmmppmmmStage0_checked : bittt_node_rmpppmmmmppmmmStage0.check .bittt bittt_node_rmpppmmmmppmmmStage0Input (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmppmmmStage0Signs_checked bittt_node_rmpppmmmmppmmmStage0Area_checked (bittt_node_rmpppmmmmppmmmStage0Records_eq ▸ bittt_node_rmpppmmmmppmmmStage0Coordinate_checked)

def bittt_node_rmpppmmmmppmmmStage1Input : Box := [((mkRat (347) 500), (mkRat (901123) 1000000)), ((mkRat (2929) 8000), (mkRat (853261) 1000000)), ((mkRat (54379) 500000), (mkRat (132399) 500000)), ((mkRat (102287) 1000000), (mkRat (24491) 62500)), ((mkRat (15969) 125000), (mkRat (17219) 40000)), ((mkRat (42469) 125000), (mkRat (329641) 500000)), ((mkRat (318369) 1000000), (mkRat (832313) 1000000)), ((mkRat (1021) 8000), (mkRat (72289) 125000)), ((mkRat (711809) 1000000), 1), ((mkRat (385459) 500000), (mkRat (440169) 500000)), ((mkRat (101651) 200000), (mkRat (54967) 62500)), ((mkRat (44529) 50000), 1), ((mkRat (111567) 250000), (mkRat (431751) 500000)), ((mkRat (34677) 100000), (mkRat (47269) 62500))]

def bittt_node_rmpppmmmmppmmmStage1Facts0 : List SFact := (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))

def bittt_node_rmpppmmmmppmmmStage1SignData1 : List SignStep := (bittt_node_rmpppmmmmppmmmStage1.signs.drop 0).take 8
def bittt_node_rmpppmmmmppmmmStage1Facts1 : List SFact := bittt_node_rmpppmmmmppmmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmmStage1Facts0
theorem bittt_node_rmpppmmmmppmmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts0 bittt_node_rmpppmmmmppmmmStage1SignData1 = some bittt_node_rmpppmmmmppmmmStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage1SignData2 : List SignStep := (bittt_node_rmpppmmmmppmmmStage1.signs.drop 8).take 8
def bittt_node_rmpppmmmmppmmmStage1Facts2 : List SFact := bittt_node_rmpppmmmmppmmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmmStage1Facts1
theorem bittt_node_rmpppmmmmppmmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts1 bittt_node_rmpppmmmmppmmmStage1SignData2 = some bittt_node_rmpppmmmmppmmmStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage1SignData3 : List SignStep := (bittt_node_rmpppmmmmppmmmStage1.signs.drop 16).take 8
def bittt_node_rmpppmmmmppmmmStage1Facts3 : List SFact := bittt_node_rmpppmmmmppmmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmmStage1Facts2
theorem bittt_node_rmpppmmmmppmmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts2 bittt_node_rmpppmmmmppmmmStage1SignData3 = some bittt_node_rmpppmmmmppmmmStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage1SignData4 : List SignStep := (bittt_node_rmpppmmmmppmmmStage1.signs.drop 24).take 8
def bittt_node_rmpppmmmmppmmmStage1Facts4 : List SFact := bittt_node_rmpppmmmmppmmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmmStage1Facts3
theorem bittt_node_rmpppmmmmppmmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts3 bittt_node_rmpppmmmmppmmmStage1SignData4 = some bittt_node_rmpppmmmmppmmmStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage1SignData5 : List SignStep := (bittt_node_rmpppmmmmppmmmStage1.signs.drop 32).take 7
def bittt_node_rmpppmmmmppmmmStage1Facts5 : List SFact := bittt_node_rmpppmmmmppmmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmmStage1Facts4
theorem bittt_node_rmpppmmmmppmmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts4 bittt_node_rmpppmmmmppmmmStage1SignData5 = some bittt_node_rmpppmmmmppmmmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts0 bittt_node_rmpppmmmmppmmmStage1.signs = some bittt_node_rmpppmmmmppmmmStage1Facts5 := by
  let chunks := bittt_node_rmpppmmmmppmmmStage1SignData1 ++ (bittt_node_rmpppmmmmppmmmStage1SignData2 ++ (bittt_node_rmpppmmmmppmmmStage1SignData3 ++ (bittt_node_rmpppmmmmppmmmStage1SignData4 ++ (bittt_node_rmpppmmmmppmmmStage1SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmppmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts0 steps = some bittt_node_rmpppmmmmppmmmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmppmmmStage1Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmppmmmStage1Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmppmmmStage1Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmppmmmStage1Signs4_checked (bittt_node_rmpppmmmmppmmmStage1Signs5_checked)))))

theorem bittt_node_rmpppmmmmppmmmStage1Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmppmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage1Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmppmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage1Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmppmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage1Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmppmmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage1Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmppmmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage1Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmppmmmStage1.area.seeds (40,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage1Seeds_checked : bittt_node_rmpppmmmmppmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppmmmStage1Seeds0_checked, bittt_node_rmpppmmmmppmmmStage1Seeds1_checked, bittt_node_rmpppmmmmppmmmStage1Seeds2_checked, bittt_node_rmpppmmmmppmmmStage1Seeds3_checked, bittt_node_rmpppmmmmppmmmStage1Seeds4_checked, bittt_node_rmpppmmmmppmmmStage1Seeds5_checked]

def bittt_node_rmpppmmmmppmmmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (246997723) 500000000))⟩,
    ⟨18, true, ((mkRat (35272897) 100000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (2929) 8000))⟩,
    ⟨25, true, ((mkRat (124391701) 1000000000))⟩,
    ⟨34, true, ((mkRat (28007416091) 31250000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (64187254963) 500000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (6558591011) 40000000000))⟩,
    ⟨138, true, ((mkRat (2502978903) 8000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (768893112103) 1000000000000))⟩,
    ⟨13, false, ((mkRat (901123) 1000000))⟩,
    ⟨23, false, ((mkRat (112970903139) 500000000000))⟩,
    ⟨24, false, ((mkRat (853261) 1000000))⟩,
    ⟨34, false, ((mkRat (494437735227) 500000000000))⟩,
    ⟨35, false, ((mkRat (40336746749) 62500000000))⟩,
    ⟨37, false, ((mkRat (401461538389) 500000000000))⟩,
    ⟨38, false, ((mkRat (94472320271) 100000000000))⟩,
    ⟨137, false, ((mkRat (38579) 50000))⟩,
    ⟨234, false, ((mkRat (175934693681) 250000000000))⟩,
    ⟨135, true, ((mkRat (117687) 1000000))⟩,
    ⟨345, true, ((mkRat (83907) 500000))⟩,
    ⟨139, true, ((mkRat (13941) 125000))⟩,
    ⟨346, true, ((mkRat (153329) 1000000))⟩,
    ⟨379, true, ((mkRat (95783) 1000000))⟩,
    ⟨78, true, ((mkRat (143191) 1000000))⟩,
    ⟨245, true, ((mkRat (1773) 12500))⟩,
    ⟨135, true, ((mkRat (79251) 500000))⟩,
    ⟨189, true, ((mkRat (56673) 500000))⟩,
    ⟨56, true, ((mkRat (51999) 500000))⟩,
    ⟨245, true, ((mkRat (143923) 1000000))⟩,
    ⟨458, true, ((mkRat (53331) 500000))⟩,
    ⟨489, true, ((mkRat (48957) 500000))⟩,
    ⟨35, true, ((mkRat (144999) 500000))⟩,
    ⟨48, true, ((mkRat (146331) 500000))⟩,
    ⟨138, true, ((mkRat (158937) 500000))⟩,
    ⟨234, true, ((mkRat (339329) 1000000))⟩,
    ⟨348, true, ((mkRat (141957) 500000))⟩,
    ⟨345, true, ((mkRat (136873) 500000))⟩,
    ⟨458, true, ((mkRat (73911) 500000))⟩,
    ⟨35, false, ((mkRat (62213) 100000))⟩,
    ⟨136, true, ((mkRat (127437) 1000000))⟩,
    ⟨346, true, ((mkRat (10931) 62500))⟩,
    ⟨189, true, ((mkRat (15003) 100000))⟩,
    ⟨489, true, ((mkRat (138931) 1000000))⟩,
    ⟨48, true, ((mkRat (166911) 500000))⟩,
    ⟨123, true, ((mkRat (313437) 1000000))⟩,
    ⟨138, true, ((mkRat (177279) 500000))⟩,
    ⟨234, true, ((mkRat (5639) 15625))⟩,
    ⟨348, true, ((mkRat (324931) 1000000))⟩,
    ⟨135, true, ((mkRat (32451) 200000))⟩,
    ⟨56, true, ((mkRat (105727) 1000000))⟩,
    ⟨35, true, ((mkRat (291727) 1000000))⟩,
    ⟨345, true, ((mkRat (138177) 500000))⟩,
    ⟨458, true, ((mkRat (80149) 500000))⟩,
    ⟨35, false, ((mkRat (309761) 500000))⟩,
    ⟨136, true, ((mkRat (128537) 1000000))⟩,
    ⟨346, true, ((mkRat (22003) 125000))⟩,
    ⟨189, true, ((mkRat (154279) 1000000))⟩,
    ⟨489, true, ((mkRat (9287) 62500))⟩,
    ⟨48, true, ((mkRat (173149) 500000))⟩,
    ⟨123, true, ((mkRat (314537) 1000000))⟩,
    ⟨138, true, ((mkRat (358807) 1000000))⟩,
    ⟨234, true, ((mkRat (45253) 125000))⟩,
    ⟨348, true, ((mkRat (5228) 15625))⟩,
    ⟨135, true, ((mkRat (1299) 8000))⟩,
    ⟨56, true, ((mkRat (21191) 200000))⟩,
    ⟨24, false, ((mkRat (426397) 500000))⟩,
    ⟨35, true, ((mkRat (58391) 200000))⟩,
    ⟨345, true, ((mkRat (276491) 1000000))⟩,
    ⟨458, true, ((mkRat (6543) 40000))⟩,
    ⟨35, false, ((mkRat (123877) 200000))⟩,
    ⟨136, true, ((mkRat (128583) 1000000))⟩,
    ⟨346, true, ((mkRat (176083) 1000000))⟩,
    ⟨189, true, ((mkRat (154771) 1000000))⟩,
    ⟨489, true, ((mkRat (151199) 1000000))⟩,
    ⟨48, true, ((mkRat (13983) 40000))⟩,
    ⟨123, true, ((mkRat (314583) 1000000))⟩,
    ⟨138, true, ((mkRat (359299) 1000000))⟩,
    ⟨234, true, ((mkRat (362083) 1000000))⟩,
    ⟨348, true, ((mkRat (337199) 1000000))⟩,
    ⟨135, true, ((mkRat (162469) 1000000))⟩,
    ⟨56, true, ((mkRat (21197) 200000))⟩,
    ⟨24, false, ((mkRat (170547) 200000))⟩,
    ⟨35, true, ((mkRat (58397) 200000))⟩,
    ⟨345, true, ((mkRat (138249) 500000))⟩,
    ⟨458, true, ((mkRat (164461) 1000000))⟩,
    ⟨35, false, ((mkRat (309689) 500000))⟩,
    ⟨136, true, ((mkRat (128599) 1000000))⟩,
    ⟨346, true, ((mkRat (88043) 500000))⟩,
    ⟨189, true, ((mkRat (38707) 250000))⟩,
    ⟨489, true, ((mkRat (37973) 250000))⟩,
    ⟨48, true, ((mkRat (350461) 1000000))⟩,
    ⟨123, true, ((mkRat (314599) 1000000))⟩,
    ⟨138, true, ((mkRat (89839) 250000))⟩,
    ⟨234, true, ((mkRat (181043) 500000))⟩,
    ⟨348, true, ((mkRat (84473) 250000))⟩,
    ⟨135, true, ((mkRat (81241) 500000))⟩,
    ⟨56, true, ((mkRat (105989) 1000000))⟩,
    ⟨179, true, ((mkRat (2179) 15625))⟩,
    ⟨24, false, ((mkRat (213183) 250000))⟩,
    ⟨35, true, ((mkRat (291989) 1000000))⟩,
    ⟨458, true, ((mkRat (20587) 125000))⟩,
    ⟨136, true, ((mkRat (128601) 1000000))⟩,
    ⟨489, true, ((mkRat (76039) 500000))⟩,
    ⟨156, true, ((mkRat (51091) 500000))⟩,
    ⟨48, true, ((mkRat (43837) 125000))⟩,
    ⟨123, true, ((mkRat (314601) 1000000))⟩,
    ⟨348, true, ((mkRat (169039) 500000))⟩,
    ⟨135, true, ((mkRat (162483) 1000000))⟩,
    ⟨56, true, ((mkRat (10599) 100000))⟩,
    ⟨456, true, ((mkRat (130511) 1000000))⟩,
    ⟨16, true, ((mkRat (75293) 250000))⟩,
    ⟨35, true, ((mkRat (29199) 100000))⟩,
    ⟨46, true, ((mkRat (329501) 1000000))⟩,
    ⟨458, true, ((mkRat (82379) 500000))⟩,
    ⟨489, true, ((mkRat (152127) 1000000))⟩,
    ⟨48, true, ((mkRat (175379) 500000))⟩,
    ⟨348, true, ((mkRat (338127) 1000000))⟩,
    ⟨479, true, ((mkRat (6283) 40000))⟩,
    ⟨347, true, ((mkRat (172929) 500000))⟩,
    ⟨367, true, ((mkRat (31221) 200000))⟩]
theorem bittt_node_rmpppmmmmppmmmStage1Records_eq : bittt_node_rmpppmmmmppmmmStage1Records = bittt_node_rmpppmmmmppmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmppmmmStage1Area0_checked :
    bittt_node_rmpppmmmmppmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts5 bittt_node_rmpppmmmmppmmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage1Area1_checked :
    bittt_node_rmpppmmmmppmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts5 bittt_node_rmpppmmmmppmmmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage1Area2_checked :
    bittt_node_rmpppmmmmppmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts5 bittt_node_rmpppmmmmppmmmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage1Area3_checked :
    bittt_node_rmpppmmmmppmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts5 bittt_node_rmpppmmmmppmmmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage1Area4_checked :
    bittt_node_rmpppmmmmppmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts5 bittt_node_rmpppmmmmppmmmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage1Area5_checked :
    bittt_node_rmpppmmmmppmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts5 bittt_node_rmpppmmmmppmmmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage1Area6_checked :
    bittt_node_rmpppmmmmppmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts5 bittt_node_rmpppmmmmppmmmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage1Area7_checked :
    bittt_node_rmpppmmmmppmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts5 bittt_node_rmpppmmmmppmmmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage1Area8_checked :
    bittt_node_rmpppmmmmppmmmStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts5 bittt_node_rmpppmmmmppmmmStage1Records (96,6) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage1Area_checked :
    bittt_node_rmpppmmmmppmmmStage1.area.check .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmppmmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 6)] bittt_node_rmpppmmmmppmmmStage1Records_eq (by decide +kernel) bittt_node_rmpppmmmmppmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppmmmStage1Area0_checked, bittt_node_rmpppmmmmppmmmStage1Area1_checked, bittt_node_rmpppmmmmppmmmStage1Area2_checked, bittt_node_rmpppmmmmppmmmStage1Area3_checked, bittt_node_rmpppmmmmppmmmStage1Area4_checked, bittt_node_rmpppmmmmppmmmStage1Area5_checked, bittt_node_rmpppmmmmppmmmStage1Area6_checked, bittt_node_rmpppmmmmppmmmStage1Area7_checked, bittt_node_rmpppmmmmppmmmStage1Area8_checked]

theorem bittt_node_rmpppmmmmppmmmStage1Factors0_checked :
    (listSlice bittt_node_rmpppmmmmppmmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts5 bittt_node_rmpppmmmmppmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage1Factors1_checked :
    (listSlice bittt_node_rmpppmmmmppmmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts5 bittt_node_rmpppmmmmppmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage1Factors2_checked :
    (listSlice bittt_node_rmpppmmmmppmmmStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts5 bittt_node_rmpppmmmmppmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage1Factors3_checked :
    (listSlice bittt_node_rmpppmmmmppmmmStage1.coordinate.factors (24,1)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts5 bittt_node_rmpppmmmmppmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage1Factors_checked : bittt_node_rmpppmmmmppmmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts5 bittt_node_rmpppmmmmppmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppmmmStage1Factors0_checked, bittt_node_rmpppmmmmppmmmStage1Factors1_checked, bittt_node_rmpppmmmmppmmmStage1Factors2_checked, bittt_node_rmpppmmmmppmmmStage1Factors3_checked]

def bittt_node_rmpppmmmmppmmmStage1CutData1 : List Cut := (bittt_node_rmpppmmmmppmmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmppmmmStage1CutBox1 : Box := [((mkRat (347) 500), (mkRat (901123) 1000000)), ((mkRat (2929) 8000), (mkRat (213183) 250000)), ((mkRat (108993) 1000000), (mkRat (261781) 1000000)), ((mkRat (25801) 250000), (mkRat (24491) 62500)), ((mkRat (15969) 125000), (mkRat (17219) 40000)), ((mkRat (42469) 125000), (mkRat (329641) 500000)), ((mkRat (318369) 1000000), (mkRat (832313) 1000000)), ((mkRat (1021) 8000), (mkRat (72289) 125000)), ((mkRat (711809) 1000000), 1), ((mkRat (385791) 500000), (mkRat (440169) 500000)), ((mkRat (101651) 200000), (mkRat (54967) 62500)), ((mkRat (44529) 50000), 1), ((mkRat (111567) 250000), (mkRat (431751) 500000)), ((mkRat (34677) 100000), (mkRat (47269) 62500))]
theorem bittt_node_rmpppmmmmppmmmStage1Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1CutData1 = some bittt_node_rmpppmmmmppmmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage1CutData2 : List Cut := (bittt_node_rmpppmmmmppmmmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmppmmmStage1CutBox2 : Box := [((mkRat (347) 500), (mkRat (2243) 2500)), ((mkRat (2929) 8000), (mkRat (827529) 1000000)), ((mkRat (108993) 1000000), (mkRat (261781) 1000000)), ((mkRat (25801) 250000), (mkRat (24491) 62500)), ((mkRat (15969) 125000), (mkRat (17219) 40000)), ((mkRat (42469) 125000), (mkRat (329641) 500000)), ((mkRat (318369) 1000000), (mkRat (832313) 1000000)), ((mkRat (1021) 8000), (mkRat (72289) 125000)), ((mkRat (711809) 1000000), 1), ((mkRat (385791) 500000), (mkRat (88019) 100000)), ((mkRat (31897) 62500), (mkRat (109929) 125000)), ((mkRat (44529) 50000), 1), ((mkRat (111567) 250000), (mkRat (431751) 500000)), ((mkRat (34677) 100000), (mkRat (47269) 62500))]
theorem bittt_node_rmpppmmmmppmmmStage1Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage1CutBox1 bittt_node_rmpppmmmmppmmmStage1CutData2 = some bittt_node_rmpppmmmmppmmmStage1CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage1CutData3 : List Cut := (bittt_node_rmpppmmmmppmmmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmppmmmStage1CutBox3 : Box := [((mkRat (347) 500), (mkRat (2243) 2500)), ((mkRat (74489) 200000), (mkRat (827529) 1000000)), ((mkRat (108993) 1000000), (mkRat (261781) 1000000)), ((mkRat (25801) 250000), (mkRat (24491) 62500)), ((mkRat (15969) 125000), (mkRat (82101) 200000)), ((mkRat (34251) 100000), (mkRat (64631) 100000)), ((mkRat (318369) 1000000), (mkRat (81009) 100000)), ((mkRat (1021) 8000), (mkRat (72289) 125000)), ((mkRat (711809) 1000000), 1), ((mkRat (385791) 500000), (mkRat (88019) 100000)), ((mkRat (31897) 62500), (mkRat (109929) 125000)), ((mkRat (44529) 50000), 1), ((mkRat (111567) 250000), (mkRat (431751) 500000)), ((mkRat (34677) 100000), (mkRat (47269) 62500))]
theorem bittt_node_rmpppmmmmppmmmStage1Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage1CutBox2 bittt_node_rmpppmmmmppmmmStage1CutData3 = some bittt_node_rmpppmmmmppmmmStage1CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage1CutData4 : List Cut := (bittt_node_rmpppmmmmppmmmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmppmmmStage1CutBox4 : Box := [((mkRat (347) 500), (mkRat (2243) 2500)), ((mkRat (74489) 200000), (mkRat (827529) 1000000)), ((mkRat (108993) 1000000), (mkRat (261781) 1000000)), ((mkRat (25801) 250000), (mkRat (24491) 62500)), ((mkRat (15969) 125000), (mkRat (82101) 200000)), ((mkRat (34251) 100000), (mkRat (64631) 100000)), ((mkRat (335679) 1000000), (mkRat (81009) 100000)), ((mkRat (1021) 8000), (mkRat (556751) 1000000)), ((mkRat (711809) 1000000), 1), ((mkRat (385791) 500000), (mkRat (88019) 100000)), ((mkRat (31897) 62500), (mkRat (109929) 125000)), ((mkRat (44529) 50000), 1), ((mkRat (452859) 1000000), (mkRat (21581) 25000)), ((mkRat (43539) 125000), (mkRat (47269) 62500))]
theorem bittt_node_rmpppmmmmppmmmStage1Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage1CutBox3 bittt_node_rmpppmmmmppmmmStage1CutData4 = some bittt_node_rmpppmmmmppmmmStage1CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage1CutData5 : List Cut := (bittt_node_rmpppmmmmppmmmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmppmmmStage1CutBox5 : Box := [((mkRat (347) 500), (mkRat (2243) 2500)), ((mkRat (74489) 200000), (mkRat (827529) 1000000)), ((mkRat (108993) 1000000), (mkRat (261781) 1000000)), ((mkRat (25801) 250000), (mkRat (24491) 62500)), ((mkRat (32087) 250000), (mkRat (82101) 200000)), ((mkRat (34251) 100000), (mkRat (64631) 100000)), ((mkRat (171437) 500000), (mkRat (81009) 100000)), ((mkRat (64793) 500000), (mkRat (550731) 1000000)), ((mkRat (711809) 1000000), 1), ((mkRat (385791) 500000), (mkRat (88019) 100000)), ((mkRat (31897) 62500), (mkRat (109929) 125000)), ((mkRat (44529) 50000), 1), ((mkRat (452859) 1000000), (mkRat (21581) 25000)), ((mkRat (43539) 125000), (mkRat (750041) 1000000))]
theorem bittt_node_rmpppmmmmppmmmStage1Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage1CutBox4 bittt_node_rmpppmmmmppmmmStage1CutData5 = some bittt_node_rmpppmmmmppmmmStage1CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage1CutData6 : List Cut := (bittt_node_rmpppmmmmppmmmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmppmmmStage1CutBox6 : Box := [((mkRat (347) 500), (mkRat (2243) 2500)), ((mkRat (74489) 200000), (mkRat (827529) 1000000)), ((mkRat (108993) 1000000), (mkRat (261781) 1000000)), ((mkRat (25801) 250000), (mkRat (24481) 62500)), ((mkRat (32087) 250000), (mkRat (82101) 200000)), ((mkRat (34251) 100000), (mkRat (64631) 100000)), ((mkRat (171437) 500000), (mkRat (81009) 100000)), ((mkRat (64793) 500000), (mkRat (550731) 1000000)), ((mkRat (28497) 40000), 1), ((mkRat (385791) 500000), (mkRat (88019) 100000)), ((mkRat (31897) 62500), (mkRat (879409) 1000000)), ((mkRat (178279) 200000), 1), ((mkRat (452859) 1000000), (mkRat (21581) 25000)), ((mkRat (175459) 500000), (mkRat (750041) 1000000))]
theorem bittt_node_rmpppmmmmppmmmStage1Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage1CutBox5 bittt_node_rmpppmmmmppmmmStage1CutData6 = some bittt_node_rmpppmmmmppmmmStage1CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage1CutData7 : List Cut := (bittt_node_rmpppmmmmppmmmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmppmmmStage1CutBox7 : Box := [((mkRat (347) 500), (mkRat (2243) 2500)), ((mkRat (74489) 200000), (mkRat (12921) 15625)), ((mkRat (56191) 500000), (mkRat (261347) 1000000)), ((mkRat (20731) 200000), (mkRat (24481) 62500)), ((mkRat (32087) 250000), (mkRat (82101) 200000)), ((mkRat (34251) 100000), (mkRat (64631) 100000)), ((mkRat (171437) 500000), (mkRat (81009) 100000)), ((mkRat (64793) 500000), (mkRat (550731) 1000000)), ((mkRat (28497) 40000), 1), ((mkRat (774063) 1000000), (mkRat (88019) 100000)), ((mkRat (31897) 62500), (mkRat (879409) 1000000)), ((mkRat (178279) 200000), 1), ((mkRat (452859) 1000000), (mkRat (21581) 25000)), ((mkRat (175459) 500000), (mkRat (750041) 1000000))]
theorem bittt_node_rmpppmmmmppmmmStage1Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage1CutBox6 bittt_node_rmpppmmmmppmmmStage1CutData7 = some bittt_node_rmpppmmmmppmmmStage1CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage1CutData8 : List Cut := (bittt_node_rmpppmmmmppmmmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmppmmmStage1CutBox8 : Box := [((mkRat (347) 500), (mkRat (35857) 40000)), ((mkRat (375607) 1000000), (mkRat (12921) 15625)), ((mkRat (56191) 500000), (mkRat (261347) 1000000)), ((mkRat (20731) 200000), (mkRat (24481) 62500)), ((mkRat (32087) 250000), (mkRat (82101) 200000)), ((mkRat (34251) 100000), (mkRat (64631) 100000)), ((mkRat (171437) 500000), (mkRat (81009) 100000)), ((mkRat (64793) 500000), (mkRat (550731) 1000000)), ((mkRat (28497) 40000), 1), ((mkRat (774063) 1000000), (mkRat (176007) 200000)), ((mkRat (257637) 500000), (mkRat (219719) 250000)), ((mkRat (178279) 200000), 1), ((mkRat (452859) 1000000), (mkRat (21581) 25000)), ((mkRat (175459) 500000), (mkRat (750041) 1000000))]
theorem bittt_node_rmpppmmmmppmmmStage1Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage1CutBox7 bittt_node_rmpppmmmmppmmmStage1CutData8 = some bittt_node_rmpppmmmmppmmmStage1CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage1CutData9 : List Cut := (bittt_node_rmpppmmmmppmmmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmmppmmmStage1CutBox9 : Box := [((mkRat (347) 500), (mkRat (35857) 40000)), ((mkRat (375607) 1000000), (mkRat (12921) 15625)), ((mkRat (56191) 500000), (mkRat (261347) 1000000)), ((mkRat (20731) 200000), (mkRat (24481) 62500)), ((mkRat (32087) 250000), (mkRat (407237) 1000000)), ((mkRat (17167) 50000), (mkRat (644831) 1000000)), ((mkRat (171437) 500000), (mkRat (808929) 1000000)), ((mkRat (64793) 500000), (mkRat (550731) 1000000)), ((mkRat (28497) 40000), 1), ((mkRat (774063) 1000000), (mkRat (176007) 200000)), ((mkRat (257637) 500000), (mkRat (219719) 250000)), ((mkRat (178279) 200000), 1), ((mkRat (230423) 500000), (mkRat (21581) 25000)), ((mkRat (175459) 500000), (mkRat (750041) 1000000))]
theorem bittt_node_rmpppmmmmppmmmStage1Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage1CutBox8 bittt_node_rmpppmmmmppmmmStage1CutData9 = some bittt_node_rmpppmmmmppmmmStage1CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage1CutData10 : List Cut := (bittt_node_rmpppmmmmppmmmStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmmmppmmmStage1CutBox10 : Box := [((mkRat (347) 500), (mkRat (35857) 40000)), ((mkRat (375607) 1000000), (mkRat (12921) 15625)), ((mkRat (56191) 500000), (mkRat (261347) 1000000)), ((mkRat (20731) 200000), (mkRat (24481) 62500)), ((mkRat (32147) 250000), (mkRat (407237) 1000000)), ((mkRat (17167) 50000), (mkRat (644831) 1000000)), ((mkRat (171437) 500000), (mkRat (808929) 1000000)), ((mkRat (32883) 250000), (mkRat (545753) 1000000)), ((mkRat (28497) 40000), 1), ((mkRat (774063) 1000000), (mkRat (176007) 200000)), ((mkRat (257637) 500000), (mkRat (219719) 250000)), ((mkRat (178279) 200000), 1), ((mkRat (230423) 500000), (mkRat (862587) 1000000)), ((mkRat (70313) 200000), (mkRat (750041) 1000000))]
theorem bittt_node_rmpppmmmmppmmmStage1Cut10_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage1CutBox9 bittt_node_rmpppmmmmppmmmStage1CutData10 = some bittt_node_rmpppmmmmppmmmStage1CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage1CutData11 : List Cut := (bittt_node_rmpppmmmmppmmmStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmmmppmmmStage1CutBox11 : Box := [((mkRat (347) 500), (mkRat (35857) 40000)), ((mkRat (375607) 1000000), (mkRat (12921) 15625)), ((mkRat (56191) 500000), (mkRat (261347) 1000000)), ((mkRat (20731) 200000), (mkRat (389373) 1000000)), ((mkRat (32147) 250000), (mkRat (407237) 1000000)), ((mkRat (17167) 50000), (mkRat (644831) 1000000)), ((mkRat (171567) 500000), (mkRat (808929) 1000000)), ((mkRat (32883) 250000), (mkRat (545753) 1000000)), ((mkRat (28497) 40000), 1), ((mkRat (774063) 1000000), (mkRat (176007) 200000)), ((mkRat (257637) 500000), (mkRat (219713) 250000)), ((mkRat (178279) 200000), 1), ((mkRat (230423) 500000), (mkRat (862587) 1000000)), ((mkRat (353321) 1000000), (mkRat (93677) 125000))]
theorem bittt_node_rmpppmmmmppmmmStage1Cut11_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage1CutBox10 bittt_node_rmpppmmmmppmmmStage1CutData11 = some bittt_node_rmpppmmmmppmmmStage1CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage1CutData12 : List Cut := (bittt_node_rmpppmmmmppmmmStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmmmppmmmStage1CutBox12 : Box := [((mkRat (347) 500), (mkRat (35857) 40000)), ((mkRat (375607) 1000000), (mkRat (12921) 15625)), ((mkRat (56231) 500000), (mkRat (260681) 1000000)), ((mkRat (20731) 200000), (mkRat (389373) 1000000)), ((mkRat (32147) 250000), (mkRat (407237) 1000000)), ((mkRat (17167) 50000), (mkRat (644831) 1000000)), ((mkRat (171567) 500000), (mkRat (808929) 1000000)), ((mkRat (32883) 250000), (mkRat (545753) 1000000)), ((mkRat (178413) 250000), 1), ((mkRat (387129) 500000), (mkRat (176007) 200000)), ((mkRat (257637) 500000), (mkRat (219713) 250000)), ((mkRat (55877) 62500), 1), ((mkRat (230423) 500000), (mkRat (862587) 1000000)), ((mkRat (353321) 1000000), (mkRat (93677) 125000))]
theorem bittt_node_rmpppmmmmppmmmStage1Cut12_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage1CutBox11 bittt_node_rmpppmmmmppmmmStage1CutData12 = some bittt_node_rmpppmmmmppmmmStage1CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage1CutData13 : List Cut := (bittt_node_rmpppmmmmppmmmStage1.coordinate.updates.drop 60).take 5
def bittt_node_rmpppmmmmppmmmStage1CutBox13 : Box := [((mkRat (347) 500), (mkRat (35857) 40000)), ((mkRat (375607) 1000000), (mkRat (41313) 50000)), ((mkRat (56231) 500000), (mkRat (260681) 1000000)), ((mkRat (20749) 200000), (mkRat (389373) 1000000)), ((mkRat (32147) 250000), (mkRat (407237) 1000000)), ((mkRat (17167) 50000), (mkRat (644831) 1000000)), ((mkRat (171567) 500000), (mkRat (808929) 1000000)), ((mkRat (32883) 250000), (mkRat (545753) 1000000)), ((mkRat (178413) 250000), 1), ((mkRat (387129) 500000), (mkRat (176003) 200000)), ((mkRat (515719) 1000000), (mkRat (878839) 1000000)), ((mkRat (55877) 62500), 1), ((mkRat (230423) 500000), (mkRat (862587) 1000000)), ((mkRat (353321) 1000000), (mkRat (93677) 125000))]
theorem bittt_node_rmpppmmmmppmmmStage1Cut13_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage1CutBox12 bittt_node_rmpppmmmmppmmmStage1CutData13 = some bittt_node_rmpppmmmmppmmmStage1CutBox13 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage1CutData14 : List Cut := (bittt_node_rmpppmmmmppmmmStage1.coordinate.updates.drop 65).take 5
def bittt_node_rmpppmmmmppmmmStage1CutBox14 : Box := [((mkRat (347) 500), (mkRat (111787) 125000)), ((mkRat (377517) 1000000), (mkRat (41313) 50000)), ((mkRat (56231) 500000), (mkRat (260681) 1000000)), ((mkRat (20749) 200000), (mkRat (389373) 1000000)), ((mkRat (32147) 250000), (mkRat (405049) 1000000)), ((mkRat (343959) 1000000), (mkRat (128513) 200000)), ((mkRat (171567) 500000), (mkRat (808929) 1000000)), ((mkRat (32883) 250000), (mkRat (545753) 1000000)), ((mkRat (178413) 250000), 1), ((mkRat (387129) 500000), (mkRat (176003) 200000)), ((mkRat (515719) 1000000), (mkRat (878839) 1000000)), ((mkRat (55877) 62500), 1), ((mkRat (230423) 500000), (mkRat (862587) 1000000)), ((mkRat (353321) 1000000), (mkRat (93677) 125000))]
theorem bittt_node_rmpppmmmmppmmmStage1Cut14_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage1CutBox13 bittt_node_rmpppmmmmppmmmStage1CutData14 = some bittt_node_rmpppmmmmppmmmStage1CutBox14 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage1CutData15 : List Cut := (bittt_node_rmpppmmmmppmmmStage1.coordinate.updates.drop 70).take 5
def bittt_node_rmpppmmmmppmmmStage1CutBox15 : Box := [((mkRat (347) 500), (mkRat (111787) 125000)), ((mkRat (377517) 1000000), (mkRat (41313) 50000)), ((mkRat (56231) 500000), (mkRat (260681) 1000000)), ((mkRat (20749) 200000), (mkRat (389373) 1000000)), ((mkRat (32147) 250000), (mkRat (405049) 1000000)), ((mkRat (343959) 1000000), (mkRat (128513) 200000)), ((mkRat (171567) 500000), (mkRat (807659) 1000000)), ((mkRat (131589) 1000000), (mkRat (541417) 1000000)), ((mkRat (178413) 250000), 1), ((mkRat (387129) 500000), (mkRat (176003) 200000)), ((mkRat (515719) 1000000), (mkRat (878839) 1000000)), ((mkRat (55877) 62500), 1), ((mkRat (230787) 500000), (mkRat (13474) 15625)), ((mkRat (353321) 1000000), (mkRat (93677) 125000))]
theorem bittt_node_rmpppmmmmppmmmStage1Cut15_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage1CutBox14 bittt_node_rmpppmmmmppmmmStage1CutData15 = some bittt_node_rmpppmmmmppmmmStage1CutBox15 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage1CutData16 : List Cut := (bittt_node_rmpppmmmmppmmmStage1.coordinate.updates.drop 75).take 5
def bittt_node_rmpppmmmmppmmmStage1CutBox16 : Box := [((mkRat (347) 500), (mkRat (111787) 125000)), ((mkRat (377517) 1000000), (mkRat (41313) 50000)), ((mkRat (56231) 500000), (mkRat (260681) 1000000)), ((mkRat (20749) 200000), (mkRat (194659) 500000)), ((mkRat (32171) 250000), (mkRat (405049) 1000000)), ((mkRat (343959) 1000000), (mkRat (128513) 200000)), ((mkRat (21447) 62500), (mkRat (807659) 1000000)), ((mkRat (131589) 1000000), (mkRat (541417) 1000000)), ((mkRat (178413) 250000), 1), ((mkRat (387129) 500000), (mkRat (176003) 200000)), ((mkRat (515719) 1000000), (mkRat (878839) 1000000)), ((mkRat (55877) 62500), 1), ((mkRat (230787) 500000), (mkRat (13474) 15625)), ((mkRat (353933) 1000000), (mkRat (748249) 1000000))]
theorem bittt_node_rmpppmmmmppmmmStage1Cut16_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage1CutBox15 bittt_node_rmpppmmmmppmmmStage1CutData16 = some bittt_node_rmpppmmmmppmmmStage1CutBox16 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmStage1CutData17 : List Cut := (bittt_node_rmpppmmmmppmmmStage1.coordinate.updates.drop 80).take 2
def bittt_node_rmpppmmmmppmmmStage1CutBox17 : Box := [((mkRat (347) 500), (mkRat (111787) 125000)), ((mkRat (377517) 1000000), (mkRat (41313) 50000)), ((mkRat (56231) 500000), (mkRat (260681) 1000000)), ((mkRat (20749) 200000), (mkRat (194659) 500000)), ((mkRat (32171) 250000), (mkRat (405049) 1000000)), ((mkRat (343959) 1000000), (mkRat (128513) 200000)), ((mkRat (21447) 62500), (mkRat (807659) 1000000)), ((mkRat (131589) 1000000), (mkRat (541417) 1000000)), ((mkRat (713729) 1000000), 1), ((mkRat (387129) 500000), (mkRat (176003) 200000)), ((mkRat (515719) 1000000), (mkRat (878839) 1000000)), ((mkRat (894243) 1000000), 1), ((mkRat (230787) 500000), (mkRat (13474) 15625)), ((mkRat (353933) 1000000), (mkRat (748249) 1000000))]
theorem bittt_node_rmpppmmmmppmmmStage1Cut17_checked : fastRefineBox (bittt_node_rmpppmmmmppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage1CutBox16 bittt_node_rmpppmmmmppmmmStage1CutData17 = some bittt_node_rmpppmmmmppmmmStage1CutBox17 := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1.coordinate.updates = some bittt_node_rmpppmmmmppmmmStage1.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmppmmmStage1CutData1 ++ (bittt_node_rmpppmmmmppmmmStage1CutData2 ++ (bittt_node_rmpppmmmmppmmmStage1CutData3 ++ (bittt_node_rmpppmmmmppmmmStage1CutData4 ++ (bittt_node_rmpppmmmmppmmmStage1CutData5 ++ (bittt_node_rmpppmmmmppmmmStage1CutData6 ++ (bittt_node_rmpppmmmmppmmmStage1CutData7 ++ (bittt_node_rmpppmmmmppmmmStage1CutData8 ++ (bittt_node_rmpppmmmmppmmmStage1CutData9 ++ (bittt_node_rmpppmmmmppmmmStage1CutData10 ++ (bittt_node_rmpppmmmmppmmmStage1CutData11 ++ (bittt_node_rmpppmmmmppmmmStage1CutData12 ++ (bittt_node_rmpppmmmmppmmmStage1CutData13 ++ (bittt_node_rmpppmmmmppmmmStage1CutData14 ++ (bittt_node_rmpppmmmmppmmmStage1CutData15 ++ (bittt_node_rmpppmmmmppmmmStage1CutData16 ++ (bittt_node_rmpppmmmmppmmmStage1CutData17))))))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmppmmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmppmmmStage1CutBox17 = bittt_node_rmpppmmmmppmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage1Input updates = some bittt_node_rmpppmmmmppmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage1Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage1Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage1Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage1Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage1Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage1Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage1Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage1Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage1Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage1Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage1Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage1Cut12_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage1Cut13_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage1Cut14_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage1Cut15_checked (fastRefineBox_compose bittt_node_rmpppmmmmppmmmStage1Cut16_checked (bittt_node_rmpppmmmmppmmmStage1Cut17_checked))))))))))))))))))

theorem bittt_node_rmpppmmmmppmmmStage1Coordinate_checked :
    bittt_node_rmpppmmmmppmmmStage1.coordinate.check .bittt bittt_node_rmpppmmmmppmmmStage1Input bittt_node_rmpppmmmmppmmmStage1Facts5 bittt_node_rmpppmmmmppmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmppmmmStage1Factors_checked bittt_node_rmpppmmmmppmmmStage1Cuts_checked

theorem bittt_node_rmpppmmmmppmmmStage1_checked : bittt_node_rmpppmmmmppmmmStage1.check .bittt bittt_node_rmpppmmmmppmmmStage1Input (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmppmmmStage1Signs_checked bittt_node_rmpppmmmmppmmmStage1Area_checked (bittt_node_rmpppmmmmppmmmStage1Records_eq ▸ bittt_node_rmpppmmmmppmmmStage1Coordinate_checked)

def bittt_node_rmpppmmmmppmmmEndInput : Box := [((mkRat (347) 500), (mkRat (111787) 125000)), ((mkRat (377517) 1000000), (mkRat (41313) 50000)), ((mkRat (56231) 500000), (mkRat (260681) 1000000)), ((mkRat (20749) 200000), (mkRat (194659) 500000)), ((mkRat (32171) 250000), (mkRat (405049) 1000000)), ((mkRat (343959) 1000000), (mkRat (128513) 200000)), ((mkRat (21447) 62500), (mkRat (807659) 1000000)), ((mkRat (131589) 1000000), (mkRat (541417) 1000000)), ((mkRat (713729) 1000000), 1), ((mkRat (387129) 500000), (mkRat (176003) 200000)), ((mkRat (515719) 1000000), (mkRat (878839) 1000000)), ((mkRat (894243) 1000000), 1), ((mkRat (230787) 500000), (mkRat (13474) 15625)), ((mkRat (353933) 1000000), (mkRat (748249) 1000000))]

def bittt_node_rmpppmmmmppmmmEndFacts0 : List SFact := (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))

def bittt_node_rmpppmmmmppmmmEndSignData1 : List SignStep := (bittt_node_rmpppmmmmppmmmEnd.signs.drop 0).take 8
def bittt_node_rmpppmmmmppmmmEndFacts1 : List SFact := bittt_node_rmpppmmmmppmmmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmmEndFacts0
theorem bittt_node_rmpppmmmmppmmmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmmEndInput bittt_node_rmpppmmmmppmmmEndFacts0 bittt_node_rmpppmmmmppmmmEndSignData1 = some bittt_node_rmpppmmmmppmmmEndFacts1 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmEndSignData2 : List SignStep := (bittt_node_rmpppmmmmppmmmEnd.signs.drop 8).take 8
def bittt_node_rmpppmmmmppmmmEndFacts2 : List SFact := bittt_node_rmpppmmmmppmmmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmmEndFacts1
theorem bittt_node_rmpppmmmmppmmmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmmEndInput bittt_node_rmpppmmmmppmmmEndFacts1 bittt_node_rmpppmmmmppmmmEndSignData2 = some bittt_node_rmpppmmmmppmmmEndFacts2 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmEndSignData3 : List SignStep := (bittt_node_rmpppmmmmppmmmEnd.signs.drop 16).take 8
def bittt_node_rmpppmmmmppmmmEndFacts3 : List SFact := bittt_node_rmpppmmmmppmmmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmmEndFacts2
theorem bittt_node_rmpppmmmmppmmmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmmEndInput bittt_node_rmpppmmmmppmmmEndFacts2 bittt_node_rmpppmmmmppmmmEndSignData3 = some bittt_node_rmpppmmmmppmmmEndFacts3 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmEndSignData4 : List SignStep := (bittt_node_rmpppmmmmppmmmEnd.signs.drop 24).take 8
def bittt_node_rmpppmmmmppmmmEndFacts4 : List SFact := bittt_node_rmpppmmmmppmmmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmmEndFacts3
theorem bittt_node_rmpppmmmmppmmmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmmEndInput bittt_node_rmpppmmmmppmmmEndFacts3 bittt_node_rmpppmmmmppmmmEndSignData4 = some bittt_node_rmpppmmmmppmmmEndFacts4 := by
  decide +kernel

def bittt_node_rmpppmmmmppmmmEndSignData5 : List SignStep := (bittt_node_rmpppmmmmppmmmEnd.signs.drop 32).take 7
def bittt_node_rmpppmmmmppmmmEndFacts5 : List SFact := bittt_node_rmpppmmmmppmmmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppmmmEndFacts4
theorem bittt_node_rmpppmmmmppmmmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmmEndInput bittt_node_rmpppmmmmppmmmEndFacts4 bittt_node_rmpppmmmmppmmmEndSignData5 = some bittt_node_rmpppmmmmppmmmEndFacts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmEndSigns_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppmmmEndInput bittt_node_rmpppmmmmppmmmEndFacts0 bittt_node_rmpppmmmmppmmmEnd.signs = some bittt_node_rmpppmmmmppmmmEndFacts5 := by
  let chunks := bittt_node_rmpppmmmmppmmmEndSignData1 ++ (bittt_node_rmpppmmmmppmmmEndSignData2 ++ (bittt_node_rmpppmmmmppmmmEndSignData3 ++ (bittt_node_rmpppmmmmppmmmEndSignData4 ++ (bittt_node_rmpppmmmmppmmmEndSignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmppmmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmppmmmEndInput bittt_node_rmpppmmmmppmmmEndFacts0 steps = some bittt_node_rmpppmmmmppmmmEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmppmmmEndSigns1_checked (replaySigns_compose bittt_node_rmpppmmmmppmmmEndSigns2_checked (replaySigns_compose bittt_node_rmpppmmmmppmmmEndSigns3_checked (replaySigns_compose bittt_node_rmpppmmmmppmmmEndSigns4_checked (bittt_node_rmpppmmmmppmmmEndSigns5_checked)))))

theorem bittt_node_rmpppmmmmppmmmEndSeeds0_checked :
    (listSlice bittt_node_rmpppmmmmppmmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmmEndInput bittt_node_rmpppmmmmppmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmEndSeeds1_checked :
    (listSlice bittt_node_rmpppmmmmppmmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmmEndInput bittt_node_rmpppmmmmppmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmEndSeeds2_checked :
    (listSlice bittt_node_rmpppmmmmppmmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmmEndInput bittt_node_rmpppmmmmppmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmEndSeeds3_checked :
    (listSlice bittt_node_rmpppmmmmppmmmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmmEndInput bittt_node_rmpppmmmmppmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmEndSeeds4_checked :
    (listSlice bittt_node_rmpppmmmmppmmmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmmEndInput bittt_node_rmpppmmmmppmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmEndSeeds5_checked :
    (listSlice bittt_node_rmpppmmmmppmmmEnd.area.seeds (40,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmmEndInput bittt_node_rmpppmmmmppmmmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmEndSeeds_checked : bittt_node_rmpppmmmmppmmmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppmmmEndInput bittt_node_rmpppmmmmppmmmEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppmmmEndSeeds0_checked, bittt_node_rmpppmmmmppmmmEndSeeds1_checked, bittt_node_rmpppmmmmppmmmEndSeeds2_checked, bittt_node_rmpppmmmmppmmmEndSeeds3_checked, bittt_node_rmpppmmmmppmmmEndSeeds4_checked, bittt_node_rmpppmmmmppmmmEndSeeds5_checked]

def bittt_node_rmpppmmmmppmmmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (377517) 1000000))⟩,
    ⟨25, true, ((mkRat (129850369803) 1000000000000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (449256097221) 500000000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (4146368609) 31250000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (6857535527) 40000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (4618256331) 6250000000))⟩,
    ⟨13, false, ((mkRat (111787) 125000))⟩,
    ⟨24, false, ((mkRat (41313) 50000))⟩,
    ⟨34, false, ((mkRat (98833262981) 100000000000))⟩,
    ⟨35, false, ((mkRat (78511617499) 125000000000))⟩,
    ⟨37, false, ((mkRat (399873804601) 500000000000))⟩,
    ⟨38, false, ((mkRat (471000604911) 500000000000))⟩,
    ⟨134, false, ((mkRat (133100802771) 250000000000))⟩,
    ⟨234, false, ((mkRat (173462539683) 250000000000))⟩,
    ⟨89, false, ((mkRat (285001) 500000))⟩,
    ⟨135, true, ((mkRat (6123) 50000))⟩,
    ⟨345, true, ((mkRat (88261) 500000))⟩,
    ⟨346, true, ((mkRat (159177) 1000000))⟩,
    ⟨379, true, ((mkRat (4803) 50000))⟩,
    ⟨245, true, ((mkRat (18063) 125000))⟩,
    ⟨135, true, ((mkRat (81969) 500000))⟩,
    ⟨56, true, ((mkRat (26841) 250000))⟩,
    ⟨245, true, ((mkRat (9209) 62500))⟩,
    ⟨458, true, ((mkRat (27293) 250000))⟩,
    ⟨489, true, ((mkRat (98399) 1000000))⟩,
    ⟨35, true, ((mkRat (73341) 250000))⟩,
    ⟨48, true, ((mkRat (73793) 250000))⟩,
    ⟨234, true, ((mkRat (345177) 1000000))⟩,
    ⟨348, true, ((mkRat (284399) 1000000))⟩,
    ⟨345, true, ((mkRat (284813) 1000000))⟩,
    ⟨458, true, ((mkRat (29993) 200000))⟩,
    ⟨35, false, ((mkRat (15263) 25000))⟩,
    ⟨136, true, ((mkRat (2042) 15625))⟩,
    ⟨346, true, ((mkRat (90127) 500000))⟩,
    ⟨489, true, ((mkRat (6977) 50000))⟩,
    ⟨48, true, ((mkRat (67193) 200000))⟩,
    ⟨123, true, ((mkRat (19793) 62500))⟩,
    ⟨234, true, ((mkRat (183127) 500000))⟩,
    ⟨348, true, ((mkRat (16277) 50000))⟩,
    ⟨135, true, ((mkRat (8409) 50000))⟩,
    ⟨56, true, ((mkRat (10967) 100000))⟩,
    ⟨35, true, ((mkRat (29567) 100000))⟩,
    ⟨345, true, ((mkRat (143733) 500000))⟩,
    ⟨458, true, ((mkRat (81437) 500000))⟩,
    ⟨15, true, ((mkRat (149) 1600))⟩,
    ⟨35, false, ((mkRat (607867) 1000000))⟩,
    ⟨136, true, ((mkRat (32977) 250000))⟩,
    ⟨346, true, ((mkRat (181447) 1000000))⟩,
    ⟨489, true, ((mkRat (18653) 125000))⟩,
    ⟨48, true, ((mkRat (174437) 500000))⟩,
    ⟨123, true, ((mkRat (79477) 250000))⟩,
    ⟨234, true, ((mkRat (367447) 1000000))⟩,
    ⟨348, true, ((mkRat (41903) 125000))⟩,
    ⟨135, true, ((mkRat (168317) 1000000))⟩,
    ⟨56, true, ((mkRat (109979) 1000000))⟩,
    ⟨35, true, ((mkRat (295979) 1000000))⟩,
    ⟨345, true, ((mkRat (287649) 1000000))⟩,
    ⟨458, true, ((mkRat (166381) 1000000))⟩,
    ⟨15, true, ((mkRat (46577) 500000))⟩,
    ⟨35, false, ((mkRat (151921) 250000))⟩,
    ⟨136, true, ((mkRat (131969) 1000000))⟩,
    ⟨346, true, ((mkRat (18153) 100000))⟩,
    ⟨489, true, ((mkRat (151901) 1000000))⟩,
    ⟨48, true, ((mkRat (352381) 1000000))⟩,
    ⟨123, true, ((mkRat (317969) 1000000))⟩,
    ⟨234, true, ((mkRat (36753) 100000))⟩,
    ⟨348, true, ((mkRat (337901) 1000000))⟩,
    ⟨135, true, ((mkRat (42081) 250000))⟩,
    ⟨56, true, ((mkRat (110021) 1000000))⟩,
    ⟨35, true, ((mkRat (296021) 1000000))⟩,
    ⟨345, true, ((mkRat (71917) 250000))⟩,
    ⟨458, true, ((mkRat (16733) 100000))⟩,
    ⟨15, true, ((mkRat (46579) 500000))⟩,
    ⟨35, false, ((mkRat (121533) 200000))⟩,
    ⟨136, true, ((mkRat (65987) 500000))⟩,
    ⟨346, true, ((mkRat (90769) 500000))⟩,
    ⟨489, true, ((mkRat (152633) 1000000))⟩,
    ⟨156, true, ((mkRat (12887) 125000))⟩,
    ⟨48, true, ((mkRat (35333) 100000))⟩,
    ⟨123, true, ((mkRat (158987) 500000))⟩,
    ⟨234, true, ((mkRat (183769) 500000))⟩,
    ⟨348, true, ((mkRat (338633) 1000000))⟩,
    ⟨135, true, ((mkRat (6733) 40000))⟩,
    ⟨56, true, ((mkRat (55013) 500000))⟩,
    ⟨35, true, ((mkRat (148013) 500000))⟩,
    ⟨345, true, ((mkRat (28767) 100000))⟩,
    ⟨458, true, ((mkRat (83793) 500000))⟩,
    ⟨15, true, ((mkRat (93159) 1000000))⟩,
    ⟨489, true, ((mkRat (2388) 15625))⟩,
    ⟨48, true, ((mkRat (176793) 500000))⟩,
    ⟨348, true, ((mkRat (21177) 62500))⟩,
    ⟨56, true, ((mkRat (110027) 1000000))⟩,
    ⟨35, true, ((mkRat (296027) 1000000))⟩,
    ⟨458, true, ((mkRat (20957) 125000))⟩,
    ⟨489, true, ((mkRat (76443) 500000))⟩,
    ⟨48, true, ((mkRat (44207) 125000))⟩,
    ⟨348, true, ((mkRat (169443) 500000))⟩,
    ⟨458, true, ((mkRat (83837) 500000))⟩,
    ⟨489, true, ((mkRat (152901) 1000000))⟩,
    ⟨48, true, ((mkRat (176837) 500000))⟩,
    ⟨348, true, ((mkRat (338901) 1000000))⟩,
    ⟨458, true, ((mkRat (167679) 1000000))⟩,
    ⟨489, true, ((mkRat (30581) 200000))⟩,
    ⟨48, true, ((mkRat (353679) 1000000))⟩,
    ⟨348, true, ((mkRat (67781) 200000))⟩,
    ⟨479, true, ((mkRat (158231) 1000000))⟩,
    ⟨458, true, ((mkRat (167681) 1000000))⟩,
    ⟨489, true, ((mkRat (76453) 500000))⟩,
    ⟨48, true, ((mkRat (353681) 1000000))⟩]
theorem bittt_node_rmpppmmmmppmmmEndRecords_eq : bittt_node_rmpppmmmmppmmmEndRecords = bittt_node_rmpppmmmmppmmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmppmmmEndArea0_checked :
    bittt_node_rmpppmmmmppmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmEndInput bittt_node_rmpppmmmmppmmmEndFacts5 bittt_node_rmpppmmmmppmmmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmEndArea1_checked :
    bittt_node_rmpppmmmmppmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmEndInput bittt_node_rmpppmmmmppmmmEndFacts5 bittt_node_rmpppmmmmppmmmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmEndArea2_checked :
    bittt_node_rmpppmmmmppmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmEndInput bittt_node_rmpppmmmmppmmmEndFacts5 bittt_node_rmpppmmmmppmmmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmEndArea3_checked :
    bittt_node_rmpppmmmmppmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmEndInput bittt_node_rmpppmmmmppmmmEndFacts5 bittt_node_rmpppmmmmppmmmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmEndArea4_checked :
    bittt_node_rmpppmmmmppmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmEndInput bittt_node_rmpppmmmmppmmmEndFacts5 bittt_node_rmpppmmmmppmmmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmEndArea5_checked :
    bittt_node_rmpppmmmmppmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmEndInput bittt_node_rmpppmmmmppmmmEndFacts5 bittt_node_rmpppmmmmppmmmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmEndArea6_checked :
    bittt_node_rmpppmmmmppmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmEndInput bittt_node_rmpppmmmmppmmmEndFacts5 bittt_node_rmpppmmmmppmmmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmEndArea7_checked :
    bittt_node_rmpppmmmmppmmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmppmmmEndInput bittt_node_rmpppmmmmppmmmEndFacts5 bittt_node_rmpppmmmmppmmmEndRecords (84,11) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppmmmEndArea_checked :
    bittt_node_rmpppmmmmppmmmEnd.area.check .bittt bittt_node_rmpppmmmmppmmmEndInput bittt_node_rmpppmmmmppmmmEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmppmmmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 11)] bittt_node_rmpppmmmmppmmmEndRecords_eq (by decide +kernel) bittt_node_rmpppmmmmppmmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppmmmEndArea0_checked, bittt_node_rmpppmmmmppmmmEndArea1_checked, bittt_node_rmpppmmmmppmmmEndArea2_checked, bittt_node_rmpppmmmmppmmmEndArea3_checked, bittt_node_rmpppmmmmppmmmEndArea4_checked, bittt_node_rmpppmmmmppmmmEndArea5_checked, bittt_node_rmpppmmmmppmmmEndArea6_checked, bittt_node_rmpppmmmmppmmmEndArea7_checked]

theorem bittt_node_rmpppmmmmppmmmEnd_checked : bittt_node_rmpppmmmmppmmmEnd.check .bittt bittt_node_rmpppmmmmppmmmEndInput (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  apply WeightedLeaf.check_of_parts bittt_node_rmpppmmmmppmmmEndSigns_checked bittt_node_rmpppmmmmppmmmEndArea_checked
  rw [← bittt_node_rmpppmmmmppmmmEndRecords_eq]
  decide +kernel

def bittt_node_rmpppmmmmppmmm : Branch :=
  .refine bittt_node_rmpppmmmmppmmmStage0 (.refine bittt_node_rmpppmmmmppmmmStage1 (.weighted bittt_node_rmpppmmmmppmmmEnd))

theorem bittt_node_rmpppmmmmppmmm_checked : bittt_node_rmpppmmmmppmmm.check .bittt [((mkRat (347) 500), (mkRat (478541) 500000)), ((mkRat (167141) 500000), (mkRat (899437) 1000000)), ((mkRat (5169) 50000), (mkRat (152573) 500000)), ((mkRat (97161) 1000000), (mkRat (24719) 62500)), ((mkRat (12437) 100000), (mkRat (62361) 125000)), ((mkRat (322873) 1000000), (mkRat (144271) 200000)), ((mkRat (78819) 250000), (mkRat (43543) 50000)), ((mkRat (125593) 1000000), (mkRat (631489) 1000000)), ((mkRat (1918) 3125), 1), ((mkRat (378723) 500000), (mkRat (440637) 500000)), ((mkRat (24029) 50000), (mkRat (440227) 500000)), ((mkRat (81749) 100000), 1), ((mkRat (82669) 200000), (mkRat (43231) 50000)), ((mkRat (340821) 1000000), (mkRat (788967) 1000000))] (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  change bittt_node_rmpppmmmmppmmmStage0.check .bittt bittt_node_rmpppmmmmppmmmStage0Input (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) && (bittt_node_rmpppmmmmppmmmStage1.check .bittt bittt_node_rmpppmmmmppmmmStage1Input (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) && (bittt_node_rmpppmmmmppmmmEnd.check .bittt bittt_node_rmpppmmmmppmmmEndInput (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))) = true
  rw [bittt_node_rmpppmmmmppmmmStage0_checked, bittt_node_rmpppmmmmppmmmStage1_checked, bittt_node_rmpppmmmmppmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
