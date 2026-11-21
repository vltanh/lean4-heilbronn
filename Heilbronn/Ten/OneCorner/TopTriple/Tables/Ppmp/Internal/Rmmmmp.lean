module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmmmp in the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmmmmpStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (44869645311) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-23270584663) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-16835285477) 100000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 4, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .capacity ⟨(0, 1, 4), [], 6, ((0, 4, 6), false)⟩ false ((mkRat (10940837993) 50000000000)),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (40867815951) 250000000000))),
    (.floor (0, 1, 3) false, ((mkRat (410373) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (99587) 250000))),
    (.floor (0, 3, 4) true, ((mkRat (189421607373) 200000000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (10940837993) 50000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15468474559) 15625000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (66521404349) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (59332811023) 62500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (60785937631) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (93999396997) 125000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (26360338397) 40000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (101789) 200000))),
    (.cap (1, 3, 8) true .box, ((mkRat (167978097987) 200000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (33609508979) 50000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (11500019431) 25000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (80752424081) 125000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (257743011129) 500000000000)))], #[⟨.relation (.fan (0, 3, 4) 6), [32, 17, 7], ⟨areaIndex (0, 3, 6), false, ((mkRat (803983) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [34, 22, 12], ⟨areaIndex (0, 3, 9), false, ((mkRat (30533) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [16, 6, 18, 4, 40], ⟨areaIndex (0, 3, 7), true, ((mkRat (71951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [19, 46, 20, 6, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (67537) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [47, 8, 25, 6, 35], ⟨areaIndex (3, 4, 8), true, ((mkRat (155221) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [47, 9, 26, 6, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (129313) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [6, 28, 47, 11, 46, 24, 35], ⟨areaIndex (3, 6, 9), true, ((mkRat (117241) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [13, 32, 31], ⟨areaIndex (0, 1, 3), false, ((mkRat (4649) 5000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [48, 6, 36], ⟨areaIndex (0, 3, 8), true, ((mkRat (252777) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [49, 6, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (39137) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [49, 22, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (315313) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [22, 50, 29], ⟨areaIndex (3, 6, 8), true, ((mkRat (303241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [36, 23, 10, 7, 46, 47, 20], ⟨areaIndex (3, 6, 7), true, ((mkRat (52249) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 2, false⟩, [37, 17, 15, 14, 0, 4, 5], ⟨areaIndex (0, 2, 6), true, ((mkRat (36509) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 3, 7, true⟩, [37, 17, 15, 14, 38, 41], ⟨areaIndex (3, 6, 7), false, ((mkRat (53777) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [43, 30, 27, 26, 6, 46, 52], ⟨areaIndex (0, 3, 9), true, ((mkRat (44257) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [43, 30, 27, 26, 17, 56, 55], ⟨areaIndex (3, 6, 9), true, ((mkRat (33251) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [22, 59, 12], ⟨areaIndex (0, 3, 8), true, ((mkRat (67507) 125000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [22, 60, 29], ⟨areaIndex (3, 6, 8), true, ((mkRat (79751) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [16, 6, 47, 4, 40], ⟨areaIndex (0, 3, 7), true, ((mkRat (149723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [54, 63, 20, 6, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (8907) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [64, 53, 26, 6, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (68221) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [65, 6, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (12809) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [65, 22, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (161221) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [36, 23, 10, 7, 63, 64, 20], ⟨areaIndex (3, 6, 7), true, ((mkRat (53069) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [43, 30, 27, 26, 6, 63, 61], ⟨areaIndex (0, 3, 9), true, ((mkRat (364001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [43, 30, 27, 26, 17, 68, 62], ⟨areaIndex (3, 6, 9), true, ((mkRat (8509) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [22, 69, 12], ⟨areaIndex (0, 3, 8), true, ((mkRat (550001) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [22, 70, 29], ⟨areaIndex (3, 6, 8), true, ((mkRat (10067) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [16, 6, 64, 4, 40], ⟨areaIndex (0, 3, 7), true, ((mkRat (4711) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [67, 73, 20, 6, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (71993) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [74, 66, 26, 6, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (34493) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [75, 6, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (64351) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [75, 22, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (80993) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [36, 23, 10, 7, 73, 74, 20], ⟨areaIndex (3, 6, 7), true, ((mkRat (106447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [43, 30, 27, 26, 6, 73, 71], ⟨areaIndex (0, 3, 9), true, ((mkRat (366453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [43, 30, 27, 26, 17, 78, 72], ⟨areaIndex (3, 6, 9), true, ((mkRat (68383) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [22, 79, 12], ⟨areaIndex (0, 3, 8), true, ((mkRat (552453) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [22, 80, 29], ⟨areaIndex (3, 6, 8), true, ((mkRat (161383) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [16, 6, 74, 4, 40], ⟨areaIndex (0, 3, 7), true, ((mkRat (37739) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [77, 83, 20, 6, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (72149) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [84, 76, 26, 6, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (69151) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [85, 6, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (64417) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [85, 22, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (162151) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [36, 23, 10, 7, 83, 84, 20], ⟨areaIndex (3, 6, 7), true, ((mkRat (106511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [43, 30, 27, 26, 6, 83, 81], ⟨areaIndex (0, 3, 9), true, ((mkRat (183513) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [43, 30, 27, 26, 17, 88, 82], ⟨areaIndex (3, 6, 9), true, ((mkRat (13689) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [22, 89, 12], ⟨areaIndex (0, 3, 8), true, ((mkRat (276513) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [22, 90, 29], ⟨areaIndex (3, 6, 8), true, ((mkRat (32289) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [16, 6, 84, 4, 40], ⟨areaIndex (0, 3, 7), true, ((mkRat (151) 1000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [87, 93, 20, 6, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (72183) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [94, 86, 26, 6, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (69187) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [95, 6, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (322157) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [95, 22, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (162187) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [36, 23, 10, 7, 93, 94, 20], ⟨areaIndex (3, 6, 7), true, ((mkRat (4261) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [43, 30, 27, 26, 6, 93, 91], ⟨areaIndex (0, 3, 9), true, ((mkRat (183579) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [43, 30, 27, 26, 17, 98, 92], ⟨areaIndex (3, 6, 9), true, ((mkRat (27383) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [22, 99, 12], ⟨areaIndex (0, 3, 8), true, ((mkRat (276579) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [22, 100, 29], ⟨areaIndex (3, 6, 8), true, ((mkRat (64583) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 8⟩), [102, 1, 14, 101, 39], ⟨areaIndex (0, 3, 6), true, ((mkRat (219027) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [16, 6, 94, 4, 40], ⟨areaIndex (0, 3, 7), true, ((mkRat (151009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [97, 104, 20, 6, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (7219) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [105, 96, 26, 6, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (138389) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [97, 6, 34], ⟨areaIndex (0, 4, 8), true, ((mkRat (322157) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [106, 6, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (80543) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [106, 22, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (324389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 7, true⟩, [32, 17, 7, 103, 104, 35], ⟨areaIndex (0, 6, 7), false, ((mkRat (38783) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [36, 23, 10, 7, 104, 105, 20], ⟨areaIndex (3, 6, 7), true, ((mkRat (3329) 31250))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [43, 30, 27, 26, 6, 104, 101], ⟨areaIndex (0, 3, 9), true, ((mkRat (367187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [43, 30, 27, 26, 17, 111, 102], ⟨areaIndex (3, 6, 9), true, ((mkRat (3423) 25000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [22, 112, 12], ⟨areaIndex (0, 3, 8), true, ((mkRat (553187) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [22, 113, 29], ⟨areaIndex (3, 6, 8), true, ((mkRat (8073) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 8⟩), [115, 1, 14, 114, 39], ⟨areaIndex (0, 3, 6), true, ((mkRat (219033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [16, 6, 105, 4, 33], ⟨areaIndex (2, 3, 4), true, ((mkRat (190743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [16, 6, 105, 4, 40], ⟨areaIndex (0, 3, 7), true, ((mkRat (151011) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [109, 118, 20, 6, 34], ⟨areaIndex (3, 4, 7), true, ((mkRat (2256) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [119, 108, 26, 6, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (17299) 125000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [4, 23, 117, 10, 5, 115, 32], ⟨areaIndex (2, 6, 8), true, ((mkRat (156591) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 30, 107, 21, 114, 26, 42], ⟨areaIndex (0, 7, 9), true, ((mkRat (262357) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [120, 6, 45], ⟨areaIndex (0, 4, 9), true, ((mkRat (12887) 40000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [122, 12, 30], ⟨areaIndex (0, 7, 8), true, ((mkRat (448357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [32, 17, 7, 116, 122, 21, 26], ⟨areaIndex (6, 7, 9), true, ((mkRat (108909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [43, 30, 27, 26, 6, 118, 114], ⟨areaIndex (0, 3, 9), true, ((mkRat (183597) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [43, 30, 27, 26, 17, 111, 115], ⟨areaIndex (3, 6, 9), true, ((mkRat (136921) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [22, 126, 12], ⟨areaIndex (0, 3, 8), true, ((mkRat (276597) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [22, 127, 29], ⟨areaIndex (3, 6, 8), true, ((mkRat (322921) 1000000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [30, 125, 29], ⟨areaIndex (6, 7, 8), true, ((mkRat (294909) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [119, 1, 13, 118, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (102409) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 8⟩), [129, 1, 14, 128, 39], ⟨areaIndex (0, 3, 6), true, ((mkRat (109517) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [119, 123, 26, 6, 35], ⟨areaIndex (3, 4, 9), true, ((mkRat (138393) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [130, 1, 124, 14, 10, 131, 39], ⟨areaIndex (0, 6, 7), true, ((mkRat (205079) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [133, 22, 27], ⟨areaIndex (3, 4, 8), true, ((mkRat (324393) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [135, 6, 34], ⟨areaIndex (0, 4, 8), true, ((mkRat (5034) 15625))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 51 (0, 1, 3) false, [((mkRat (4649) 5000), []), (-1, [0])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 16 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 20 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 13 (1, 3, 4) true, [((mkRat (721) 1000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 25 (4, 7, 8) true, [((mkRat (-279) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 57 (0, 2, 6) true, [((mkRat (-36509) 250000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 111 (3, 6, 7) false, [((mkRat (-3329) 31250), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 3 (0, 1, 6) false, [((mkRat (-93) 1000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 21 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 27 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 133 (3, 4, 9) false, [((mkRat (-1138393) 1000000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 134 (0, 6, 7) false, [((mkRat (-205079) 1000000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 14 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 121 (2, 6, 8) false, [((mkRat (-156591) 1000000), []), (-1, [1, 7]), (1, [1, 11]), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 129 (3, 6, 8) false, [((mkRat (-322921) 1000000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 7 (0, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.topCost, [((mkRat (6143) 20000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 4, 0), true, ((mkRat (3049) 10000), (mkRat (2641) 5000), (mkRat (1419) 2500)), ⟨.record 20, (mkRat (93) 1000)⟩, ⟨.record 25, (mkRat (279) 1000)⟩, ⟨.record 136, (mkRat (5034) 15625)⟩, ⟨.record 118, (mkRat (151011) 1000000)⟩, ⟨.record 41, (mkRat (11500019431) 25000000000)⟩, ⟨.record 6, (mkRat (189421607373) 200000000000)⟩, ⟨.record 35, (mkRat (60785937631) 62500000000)⟩⟩, false, ⟨.record 32, (mkRat (15468474559) 15625000000)⟩⟩, [((mkRat (-196196049) 100000000), []), ((mkRat (196196049) 100000000), [2, 3]), ((mkRat (-15468474559) 15625000000), [2, 8]), ((mkRat (-196196049) 100000000), [3, 9]), ((mkRat (196196049) 100000000), [8]), ((mkRat (15468474559) 15625000000), [9])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 6, 0), true, ((mkRat (3049) 10000), (mkRat (543) 1000), (mkRat (3049) 10000)), ⟨.record 20, (mkRat (93) 1000)⟩, ⟨.record 130, (mkRat (294909) 1000000)⟩, ⟨.record 10, (mkRat (93) 1000)⟩, ⟨.record 118, (mkRat (151011) 1000000)⟩, ⟨.record 58, (mkRat (53777) 125000)⟩, ⟨.record 132, (mkRat (109517) 500000)⟩, ⟨.record 110, (mkRat (38783) 50000)⟩⟩, false, ⟨.record 44, (mkRat (803983) 1000000)⟩⟩, [((mkRat (2076481) 1562500), [2, 6]), ((mkRat (-803983) 1000000), [2, 8]), ((mkRat (-2076481) 1562500), [6, 9]), ((mkRat (-2076481) 1562500), [7]), ((mkRat (2076481) 1562500), [7, 8]), ((mkRat (803983) 1000000), [9])]⟩,
    ⟨.endpoint 23 (4, 6, 8) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩],
    [⟨0, 1, true, ((mkRat (99601) 250000))⟩,
    ⟨0, 2, true, ((mkRat (104233) 1000000))⟩,
    ⟨1, 0, false, ((mkRat (4649) 5000))⟩,
    ⟨2, 0, true, ((mkRat (410441) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (100021) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (892141) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (285333) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (408623) 500000))⟩,
    ⟨5, 0, false, ((mkRat (901693) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (611001) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (122603) 250000))⟩,
    ⟨7, 7, true, ((mkRat (163691) 1000000))⟩,
    ⟨8, 6, false, ((mkRat (78979) 100000))⟩,
    ⟨9, 6, true, ((mkRat (103139) 1000000))⟩,
    ⟨10, 12, false, ((mkRat (163297) 200000))⟩,
    ⟨11, 13, false, ((mkRat (435167) 500000))⟩,
    ⟨12, 12, true, ((mkRat (384793) 1000000))⟩,
    ⟨12, 13, true, ((mkRat (220331) 500000))⟩,
    ⟨13, 7, true, ((mkRat (234507) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (327) 1250))⟩,
    ⟨15, 6, false, ((mkRat (727199) 1000000))⟩,
    ⟨16, 6, false, ((mkRat (303699) 500000))⟩,
    ⟨17, 6, true, ((mkRat (23833) 200000))⟩,
    ⟨18, 2, false, ((mkRat (230149) 1000000))⟩,
    ⟨18, 3, false, ((mkRat (226529) 1000000))⟩,
    ⟨19, 11, true, ((mkRat (5457) 8000))⟩,
    ⟨20, 8, true, ((mkRat (195899) 250000))⟩,
    ⟨21, 6, false, ((mkRat (302489) 500000))⟩,
    ⟨0, 1, true, ((mkRat (202043) 500000))⟩,
    ⟨0, 2, true, ((mkRat (104243) 1000000))⟩,
    ⟨2, 0, true, ((mkRat (410543) 1000000))⟩,
    ⟨2, 3, true, ((mkRat (103139) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (110823) 125000))⟩,
    ⟨4, 9, true, ((mkRat (286743) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (816481) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (14088) 15625))⟩,
    ⟨6, 9, false, ((mkRat (152221) 250000))⟩,
    ⟨6, 10, true, ((mkRat (247151) 500000))⟩,
    ⟨22, 7, false, ((mkRat (90021) 100000))⟩,
    ⟨10, 12, false, ((mkRat (815711) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (217407) 250000))⟩,
    ⟨12, 12, true, ((mkRat (38817) 100000))⟩,
    ⟨12, 13, true, ((mkRat (442613) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (159119) 500000))⟩,
    ⟨16, 6, false, ((mkRat (595657) 1000000))⟩,
    ⟨17, 6, true, ((mkRat (62911) 500000))⟩,
    ⟨18, 2, false, ((mkRat (227473) 1000000))⟩,
    ⟨19, 11, true, ((mkRat (684909) 1000000))⟩,
    ⟨20, 8, true, ((mkRat (196541) 250000))⟩,
    ⟨0, 1, true, ((mkRat (408839) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (1639) 15625))⟩,
    ⟨3, 1, false, ((mkRat (883701) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (361) 1250))⟩,
    ⟨4, 10, false, ((mkRat (50967) 62500))⟩,
    ⟨5, 0, false, ((mkRat (901441) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (60833) 100000))⟩,
    ⟨6, 10, true, ((mkRat (495433) 1000000))⟩,
    ⟨22, 7, false, ((mkRat (89597) 100000))⟩,
    ⟨10, 12, false, ((mkRat (815269) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (217361) 250000))⟩,
    ⟨12, 12, true, ((mkRat (194281) 500000))⟩,
    ⟨12, 13, true, ((mkRat (443573) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (160741) 500000))⟩,
    ⟨16, 6, false, ((mkRat (594587) 1000000))⟩,
    ⟨17, 6, true, ((mkRat (126157) 1000000))⟩,
    ⟨18, 3, false, ((mkRat (56489) 250000))⟩,
    ⟨19, 11, true, ((mkRat (171529) 250000))⟩,
    ⟨20, 8, true, ((mkRat (786601) 1000000))⟩],
    [((mkRat (410543) 1000000), (mkRat (901441) 1000000)), ((mkRat (408839) 1000000), (mkRat (883701) 1000000)), ((mkRat (1639) 15625), (mkRat (227473) 1000000)), ((mkRat (103139) 1000000), (mkRat (56489) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (126157) 1000000), (mkRat (594587) 1000000)), ((mkRat (160741) 500000), (mkRat (89597) 100000)), ((mkRat (786601) 1000000), 1), ((mkRat (361) 1250), (mkRat (60833) 100000)), ((mkRat (495433) 1000000), (mkRat (50967) 62500)), ((mkRat (171529) 250000), 1), ((mkRat (194281) 500000), (mkRat (815269) 1000000)), ((mkRat (443573) 1000000), (mkRat (217361) 250000))]⟩⟩

def ppmp_node_rmmmmpStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-186229511349) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-258121314763) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (1907319933) 25000000000)),
    .box (0, 4, 9) false ((mkRat (-12006619471) 62500000000)),
    .box (1, 2, 9) true ((mkRat (27176345813) 500000000000)),
    .box (2, 6, 7) false ((mkRat (17512819) 5000000000)),
    .box (2, 7, 9) true ((mkRat (39839269137) 500000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (410543) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (237150277703) 250000000000))),
    (.floor (0, 3, 8) true, ((mkRat (31288633609) 62500000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15455955179) 15625000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (14812985313) 15625000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (1212766821) 1250000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (186176670469) 250000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (52418973149) 62500000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (6606994961) 10000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (225755160337) 500000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (4981344669) 7812500000))),
    (.cap (4, 7, 8) true .box, ((mkRat (633264037) 1250000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [29, 20, 10], ⟨areaIndex (0, 3, 9), false, ((mkRat (47627) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 6, 8⟩), [17, 0, 12, 4, 32], ⟨areaIndex (0, 3, 6), true, ((mkRat (2401) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [13, 3, 15, 2, 33], ⟨areaIndex (0, 3, 7), true, ((mkRat (29323) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [16, 39, 18, 3, 29], ⟨areaIndex (3, 4, 7), true, ((mkRat (136203) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [40, 7, 24, 3, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (26019) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 27, 6, 19, 4, 24, 35], ⟨areaIndex (0, 7, 9), true, ((mkRat (31509) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [41, 3, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (39583) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 20, 25], ⟨areaIndex (3, 4, 8), true, ((mkRat (63219) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [28, 14, 5, 38, 42, 19, 24], ⟨areaIndex (6, 7, 9), true, ((mkRat (21591) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [13, 3, 40, 2, 33], ⟨areaIndex (0, 3, 7), true, ((mkRat (19087) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [44, 46, 18, 3, 29], ⟨areaIndex (3, 4, 7), true, ((mkRat (4499) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [47, 43, 24, 3, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (137917) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [3, 45, 47, 9, 46, 22, 30], ⟨areaIndex (3, 6, 9), true, ((mkRat (66993) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [48, 3, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (162243) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [48, 20, 25], ⟨areaIndex (3, 4, 8), true, ((mkRat (323917) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [20, 49, 26], ⟨areaIndex (3, 6, 8), true, ((mkRat (159993) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [31, 21, 8, 5, 46, 47, 18], ⟨areaIndex (3, 6, 7), true, ((mkRat (106819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [36, 27, 25, 24, 14, 53, 52], ⟨areaIndex (3, 6, 9), true, ((mkRat (27441) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [20, 54, 26], ⟨areaIndex (3, 6, 8), true, ((mkRat (64641) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [13, 3, 47, 2, 33], ⟨areaIndex (0, 3, 7), true, ((mkRat (153789) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [51, 56, 18, 3, 29], ⟨areaIndex (3, 4, 7), true, ((mkRat (145601) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [57, 50, 24, 3, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (17453) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [58, 3, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (326193) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [58, 20, 25], ⟨areaIndex (3, 4, 8), true, ((mkRat (40703) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [31, 21, 8, 5, 56, 57, 18], ⟨areaIndex (3, 6, 7), true, ((mkRat (2679) 25000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [36, 27, 25, 24, 14, 61, 55], ⟨areaIndex (3, 6, 9), true, ((mkRat (68929) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [20, 62, 26], ⟨areaIndex (3, 6, 8), true, ((mkRat (161929) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [13, 3, 57, 2, 33], ⟨areaIndex (0, 3, 7), true, ((mkRat (154019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [60, 64, 18, 3, 29], ⟨areaIndex (3, 4, 7), true, ((mkRat (145957) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [65, 59, 24, 3, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (7) 50))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [66, 3, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (326569) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [66, 20, 25], ⟨areaIndex (3, 4, 8), true, ((mkRat (163) 500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [31, 21, 8, 5, 64, 65, 18], ⟨areaIndex (3, 6, 7), true, ((mkRat (107233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [36, 27, 25, 24, 14, 69, 63], ⟨areaIndex (3, 6, 9), true, ((mkRat (17249) 125000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [20, 70, 26], ⟨areaIndex (3, 6, 8), true, ((mkRat (40499) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [13, 3, 65, 2, 33], ⟨areaIndex (0, 3, 7), true, ((mkRat (154069) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [68, 72, 18, 3, 29], ⟨areaIndex (3, 4, 7), true, ((mkRat (29207) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [73, 67, 24, 3, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (70041) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [74, 3, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (326651) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [74, 20, 25], ⟨areaIndex (3, 4, 8), true, ((mkRat (163041) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [31, 21, 8, 5, 72, 73, 18], ⟨areaIndex (3, 6, 7), true, ((mkRat (107249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [36, 27, 25, 24, 14, 77, 71], ⟨areaIndex (3, 6, 9), true, ((mkRat (138019) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [20, 78, 26], ⟨areaIndex (3, 6, 8), true, ((mkRat (324019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [13, 3, 73, 2, 33], ⟨areaIndex (0, 3, 7), true, ((mkRat (963) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [76, 80, 18, 3, 29], ⟨areaIndex (3, 4, 7), true, ((mkRat (36513) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [81, 75, 24, 3, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (140101) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [82, 3, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (32667) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [82, 20, 25], ⟨areaIndex (3, 4, 8), true, ((mkRat (326101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [31, 21, 8, 5, 80, 81, 18], ⟨areaIndex (3, 6, 7), true, ((mkRat (26813) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [36, 27, 25, 24, 14, 85, 79], ⟨areaIndex (3, 6, 9), true, ((mkRat (5521) 40000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [20, 86, 26], ⟨areaIndex (3, 6, 8), true, ((mkRat (12961) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [13, 3, 81, 2, 33], ⟨areaIndex (0, 3, 7), true, ((mkRat (154083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [84, 88, 18, 3, 29], ⟨areaIndex (3, 4, 7), true, ((mkRat (18257) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [89, 83, 24, 3, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (28021) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [90, 3, 37], ⟨areaIndex (0, 4, 9), true, ((mkRat (163337) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [90, 20, 25], ⟨areaIndex (3, 4, 8), true, ((mkRat (65221) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [31, 21, 8, 5, 88, 89, 18], ⟨areaIndex (3, 6, 7), true, ((mkRat (107253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [36, 27, 25, 24, 14, 93, 87], ⟨areaIndex (3, 6, 9), true, ((mkRat (69013) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [20, 94, 26], ⟨areaIndex (3, 6, 8), true, ((mkRat (162013) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [92, 88, 18, 3, 29], ⟨areaIndex (3, 4, 7), true, ((mkRat (146057) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [96, 91, 24, 3, 30], ⟨areaIndex (3, 4, 9), true, ((mkRat (70053) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [97, 20, 25], ⟨areaIndex (3, 4, 8), true, ((mkRat (163053) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [98, 3, 29], ⟨areaIndex (0, 4, 8), true, ((mkRat (81669) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 2 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 13 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 18 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 11 (1, 3, 4) true, [((mkRat (721) 1000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 23 (4, 7, 8) true, [((mkRat (-279) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 21 (4, 6, 8) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 19 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 25 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 97 (3, 4, 9) false, [((mkRat (-570053) 500000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 12 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 5 (0, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 95 (3, 6, 8) false, [((mkRat (-162013) 500000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.topCost, [((mkRat (6143) 20000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 4, 0), true, ((mkRat (3049) 10000), (mkRat (2641) 5000), (mkRat (1143) 2000)), ⟨.record 18, (mkRat (93) 1000)⟩, ⟨.record 23, (mkRat (279) 1000)⟩, ⟨.record 99, (mkRat (81669) 250000)⟩, ⟨.record 88, (mkRat (154083) 1000000)⟩, ⟨.record 34, (mkRat (225755160337) 500000000000)⟩, ⟨.record 3, (mkRat (237150277703) 250000000000)⟩, ⟨.record 30, (mkRat (1212766821) 1250000000)⟩⟩, false, ⟨.record 28, (mkRat (15455955179) 15625000000)⟩⟩, [((mkRat (-49322529) 25000000), []), ((mkRat (49322529) 25000000), [2, 3]), ((mkRat (-15455955179) 15625000000), [2, 8]), ((mkRat (-49322529) 25000000), [3, 9]), ((mkRat (49322529) 25000000), [8]), ((mkRat (15455955179) 15625000000), [9])]⟩],
    [⟨0, 2, true, ((mkRat (105239) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (6431) 15625))⟩,
    ⟨1, 3, true, ((mkRat (1612) 15625))⟩,
    ⟨2, 1, false, ((mkRat (88327) 100000))⟩,
    ⟨3, 9, true, ((mkRat (57911) 200000))⟩,
    ⟨3, 10, false, ((mkRat (815143) 1000000))⟩,
    ⟨4, 0, false, ((mkRat (900751) 1000000))⟩,
    ⟨5, 9, false, ((mkRat (608133) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (495879) 1000000))⟩,
    ⟨6, 7, false, ((mkRat (895323) 1000000))⟩,
    ⟨7, 12, false, ((mkRat (815071) 1000000))⟩,
    ⟨8, 13, false, ((mkRat (434689) 500000))⟩,
    ⟨9, 12, true, ((mkRat (390677) 1000000))⟩,
    ⟨9, 13, true, ((mkRat (111491) 250000))⟩,
    ⟨10, 7, true, ((mkRat (64487) 200000))⟩,
    ⟨11, 6, true, ((mkRat (15783) 125000))⟩,
    ⟨12, 6, false, ((mkRat (592991) 1000000))⟩,
    ⟨13, 2, false, ((mkRat (28431) 125000))⟩,
    ⟨13, 3, false, ((mkRat (11283) 50000))⟩,
    ⟨14, 11, true, ((mkRat (343331) 500000))⟩,
    ⟨15, 8, true, ((mkRat (98573) 125000))⟩,
    ⟨0, 1, true, ((mkRat (102221) 250000))⟩,
    ⟨0, 2, true, ((mkRat (10529) 100000))⟩,
    ⟨1, 0, true, ((mkRat (103031) 250000))⟩,
    ⟨1, 3, true, ((mkRat (103247) 1000000))⟩,
    ⟨2, 1, false, ((mkRat (882019) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (289769) 1000000))⟩,
    ⟨3, 10, false, ((mkRat (203763) 250000))⟩,
    ⟨4, 0, false, ((mkRat (56277) 62500))⟩,
    ⟨5, 9, false, ((mkRat (608039) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (124019) 250000))⟩,
    ⟨6, 7, false, ((mkRat (895053) 1000000))⟩,
    ⟨7, 12, false, ((mkRat (407509) 500000))⟩,
    ⟨8, 13, false, ((mkRat (869347) 1000000))⟩,
    ⟨9, 12, true, ((mkRat (48849) 125000))⟩,
    ⟨9, 13, true, ((mkRat (446087) 1000000))⟩,
    ⟨10, 7, true, ((mkRat (161587) 500000))⟩,
    ⟨11, 6, true, ((mkRat (63183) 500000))⟩,
    ⟨12, 6, false, ((mkRat (148201) 250000))⟩,
    ⟨13, 2, false, ((mkRat (11369) 50000))⟩,
    ⟨13, 3, false, ((mkRat (14101) 62500))⟩,
    ⟨14, 11, true, ((mkRat (85853) 125000))⟩,
    ⟨15, 8, true, ((mkRat (788681) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (204503) 500000))⟩,
    ⟨0, 2, true, ((mkRat (105439) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (103051) 250000))⟩,
    ⟨1, 3, true, ((mkRat (103283) 1000000))⟩,
    ⟨2, 1, false, ((mkRat (176383) 200000))⟩,
    ⟨3, 9, true, ((mkRat (28999) 100000))⟩,
    ⟨3, 10, false, ((mkRat (814963) 1000000))⟩,
    ⟨4, 0, false, ((mkRat (112543) 125000))⟩,
    ⟨5, 9, false, ((mkRat (60797) 100000))⟩,
    ⟨5, 10, true, ((mkRat (99247) 200000))⟩,
    ⟨6, 7, false, ((mkRat (44747) 50000))⟩,
    ⟨7, 12, false, ((mkRat (814937) 1000000))⟩,
    ⟨8, 13, false, ((mkRat (217331) 250000))⟩,
    ⟨9, 12, true, ((mkRat (390893) 1000000))⟩,
    ⟨9, 13, true, ((mkRat (4463) 10000))⟩,
    ⟨10, 7, true, ((mkRat (40419) 125000))⟩,
    ⟨11, 6, true, ((mkRat (31599) 250000))⟩,
    ⟨12, 6, false, ((mkRat (148177) 250000))⟩,
    ⟨13, 2, false, ((mkRat (227349) 1000000))⟩,
    ⟨13, 3, false, ((mkRat (225487) 1000000))⟩,
    ⟨14, 11, true, ((mkRat (687049) 1000000))⟩,
    ⟨15, 8, true, ((mkRat (31551) 40000))⟩],
    [((mkRat (103051) 250000), (mkRat (112543) 125000)), ((mkRat (204503) 500000), (mkRat (176383) 200000)), ((mkRat (105439) 1000000), (mkRat (227349) 1000000)), ((mkRat (103283) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (31551) 40000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (99247) 200000), (mkRat (814963) 1000000)), ((mkRat (687049) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]⟩⟩

def ppmp_node_rmmmmpStage0Input : Box := [((mkRat (410373) 1000000), (mkRat (241429) 250000)), ((mkRat (99587) 250000), (mkRat (892231) 1000000)), ((mkRat (13021) 125000), (mkRat (233431) 1000000)), ((mkRat (12021) 125000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]

def ppmp_node_rmmmmpStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))

def ppmp_node_rmmmmpStage0SignData1 : List SignStep := (ppmp_node_rmmmmpStage0.signs.drop 0).take 8
def ppmp_node_rmmmmpStage0Facts1 : List SFact := ppmp_node_rmmmmpStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmpStage0Facts0
theorem ppmp_node_rmmmmpStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rmmmmpStage0Input ppmp_node_rmmmmpStage0Facts0 ppmp_node_rmmmmpStage0SignData1 = some ppmp_node_rmmmmpStage0Facts1 := by
  decide +kernel

def ppmp_node_rmmmmpStage0SignData2 : List SignStep := (ppmp_node_rmmmmpStage0.signs.drop 8).take 8
def ppmp_node_rmmmmpStage0Facts2 : List SFact := ppmp_node_rmmmmpStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmpStage0Facts1
theorem ppmp_node_rmmmmpStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rmmmmpStage0Input ppmp_node_rmmmmpStage0Facts1 ppmp_node_rmmmmpStage0SignData2 = some ppmp_node_rmmmmpStage0Facts2 := by
  decide +kernel

def ppmp_node_rmmmmpStage0SignData3 : List SignStep := (ppmp_node_rmmmmpStage0.signs.drop 16).take 4
def ppmp_node_rmmmmpStage0Facts3 : List SFact := ppmp_node_rmmmmpStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmpStage0Facts2
theorem ppmp_node_rmmmmpStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rmmmmpStage0Input ppmp_node_rmmmmpStage0Facts2 ppmp_node_rmmmmpStage0SignData3 = some ppmp_node_rmmmmpStage0Facts3 := by
  decide +kernel

theorem ppmp_node_rmmmmpStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rmmmmpStage0Input ppmp_node_rmmmmpStage0Facts0 ppmp_node_rmmmmpStage0.signs = some ppmp_node_rmmmmpStage0Facts3 := by
  let chunks := ppmp_node_rmmmmpStage0SignData1 ++ (ppmp_node_rmmmmpStage0SignData2 ++ (ppmp_node_rmmmmpStage0SignData3))
  have hSteps : chunks = ppmp_node_rmmmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmmmmpStage0Input ppmp_node_rmmmmpStage0Facts0 steps = some ppmp_node_rmmmmpStage0Facts3)
    hSteps (replaySigns_compose ppmp_node_rmmmmpStage0Signs1_checked (replaySigns_compose ppmp_node_rmmmmpStage0Signs2_checked (ppmp_node_rmmmmpStage0Signs3_checked)))

theorem ppmp_node_rmmmmpStage0Seeds0_checked :
    (listSlice ppmp_node_rmmmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpStage0Input ppmp_node_rmmmmpStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage0Seeds1_checked :
    (listSlice ppmp_node_rmmmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpStage0Input ppmp_node_rmmmmpStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage0Seeds2_checked :
    (listSlice ppmp_node_rmmmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpStage0Input ppmp_node_rmmmmpStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage0Seeds3_checked :
    (listSlice ppmp_node_rmmmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpStage0Input ppmp_node_rmmmmpStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage0Seeds4_checked :
    (listSlice ppmp_node_rmmmmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpStage0Input ppmp_node_rmmmmpStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage0Seeds5_checked :
    (listSlice ppmp_node_rmmmmpStage0.area.seeds (40,4)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpStage0Input ppmp_node_rmmmmpStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage0Seeds_checked : ppmp_node_rmmmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpStage0Input ppmp_node_rmmmmpStage0Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmpStage0Seeds0_checked, ppmp_node_rmmmmpStage0Seeds1_checked, ppmp_node_rmmmmpStage0Seeds2_checked, ppmp_node_rmmmmpStage0Seeds3_checked, ppmp_node_rmmmmpStage0Seeds4_checked, ppmp_node_rmmmmpStage0Seeds5_checked]

def ppmp_node_rmmmmpStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (40867815951) 250000000000))⟩,
    ⟨13, true, ((mkRat (410373) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (99587) 250000))⟩,
    ⟨34, true, ((mkRat (189421607373) 200000000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (10940837993) 50000000000))⟩,
    ⟨34, false, ((mkRat (15468474559) 15625000000))⟩,
    ⟨37, false, ((mkRat (66521404349) 125000000000))⟩,
    ⟨38, false, ((mkRat (59332811023) 62500000000))⟩,
    ⟨47, false, ((mkRat (60785937631) 62500000000))⟩,
    ⟨48, false, ((mkRat (93999396997) 125000000000))⟩,
    ⟨134, false, ((mkRat (26360338397) 40000000000))⟩,
    ⟨137, false, ((mkRat (101789) 200000))⟩,
    ⟨138, false, ((mkRat (167978097987) 200000000000))⟩,
    ⟨234, false, ((mkRat (33609508979) 50000000000))⟩,
    ⟨347, false, ((mkRat (11500019431) 25000000000))⟩,
    ⟨348, false, ((mkRat (80752424081) 125000000000))⟩,
    ⟨478, false, ((mkRat (257743011129) 500000000000))⟩,
    ⟨36, false, ((mkRat (803983) 1000000))⟩,
    ⟨39, false, ((mkRat (30533) 40000))⟩,
    ⟨37, true, ((mkRat (71951) 500000))⟩,
    ⟨347, true, ((mkRat (67537) 500000))⟩,
    ⟨348, true, ((mkRat (155221) 500000))⟩,
    ⟨349, true, ((mkRat (129313) 1000000))⟩,
    ⟨369, true, ((mkRat (117241) 1000000))⟩,
    ⟨13, false, ((mkRat (4649) 5000))⟩,
    ⟨38, true, ((mkRat (252777) 500000))⟩,
    ⟨49, true, ((mkRat (39137) 125000))⟩,
    ⟨348, true, ((mkRat (315313) 1000000))⟩,
    ⟨368, true, ((mkRat (303241) 1000000))⟩,
    ⟨367, true, ((mkRat (52249) 500000))⟩,
    ⟨26, true, ((mkRat (36509) 250000))⟩,
    ⟨367, false, ((mkRat (53777) 125000))⟩,
    ⟨39, true, ((mkRat (44257) 125000))⟩,
    ⟨369, true, ((mkRat (33251) 250000))⟩,
    ⟨38, true, ((mkRat (67507) 125000))⟩,
    ⟨368, true, ((mkRat (79751) 250000))⟩,
    ⟨37, true, ((mkRat (149723) 1000000))⟩,
    ⟨347, true, ((mkRat (8907) 62500))⟩,
    ⟨349, true, ((mkRat (68221) 500000))⟩,
    ⟨49, true, ((mkRat (12809) 40000))⟩,
    ⟨348, true, ((mkRat (161221) 500000))⟩,
    ⟨367, true, ((mkRat (53069) 500000))⟩,
    ⟨39, true, ((mkRat (364001) 1000000))⟩,
    ⟨369, true, ((mkRat (8509) 62500))⟩,
    ⟨38, true, ((mkRat (550001) 1000000))⟩,
    ⟨368, true, ((mkRat (10067) 31250))⟩,
    ⟨37, true, ((mkRat (4711) 31250))⟩,
    ⟨347, true, ((mkRat (71993) 500000))⟩,
    ⟨349, true, ((mkRat (34493) 250000))⟩,
    ⟨49, true, ((mkRat (64351) 200000))⟩,
    ⟨348, true, ((mkRat (80993) 250000))⟩,
    ⟨367, true, ((mkRat (106447) 1000000))⟩,
    ⟨39, true, ((mkRat (366453) 1000000))⟩,
    ⟨369, true, ((mkRat (68383) 500000))⟩,
    ⟨38, true, ((mkRat (552453) 1000000))⟩,
    ⟨368, true, ((mkRat (161383) 500000))⟩,
    ⟨37, true, ((mkRat (37739) 250000))⟩,
    ⟨347, true, ((mkRat (72149) 500000))⟩,
    ⟨349, true, ((mkRat (69151) 500000))⟩,
    ⟨49, true, ((mkRat (64417) 200000))⟩,
    ⟨348, true, ((mkRat (162151) 500000))⟩,
    ⟨367, true, ((mkRat (106511) 1000000))⟩,
    ⟨39, true, ((mkRat (183513) 500000))⟩,
    ⟨369, true, ((mkRat (13689) 100000))⟩,
    ⟨38, true, ((mkRat (276513) 500000))⟩,
    ⟨368, true, ((mkRat (32289) 100000))⟩,
    ⟨37, true, ((mkRat (151) 1000))⟩,
    ⟨347, true, ((mkRat (72183) 500000))⟩,
    ⟨349, true, ((mkRat (69187) 500000))⟩,
    ⟨49, true, ((mkRat (322157) 1000000))⟩,
    ⟨348, true, ((mkRat (162187) 500000))⟩,
    ⟨367, true, ((mkRat (4261) 40000))⟩,
    ⟨39, true, ((mkRat (183579) 500000))⟩,
    ⟨369, true, ((mkRat (27383) 200000))⟩,
    ⟨38, true, ((mkRat (276579) 500000))⟩,
    ⟨368, true, ((mkRat (64583) 200000))⟩,
    ⟨36, true, ((mkRat (219027) 1000000))⟩,
    ⟨37, true, ((mkRat (151009) 1000000))⟩,
    ⟨347, true, ((mkRat (7219) 50000))⟩,
    ⟨349, true, ((mkRat (138389) 1000000))⟩,
    ⟨48, true, ((mkRat (322157) 1000000))⟩,
    ⟨49, true, ((mkRat (80543) 250000))⟩,
    ⟨348, true, ((mkRat (324389) 1000000))⟩,
    ⟨67, false, ((mkRat (38783) 50000))⟩,
    ⟨367, true, ((mkRat (3329) 31250))⟩,
    ⟨39, true, ((mkRat (367187) 1000000))⟩,
    ⟨369, true, ((mkRat (3423) 25000))⟩,
    ⟨38, true, ((mkRat (553187) 1000000))⟩,
    ⟨368, true, ((mkRat (8073) 25000))⟩,
    ⟨36, true, ((mkRat (219033) 1000000))⟩,
    ⟨234, true, ((mkRat (190743) 1000000))⟩,
    ⟨37, true, ((mkRat (151011) 1000000))⟩,
    ⟨347, true, ((mkRat (2256) 15625))⟩,
    ⟨349, true, ((mkRat (17299) 125000))⟩,
    ⟨268, true, ((mkRat (156591) 1000000))⟩,
    ⟨79, true, ((mkRat (262357) 1000000))⟩,
    ⟨49, true, ((mkRat (12887) 40000))⟩,
    ⟨78, true, ((mkRat (448357) 1000000))⟩,
    ⟨679, true, ((mkRat (108909) 1000000))⟩,
    ⟨39, true, ((mkRat (183597) 500000))⟩,
    ⟨369, true, ((mkRat (136921) 1000000))⟩,
    ⟨38, true, ((mkRat (276597) 500000))⟩,
    ⟨368, true, ((mkRat (322921) 1000000))⟩,
    ⟨678, true, ((mkRat (294909) 1000000))⟩,
    ⟨137, true, ((mkRat (102409) 1000000))⟩,
    ⟨36, true, ((mkRat (109517) 500000))⟩,
    ⟨349, true, ((mkRat (138393) 1000000))⟩,
    ⟨67, true, ((mkRat (205079) 1000000))⟩,
    ⟨348, true, ((mkRat (324393) 1000000))⟩,
    ⟨48, true, ((mkRat (5034) 15625))⟩]
theorem ppmp_node_rmmmmpStage0Records_eq : ppmp_node_rmmmmpStage0Records = ppmp_node_rmmmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmmmmpStage0Area0_checked :
    ppmp_node_rmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmmmmpStage0Input ppmp_node_rmmmmpStage0Facts3 ppmp_node_rmmmmpStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage0Area1_checked :
    ppmp_node_rmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmmmmpStage0Input ppmp_node_rmmmmpStage0Facts3 ppmp_node_rmmmmpStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage0Area2_checked :
    ppmp_node_rmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmmmmpStage0Input ppmp_node_rmmmmpStage0Facts3 ppmp_node_rmmmmpStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage0Area3_checked :
    ppmp_node_rmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmmmmpStage0Input ppmp_node_rmmmmpStage0Facts3 ppmp_node_rmmmmpStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage0Area4_checked :
    ppmp_node_rmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmmmmpStage0Input ppmp_node_rmmmmpStage0Facts3 ppmp_node_rmmmmpStage0Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage0Area5_checked :
    ppmp_node_rmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmmmmpStage0Input ppmp_node_rmmmmpStage0Facts3 ppmp_node_rmmmmpStage0Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage0Area6_checked :
    ppmp_node_rmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmmmmpStage0Input ppmp_node_rmmmmpStage0Facts3 ppmp_node_rmmmmpStage0Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage0Area7_checked :
    ppmp_node_rmmmmpStage0.area.checkSlice .ppmp ppmp_node_rmmmmpStage0Input ppmp_node_rmmmmpStage0Facts3 ppmp_node_rmmmmpStage0Records (84,9) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage0Area_checked :
    ppmp_node_rmmmmpStage0.area.check .ppmp ppmp_node_rmmmmpStage0Input ppmp_node_rmmmmpStage0Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmmmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 9)] ppmp_node_rmmmmpStage0Records_eq (by decide +kernel) ppmp_node_rmmmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmpStage0Area0_checked, ppmp_node_rmmmmpStage0Area1_checked, ppmp_node_rmmmmpStage0Area2_checked, ppmp_node_rmmmmpStage0Area3_checked, ppmp_node_rmmmmpStage0Area4_checked, ppmp_node_rmmmmpStage0Area5_checked, ppmp_node_rmmmmpStage0Area6_checked, ppmp_node_rmmmmpStage0Area7_checked]

theorem ppmp_node_rmmmmpStage0Factors0_checked :
    (listSlice ppmp_node_rmmmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmpStage0Input ppmp_node_rmmmmpStage0Facts3 ppmp_node_rmmmmpStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage0Factors1_checked :
    (listSlice ppmp_node_rmmmmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmpStage0Input ppmp_node_rmmmmpStage0Facts3 ppmp_node_rmmmmpStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage0Factors2_checked :
    (listSlice ppmp_node_rmmmmpStage0.coordinate.factors (16,7)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmpStage0Input ppmp_node_rmmmmpStage0Facts3 ppmp_node_rmmmmpStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage0Factors_checked : ppmp_node_rmmmmpStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmmmmpStage0Input ppmp_node_rmmmmpStage0Facts3 ppmp_node_rmmmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmpStage0Factors0_checked, ppmp_node_rmmmmpStage0Factors1_checked, ppmp_node_rmmmmpStage0Factors2_checked]

def ppmp_node_rmmmmpStage0CutData1 : List Cut := (ppmp_node_rmmmmpStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rmmmmpStage0CutBox1 : Box := [((mkRat (410441) 1000000), (mkRat (4649) 5000)), ((mkRat (99601) 250000), (mkRat (892231) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (100021) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (142589) 500000), (mkRat (613113) 1000000)), ((mkRat (243237) 500000), (mkRat (817307) 1000000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rmmmmpStage0Cut1_checked : fastRefineBox (ppmp_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage0Input ppmp_node_rmmmmpStage0CutData1 = some ppmp_node_rmmmmpStage0CutBox1 := by
  decide +kernel

def ppmp_node_rmmmmpStage0CutData2 : List Cut := (ppmp_node_rmmmmpStage0.coordinate.updates.drop 5).take 5
def ppmp_node_rmmmmpStage0CutBox2 : Box := [((mkRat (410441) 1000000), (mkRat (901693) 1000000)), ((mkRat (99601) 250000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (100021) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103023) 1000000), (mkRat (415481) 500000)), ((mkRat (104233) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (285333) 1000000), (mkRat (611001) 1000000)), ((mkRat (243237) 500000), (mkRat (408623) 500000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (81727) 100000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rmmmmpStage0Cut2_checked : fastRefineBox (ppmp_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage0CutBox1 ppmp_node_rmmmmpStage0CutData2 = some ppmp_node_rmmmmpStage0CutBox2 := by
  decide +kernel

def ppmp_node_rmmmmpStage0CutData3 : List Cut := (ppmp_node_rmmmmpStage0.coordinate.updates.drop 10).take 5
def ppmp_node_rmmmmpStage0CutBox3 : Box := [((mkRat (410441) 1000000), (mkRat (901693) 1000000)), ((mkRat (99601) 250000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (100021) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103139) 1000000), (mkRat (78979) 100000)), ((mkRat (163691) 1000000), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (285333) 1000000), (mkRat (611001) 1000000)), ((mkRat (122603) 250000), (mkRat (408623) 500000)), ((mkRat (679143) 1000000), 1), ((mkRat (365717) 1000000), (mkRat (163297) 200000)), ((mkRat (211741) 500000), (mkRat (435519) 500000))]
theorem ppmp_node_rmmmmpStage0Cut3_checked : fastRefineBox (ppmp_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage0CutBox2 ppmp_node_rmmmmpStage0CutData3 = some ppmp_node_rmmmmpStage0CutBox3 := by
  decide +kernel

def ppmp_node_rmmmmpStage0CutData4 : List Cut := (ppmp_node_rmmmmpStage0.coordinate.updates.drop 15).take 5
def ppmp_node_rmmmmpStage0CutBox4 : Box := [((mkRat (410441) 1000000), (mkRat (901693) 1000000)), ((mkRat (99601) 250000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (233431) 1000000)), ((mkRat (100021) 1000000), (mkRat (45317) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103139) 1000000), (mkRat (78979) 100000)), ((mkRat (327) 1250), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (285333) 1000000), (mkRat (611001) 1000000)), ((mkRat (122603) 250000), (mkRat (408623) 500000)), ((mkRat (679143) 1000000), 1), ((mkRat (384793) 1000000), (mkRat (163297) 200000)), ((mkRat (220331) 500000), (mkRat (435167) 500000))]
theorem ppmp_node_rmmmmpStage0Cut4_checked : fastRefineBox (ppmp_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage0CutBox3 ppmp_node_rmmmmpStage0CutData4 = some ppmp_node_rmmmmpStage0CutBox4 := by
  decide +kernel

def ppmp_node_rmmmmpStage0CutData5 : List Cut := (ppmp_node_rmmmmpStage0.coordinate.updates.drop 20).take 5
def ppmp_node_rmmmmpStage0CutBox5 : Box := [((mkRat (410441) 1000000), (mkRat (901693) 1000000)), ((mkRat (99601) 250000), (mkRat (892141) 1000000)), ((mkRat (104233) 1000000), (mkRat (230149) 1000000)), ((mkRat (100021) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (23833) 200000), (mkRat (303699) 500000)), ((mkRat (327) 1250), (mkRat (907) 1000)), ((mkRat (777031) 1000000), 1), ((mkRat (285333) 1000000), (mkRat (611001) 1000000)), ((mkRat (122603) 250000), (mkRat (408623) 500000)), ((mkRat (679143) 1000000), 1), ((mkRat (384793) 1000000), (mkRat (163297) 200000)), ((mkRat (220331) 500000), (mkRat (435167) 500000))]
theorem ppmp_node_rmmmmpStage0Cut5_checked : fastRefineBox (ppmp_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage0CutBox4 ppmp_node_rmmmmpStage0CutData5 = some ppmp_node_rmmmmpStage0CutBox5 := by
  decide +kernel

def ppmp_node_rmmmmpStage0CutData6 : List Cut := (ppmp_node_rmmmmpStage0.coordinate.updates.drop 25).take 5
def ppmp_node_rmmmmpStage0CutBox6 : Box := [((mkRat (410441) 1000000), (mkRat (901693) 1000000)), ((mkRat (202043) 500000), (mkRat (892141) 1000000)), ((mkRat (104243) 1000000), (mkRat (230149) 1000000)), ((mkRat (100021) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (23833) 200000), (mkRat (302489) 500000)), ((mkRat (327) 1250), (mkRat (907) 1000)), ((mkRat (195899) 250000), 1), ((mkRat (285333) 1000000), (mkRat (611001) 1000000)), ((mkRat (122603) 250000), (mkRat (408623) 500000)), ((mkRat (5457) 8000), 1), ((mkRat (384793) 1000000), (mkRat (163297) 200000)), ((mkRat (220331) 500000), (mkRat (435167) 500000))]
theorem ppmp_node_rmmmmpStage0Cut6_checked : fastRefineBox (ppmp_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage0CutBox5 ppmp_node_rmmmmpStage0CutData6 = some ppmp_node_rmmmmpStage0CutBox6 := by
  decide +kernel

def ppmp_node_rmmmmpStage0CutData7 : List Cut := (ppmp_node_rmmmmpStage0.coordinate.updates.drop 30).take 5
def ppmp_node_rmmmmpStage0CutBox7 : Box := [((mkRat (410543) 1000000), (mkRat (901693) 1000000)), ((mkRat (202043) 500000), (mkRat (110823) 125000)), ((mkRat (104243) 1000000), (mkRat (230149) 1000000)), ((mkRat (103139) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (23833) 200000), (mkRat (302489) 500000)), ((mkRat (327) 1250), (mkRat (907) 1000)), ((mkRat (195899) 250000), 1), ((mkRat (286743) 1000000), (mkRat (611001) 1000000)), ((mkRat (122603) 250000), (mkRat (816481) 1000000)), ((mkRat (5457) 8000), 1), ((mkRat (384793) 1000000), (mkRat (163297) 200000)), ((mkRat (220331) 500000), (mkRat (435167) 500000))]
theorem ppmp_node_rmmmmpStage0Cut7_checked : fastRefineBox (ppmp_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage0CutBox6 ppmp_node_rmmmmpStage0CutData7 = some ppmp_node_rmmmmpStage0CutBox7 := by
  decide +kernel

def ppmp_node_rmmmmpStage0CutData8 : List Cut := (ppmp_node_rmmmmpStage0.coordinate.updates.drop 35).take 5
def ppmp_node_rmmmmpStage0CutBox8 : Box := [((mkRat (410543) 1000000), (mkRat (14088) 15625)), ((mkRat (202043) 500000), (mkRat (110823) 125000)), ((mkRat (104243) 1000000), (mkRat (230149) 1000000)), ((mkRat (103139) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (23833) 200000), (mkRat (302489) 500000)), ((mkRat (327) 1250), (mkRat (90021) 100000)), ((mkRat (195899) 250000), 1), ((mkRat (286743) 1000000), (mkRat (152221) 250000)), ((mkRat (247151) 500000), (mkRat (816481) 1000000)), ((mkRat (5457) 8000), 1), ((mkRat (384793) 1000000), (mkRat (815711) 1000000)), ((mkRat (220331) 500000), (mkRat (435167) 500000))]
theorem ppmp_node_rmmmmpStage0Cut8_checked : fastRefineBox (ppmp_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage0CutBox7 ppmp_node_rmmmmpStage0CutData8 = some ppmp_node_rmmmmpStage0CutBox8 := by
  decide +kernel

def ppmp_node_rmmmmpStage0CutData9 : List Cut := (ppmp_node_rmmmmpStage0.coordinate.updates.drop 40).take 5
def ppmp_node_rmmmmpStage0CutBox9 : Box := [((mkRat (410543) 1000000), (mkRat (14088) 15625)), ((mkRat (202043) 500000), (mkRat (110823) 125000)), ((mkRat (104243) 1000000), (mkRat (230149) 1000000)), ((mkRat (103139) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (23833) 200000), (mkRat (595657) 1000000)), ((mkRat (159119) 500000), (mkRat (90021) 100000)), ((mkRat (195899) 250000), 1), ((mkRat (286743) 1000000), (mkRat (152221) 250000)), ((mkRat (247151) 500000), (mkRat (816481) 1000000)), ((mkRat (5457) 8000), 1), ((mkRat (38817) 100000), (mkRat (815711) 1000000)), ((mkRat (442613) 1000000), (mkRat (217407) 250000))]
theorem ppmp_node_rmmmmpStage0Cut9_checked : fastRefineBox (ppmp_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage0CutBox8 ppmp_node_rmmmmpStage0CutData9 = some ppmp_node_rmmmmpStage0CutBox9 := by
  decide +kernel

def ppmp_node_rmmmmpStage0CutData10 : List Cut := (ppmp_node_rmmmmpStage0.coordinate.updates.drop 45).take 5
def ppmp_node_rmmmmpStage0CutBox10 : Box := [((mkRat (410543) 1000000), (mkRat (14088) 15625)), ((mkRat (408839) 1000000), (mkRat (110823) 125000)), ((mkRat (104243) 1000000), (mkRat (227473) 1000000)), ((mkRat (103139) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (62911) 500000), (mkRat (595657) 1000000)), ((mkRat (159119) 500000), (mkRat (90021) 100000)), ((mkRat (196541) 250000), 1), ((mkRat (286743) 1000000), (mkRat (152221) 250000)), ((mkRat (247151) 500000), (mkRat (816481) 1000000)), ((mkRat (684909) 1000000), 1), ((mkRat (38817) 100000), (mkRat (815711) 1000000)), ((mkRat (442613) 1000000), (mkRat (217407) 250000))]
theorem ppmp_node_rmmmmpStage0Cut10_checked : fastRefineBox (ppmp_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage0CutBox9 ppmp_node_rmmmmpStage0CutData10 = some ppmp_node_rmmmmpStage0CutBox10 := by
  decide +kernel

def ppmp_node_rmmmmpStage0CutData11 : List Cut := (ppmp_node_rmmmmpStage0.coordinate.updates.drop 50).take 5
def ppmp_node_rmmmmpStage0CutBox11 : Box := [((mkRat (410543) 1000000), (mkRat (901441) 1000000)), ((mkRat (408839) 1000000), (mkRat (883701) 1000000)), ((mkRat (1639) 15625), (mkRat (227473) 1000000)), ((mkRat (103139) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (62911) 500000), (mkRat (595657) 1000000)), ((mkRat (159119) 500000), (mkRat (90021) 100000)), ((mkRat (196541) 250000), 1), ((mkRat (361) 1250), (mkRat (152221) 250000)), ((mkRat (247151) 500000), (mkRat (50967) 62500)), ((mkRat (684909) 1000000), 1), ((mkRat (38817) 100000), (mkRat (815711) 1000000)), ((mkRat (442613) 1000000), (mkRat (217407) 250000))]
theorem ppmp_node_rmmmmpStage0Cut11_checked : fastRefineBox (ppmp_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage0CutBox10 ppmp_node_rmmmmpStage0CutData11 = some ppmp_node_rmmmmpStage0CutBox11 := by
  decide +kernel

def ppmp_node_rmmmmpStage0CutData12 : List Cut := (ppmp_node_rmmmmpStage0.coordinate.updates.drop 55).take 5
def ppmp_node_rmmmmpStage0CutBox12 : Box := [((mkRat (410543) 1000000), (mkRat (901441) 1000000)), ((mkRat (408839) 1000000), (mkRat (883701) 1000000)), ((mkRat (1639) 15625), (mkRat (227473) 1000000)), ((mkRat (103139) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (62911) 500000), (mkRat (595657) 1000000)), ((mkRat (159119) 500000), (mkRat (89597) 100000)), ((mkRat (196541) 250000), 1), ((mkRat (361) 1250), (mkRat (60833) 100000)), ((mkRat (495433) 1000000), (mkRat (50967) 62500)), ((mkRat (684909) 1000000), 1), ((mkRat (38817) 100000), (mkRat (815269) 1000000)), ((mkRat (442613) 1000000), (mkRat (217361) 250000))]
theorem ppmp_node_rmmmmpStage0Cut12_checked : fastRefineBox (ppmp_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage0CutBox11 ppmp_node_rmmmmpStage0CutData12 = some ppmp_node_rmmmmpStage0CutBox12 := by
  decide +kernel

def ppmp_node_rmmmmpStage0CutData13 : List Cut := (ppmp_node_rmmmmpStage0.coordinate.updates.drop 60).take 5
def ppmp_node_rmmmmpStage0CutBox13 : Box := [((mkRat (410543) 1000000), (mkRat (901441) 1000000)), ((mkRat (408839) 1000000), (mkRat (883701) 1000000)), ((mkRat (1639) 15625), (mkRat (227473) 1000000)), ((mkRat (103139) 1000000), (mkRat (226529) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (126157) 1000000), (mkRat (594587) 1000000)), ((mkRat (160741) 500000), (mkRat (89597) 100000)), ((mkRat (196541) 250000), 1), ((mkRat (361) 1250), (mkRat (60833) 100000)), ((mkRat (495433) 1000000), (mkRat (50967) 62500)), ((mkRat (684909) 1000000), 1), ((mkRat (194281) 500000), (mkRat (815269) 1000000)), ((mkRat (443573) 1000000), (mkRat (217361) 250000))]
theorem ppmp_node_rmmmmpStage0Cut13_checked : fastRefineBox (ppmp_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage0CutBox12 ppmp_node_rmmmmpStage0CutData13 = some ppmp_node_rmmmmpStage0CutBox13 := by
  decide +kernel

def ppmp_node_rmmmmpStage0CutData14 : List Cut := (ppmp_node_rmmmmpStage0.coordinate.updates.drop 65).take 3
def ppmp_node_rmmmmpStage0CutBox14 : Box := [((mkRat (410543) 1000000), (mkRat (901441) 1000000)), ((mkRat (408839) 1000000), (mkRat (883701) 1000000)), ((mkRat (1639) 15625), (mkRat (227473) 1000000)), ((mkRat (103139) 1000000), (mkRat (56489) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (126157) 1000000), (mkRat (594587) 1000000)), ((mkRat (160741) 500000), (mkRat (89597) 100000)), ((mkRat (786601) 1000000), 1), ((mkRat (361) 1250), (mkRat (60833) 100000)), ((mkRat (495433) 1000000), (mkRat (50967) 62500)), ((mkRat (171529) 250000), 1), ((mkRat (194281) 500000), (mkRat (815269) 1000000)), ((mkRat (443573) 1000000), (mkRat (217361) 250000))]
theorem ppmp_node_rmmmmpStage0Cut14_checked : fastRefineBox (ppmp_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage0CutBox13 ppmp_node_rmmmmpStage0CutData14 = some ppmp_node_rmmmmpStage0CutBox14 := by
  decide +kernel

theorem ppmp_node_rmmmmpStage0Cuts_checked :
    fastRefineBox (ppmp_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage0Input ppmp_node_rmmmmpStage0.coordinate.updates = some ppmp_node_rmmmmpStage0.coordinate.final := by
  let chunks := ppmp_node_rmmmmpStage0CutData1 ++ (ppmp_node_rmmmmpStage0CutData2 ++ (ppmp_node_rmmmmpStage0CutData3 ++ (ppmp_node_rmmmmpStage0CutData4 ++ (ppmp_node_rmmmmpStage0CutData5 ++ (ppmp_node_rmmmmpStage0CutData6 ++ (ppmp_node_rmmmmpStage0CutData7 ++ (ppmp_node_rmmmmpStage0CutData8 ++ (ppmp_node_rmmmmpStage0CutData9 ++ (ppmp_node_rmmmmpStage0CutData10 ++ (ppmp_node_rmmmmpStage0CutData11 ++ (ppmp_node_rmmmmpStage0CutData12 ++ (ppmp_node_rmmmmpStage0CutData13 ++ (ppmp_node_rmmmmpStage0CutData14)))))))))))))
  have hUpdates : chunks = ppmp_node_rmmmmpStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmmmmpStage0CutBox14 = ppmp_node_rmmmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage0Input updates = some ppmp_node_rmmmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmmmmpStage0Cut1_checked (fastRefineBox_compose ppmp_node_rmmmmpStage0Cut2_checked (fastRefineBox_compose ppmp_node_rmmmmpStage0Cut3_checked (fastRefineBox_compose ppmp_node_rmmmmpStage0Cut4_checked (fastRefineBox_compose ppmp_node_rmmmmpStage0Cut5_checked (fastRefineBox_compose ppmp_node_rmmmmpStage0Cut6_checked (fastRefineBox_compose ppmp_node_rmmmmpStage0Cut7_checked (fastRefineBox_compose ppmp_node_rmmmmpStage0Cut8_checked (fastRefineBox_compose ppmp_node_rmmmmpStage0Cut9_checked (fastRefineBox_compose ppmp_node_rmmmmpStage0Cut10_checked (fastRefineBox_compose ppmp_node_rmmmmpStage0Cut11_checked (fastRefineBox_compose ppmp_node_rmmmmpStage0Cut12_checked (fastRefineBox_compose ppmp_node_rmmmmpStage0Cut13_checked (ppmp_node_rmmmmpStage0Cut14_checked)))))))))))))))

theorem ppmp_node_rmmmmpStage0Coordinate_checked :
    ppmp_node_rmmmmpStage0.coordinate.check .ppmp ppmp_node_rmmmmpStage0Input ppmp_node_rmmmmpStage0Facts3 ppmp_node_rmmmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmmmmpStage0Factors_checked ppmp_node_rmmmmpStage0Cuts_checked

theorem ppmp_node_rmmmmpStage0_checked : ppmp_node_rmmmmpStage0.check .ppmp ppmp_node_rmmmmpStage0Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmmmmpStage0Signs_checked ppmp_node_rmmmmpStage0Area_checked (ppmp_node_rmmmmpStage0Records_eq ▸ ppmp_node_rmmmmpStage0Coordinate_checked)

def ppmp_node_rmmmmpStage1Input : Box := [((mkRat (410543) 1000000), (mkRat (901441) 1000000)), ((mkRat (408839) 1000000), (mkRat (883701) 1000000)), ((mkRat (1639) 15625), (mkRat (227473) 1000000)), ((mkRat (103139) 1000000), (mkRat (56489) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (126157) 1000000), (mkRat (594587) 1000000)), ((mkRat (160741) 500000), (mkRat (89597) 100000)), ((mkRat (786601) 1000000), 1), ((mkRat (361) 1250), (mkRat (60833) 100000)), ((mkRat (495433) 1000000), (mkRat (50967) 62500)), ((mkRat (171529) 250000), 1), ((mkRat (194281) 500000), (mkRat (815269) 1000000)), ((mkRat (443573) 1000000), (mkRat (217361) 250000))]

def ppmp_node_rmmmmpStage1Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))

def ppmp_node_rmmmmpStage1SignData1 : List SignStep := (ppmp_node_rmmmmpStage1.signs.drop 0).take 8
def ppmp_node_rmmmmpStage1Facts1 : List SFact := ppmp_node_rmmmmpStage1SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmpStage1Facts0
theorem ppmp_node_rmmmmpStage1Signs1_checked :
    replaySigns .ppmp ppmp_node_rmmmmpStage1Input ppmp_node_rmmmmpStage1Facts0 ppmp_node_rmmmmpStage1SignData1 = some ppmp_node_rmmmmpStage1Facts1 := by
  decide +kernel

def ppmp_node_rmmmmpStage1SignData2 : List SignStep := (ppmp_node_rmmmmpStage1.signs.drop 8).take 8
def ppmp_node_rmmmmpStage1Facts2 : List SFact := ppmp_node_rmmmmpStage1SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmpStage1Facts1
theorem ppmp_node_rmmmmpStage1Signs2_checked :
    replaySigns .ppmp ppmp_node_rmmmmpStage1Input ppmp_node_rmmmmpStage1Facts1 ppmp_node_rmmmmpStage1SignData2 = some ppmp_node_rmmmmpStage1Facts2 := by
  decide +kernel

def ppmp_node_rmmmmpStage1SignData3 : List SignStep := (ppmp_node_rmmmmpStage1.signs.drop 16).take 4
def ppmp_node_rmmmmpStage1Facts3 : List SFact := ppmp_node_rmmmmpStage1SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmpStage1Facts2
theorem ppmp_node_rmmmmpStage1Signs3_checked :
    replaySigns .ppmp ppmp_node_rmmmmpStage1Input ppmp_node_rmmmmpStage1Facts2 ppmp_node_rmmmmpStage1SignData3 = some ppmp_node_rmmmmpStage1Facts3 := by
  decide +kernel

theorem ppmp_node_rmmmmpStage1Signs_checked :
    replaySigns .ppmp ppmp_node_rmmmmpStage1Input ppmp_node_rmmmmpStage1Facts0 ppmp_node_rmmmmpStage1.signs = some ppmp_node_rmmmmpStage1Facts3 := by
  let chunks := ppmp_node_rmmmmpStage1SignData1 ++ (ppmp_node_rmmmmpStage1SignData2 ++ (ppmp_node_rmmmmpStage1SignData3))
  have hSteps : chunks = ppmp_node_rmmmmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmmmmpStage1Input ppmp_node_rmmmmpStage1Facts0 steps = some ppmp_node_rmmmmpStage1Facts3)
    hSteps (replaySigns_compose ppmp_node_rmmmmpStage1Signs1_checked (replaySigns_compose ppmp_node_rmmmmpStage1Signs2_checked (ppmp_node_rmmmmpStage1Signs3_checked)))

theorem ppmp_node_rmmmmpStage1Seeds0_checked :
    (listSlice ppmp_node_rmmmmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpStage1Input ppmp_node_rmmmmpStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage1Seeds1_checked :
    (listSlice ppmp_node_rmmmmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpStage1Input ppmp_node_rmmmmpStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage1Seeds2_checked :
    (listSlice ppmp_node_rmmmmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpStage1Input ppmp_node_rmmmmpStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage1Seeds3_checked :
    (listSlice ppmp_node_rmmmmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpStage1Input ppmp_node_rmmmmpStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage1Seeds4_checked :
    (listSlice ppmp_node_rmmmmpStage1.area.seeds (32,5)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpStage1Input ppmp_node_rmmmmpStage1Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage1Seeds_checked : ppmp_node_rmmmmpStage1.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpStage1Input ppmp_node_rmmmmpStage1Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmpStage1Seeds0_checked, ppmp_node_rmmmmpStage1Seeds1_checked, ppmp_node_rmmmmpStage1Seeds2_checked, ppmp_node_rmmmmpStage1Seeds3_checked, ppmp_node_rmmmmpStage1Seeds4_checked]

def ppmp_node_rmmmmpStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (410543) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (237150277703) 250000000000))⟩,
    ⟨38, true, ((mkRat (31288633609) 62500000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (15455955179) 15625000000))⟩,
    ⟨38, false, ((mkRat (14812985313) 15625000000))⟩,
    ⟨47, false, ((mkRat (1212766821) 1250000000))⟩,
    ⟨48, false, ((mkRat (186176670469) 250000000000))⟩,
    ⟨138, false, ((mkRat (52418973149) 62500000000))⟩,
    ⟨234, false, ((mkRat (6606994961) 10000000000))⟩,
    ⟨347, false, ((mkRat (225755160337) 500000000000))⟩,
    ⟨348, false, ((mkRat (4981344669) 7812500000))⟩,
    ⟨478, false, ((mkRat (633264037) 1250000000))⟩,
    ⟨39, false, ((mkRat (47627) 62500))⟩,
    ⟨36, true, ((mkRat (2401) 12500))⟩,
    ⟨37, true, ((mkRat (29323) 200000))⟩,
    ⟨347, true, ((mkRat (136203) 1000000))⟩,
    ⟨349, true, ((mkRat (26019) 200000))⟩,
    ⟨79, true, ((mkRat (31509) 125000))⟩,
    ⟨49, true, ((mkRat (39583) 125000))⟩,
    ⟨348, true, ((mkRat (63219) 200000))⟩,
    ⟨679, true, ((mkRat (21591) 200000))⟩,
    ⟨37, true, ((mkRat (19087) 125000))⟩,
    ⟨347, true, ((mkRat (4499) 31250))⟩,
    ⟨349, true, ((mkRat (137917) 1000000))⟩,
    ⟨369, true, ((mkRat (66993) 500000))⟩,
    ⟨49, true, ((mkRat (162243) 500000))⟩,
    ⟨348, true, ((mkRat (323917) 1000000))⟩,
    ⟨368, true, ((mkRat (159993) 500000))⟩,
    ⟨367, true, ((mkRat (106819) 1000000))⟩,
    ⟨369, true, ((mkRat (27441) 200000))⟩,
    ⟨368, true, ((mkRat (64641) 200000))⟩,
    ⟨37, true, ((mkRat (153789) 1000000))⟩,
    ⟨347, true, ((mkRat (145601) 1000000))⟩,
    ⟨349, true, ((mkRat (17453) 125000))⟩,
    ⟨49, true, ((mkRat (326193) 1000000))⟩,
    ⟨348, true, ((mkRat (40703) 125000))⟩,
    ⟨367, true, ((mkRat (2679) 25000))⟩,
    ⟨369, true, ((mkRat (68929) 500000))⟩,
    ⟨368, true, ((mkRat (161929) 500000))⟩,
    ⟨37, true, ((mkRat (154019) 1000000))⟩,
    ⟨347, true, ((mkRat (145957) 1000000))⟩,
    ⟨349, true, ((mkRat (7) 50))⟩,
    ⟨49, true, ((mkRat (326569) 1000000))⟩,
    ⟨348, true, ((mkRat (163) 500))⟩,
    ⟨367, true, ((mkRat (107233) 1000000))⟩,
    ⟨369, true, ((mkRat (17249) 125000))⟩,
    ⟨368, true, ((mkRat (40499) 125000))⟩,
    ⟨37, true, ((mkRat (154069) 1000000))⟩,
    ⟨347, true, ((mkRat (29207) 200000))⟩,
    ⟨349, true, ((mkRat (70041) 500000))⟩,
    ⟨49, true, ((mkRat (326651) 1000000))⟩,
    ⟨348, true, ((mkRat (163041) 500000))⟩,
    ⟨367, true, ((mkRat (107249) 1000000))⟩,
    ⟨369, true, ((mkRat (138019) 1000000))⟩,
    ⟨368, true, ((mkRat (324019) 1000000))⟩,
    ⟨37, true, ((mkRat (963) 6250))⟩,
    ⟨347, true, ((mkRat (36513) 250000))⟩,
    ⟨349, true, ((mkRat (140101) 1000000))⟩,
    ⟨49, true, ((mkRat (32667) 100000))⟩,
    ⟨348, true, ((mkRat (326101) 1000000))⟩,
    ⟨367, true, ((mkRat (26813) 250000))⟩,
    ⟨369, true, ((mkRat (5521) 40000))⟩,
    ⟨368, true, ((mkRat (12961) 40000))⟩,
    ⟨37, true, ((mkRat (154083) 1000000))⟩,
    ⟨347, true, ((mkRat (18257) 125000))⟩,
    ⟨349, true, ((mkRat (28021) 200000))⟩,
    ⟨49, true, ((mkRat (163337) 500000))⟩,
    ⟨348, true, ((mkRat (65221) 200000))⟩,
    ⟨367, true, ((mkRat (107253) 1000000))⟩,
    ⟨369, true, ((mkRat (69013) 500000))⟩,
    ⟨368, true, ((mkRat (162013) 500000))⟩,
    ⟨347, true, ((mkRat (146057) 1000000))⟩,
    ⟨349, true, ((mkRat (70053) 500000))⟩,
    ⟨348, true, ((mkRat (163053) 500000))⟩,
    ⟨48, true, ((mkRat (81669) 250000))⟩]
theorem ppmp_node_rmmmmpStage1Records_eq : ppmp_node_rmmmmpStage1Records = ppmp_node_rmmmmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmmmmpStage1Area0_checked :
    ppmp_node_rmmmmpStage1.area.checkSlice .ppmp ppmp_node_rmmmmpStage1Input ppmp_node_rmmmmpStage1Facts3 ppmp_node_rmmmmpStage1Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage1Area1_checked :
    ppmp_node_rmmmmpStage1.area.checkSlice .ppmp ppmp_node_rmmmmpStage1Input ppmp_node_rmmmmpStage1Facts3 ppmp_node_rmmmmpStage1Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage1Area2_checked :
    ppmp_node_rmmmmpStage1.area.checkSlice .ppmp ppmp_node_rmmmmpStage1Input ppmp_node_rmmmmpStage1Facts3 ppmp_node_rmmmmpStage1Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage1Area3_checked :
    ppmp_node_rmmmmpStage1.area.checkSlice .ppmp ppmp_node_rmmmmpStage1Input ppmp_node_rmmmmpStage1Facts3 ppmp_node_rmmmmpStage1Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage1Area4_checked :
    ppmp_node_rmmmmpStage1.area.checkSlice .ppmp ppmp_node_rmmmmpStage1Input ppmp_node_rmmmmpStage1Facts3 ppmp_node_rmmmmpStage1Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage1Area5_checked :
    ppmp_node_rmmmmpStage1.area.checkSlice .ppmp ppmp_node_rmmmmpStage1Input ppmp_node_rmmmmpStage1Facts3 ppmp_node_rmmmmpStage1Records (60,3) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage1Area_checked :
    ppmp_node_rmmmmpStage1.area.check .ppmp ppmp_node_rmmmmpStage1Input ppmp_node_rmmmmpStage1Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmmmmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 3)] ppmp_node_rmmmmpStage1Records_eq (by decide +kernel) ppmp_node_rmmmmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmpStage1Area0_checked, ppmp_node_rmmmmpStage1Area1_checked, ppmp_node_rmmmmpStage1Area2_checked, ppmp_node_rmmmmpStage1Area3_checked, ppmp_node_rmmmmpStage1Area4_checked, ppmp_node_rmmmmpStage1Area5_checked]

theorem ppmp_node_rmmmmpStage1Factors0_checked :
    (listSlice ppmp_node_rmmmmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmpStage1Input ppmp_node_rmmmmpStage1Facts3 ppmp_node_rmmmmpStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage1Factors1_checked :
    (listSlice ppmp_node_rmmmmpStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmpStage1Input ppmp_node_rmmmmpStage1Facts3 ppmp_node_rmmmmpStage1Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpStage1Factors_checked : ppmp_node_rmmmmpStage1.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmmmmpStage1Input ppmp_node_rmmmmpStage1Facts3 ppmp_node_rmmmmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmpStage1Factors0_checked, ppmp_node_rmmmmpStage1Factors1_checked]

def ppmp_node_rmmmmpStage1CutData1 : List Cut := (ppmp_node_rmmmmpStage1.coordinate.updates.drop 0).take 5
def ppmp_node_rmmmmpStage1CutBox1 : Box := [((mkRat (6431) 15625), (mkRat (901441) 1000000)), ((mkRat (408839) 1000000), (mkRat (88327) 100000)), ((mkRat (105239) 1000000), (mkRat (227473) 1000000)), ((mkRat (1612) 15625), (mkRat (56489) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (126157) 1000000), (mkRat (594587) 1000000)), ((mkRat (160741) 500000), (mkRat (89597) 100000)), ((mkRat (786601) 1000000), 1), ((mkRat (57911) 200000), (mkRat (60833) 100000)), ((mkRat (495433) 1000000), (mkRat (50967) 62500)), ((mkRat (171529) 250000), 1), ((mkRat (194281) 500000), (mkRat (815269) 1000000)), ((mkRat (443573) 1000000), (mkRat (217361) 250000))]
theorem ppmp_node_rmmmmpStage1Cut1_checked : fastRefineBox (ppmp_node_rmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage1Input ppmp_node_rmmmmpStage1CutData1 = some ppmp_node_rmmmmpStage1CutBox1 := by
  decide +kernel

def ppmp_node_rmmmmpStage1CutData2 : List Cut := (ppmp_node_rmmmmpStage1.coordinate.updates.drop 5).take 5
def ppmp_node_rmmmmpStage1CutBox2 : Box := [((mkRat (6431) 15625), (mkRat (900751) 1000000)), ((mkRat (408839) 1000000), (mkRat (88327) 100000)), ((mkRat (105239) 1000000), (mkRat (227473) 1000000)), ((mkRat (1612) 15625), (mkRat (56489) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (126157) 1000000), (mkRat (594587) 1000000)), ((mkRat (160741) 500000), (mkRat (895323) 1000000)), ((mkRat (786601) 1000000), 1), ((mkRat (57911) 200000), (mkRat (608133) 1000000)), ((mkRat (495879) 1000000), (mkRat (815143) 1000000)), ((mkRat (171529) 250000), 1), ((mkRat (194281) 500000), (mkRat (815269) 1000000)), ((mkRat (443573) 1000000), (mkRat (217361) 250000))]
theorem ppmp_node_rmmmmpStage1Cut2_checked : fastRefineBox (ppmp_node_rmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage1CutBox1 ppmp_node_rmmmmpStage1CutData2 = some ppmp_node_rmmmmpStage1CutBox2 := by
  decide +kernel

def ppmp_node_rmmmmpStage1CutData3 : List Cut := (ppmp_node_rmmmmpStage1.coordinate.updates.drop 10).take 5
def ppmp_node_rmmmmpStage1CutBox3 : Box := [((mkRat (6431) 15625), (mkRat (900751) 1000000)), ((mkRat (408839) 1000000), (mkRat (88327) 100000)), ((mkRat (105239) 1000000), (mkRat (227473) 1000000)), ((mkRat (1612) 15625), (mkRat (56489) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (126157) 1000000), (mkRat (594587) 1000000)), ((mkRat (64487) 200000), (mkRat (895323) 1000000)), ((mkRat (786601) 1000000), 1), ((mkRat (57911) 200000), (mkRat (608133) 1000000)), ((mkRat (495879) 1000000), (mkRat (815143) 1000000)), ((mkRat (171529) 250000), 1), ((mkRat (390677) 1000000), (mkRat (815071) 1000000)), ((mkRat (111491) 250000), (mkRat (434689) 500000))]
theorem ppmp_node_rmmmmpStage1Cut3_checked : fastRefineBox (ppmp_node_rmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage1CutBox2 ppmp_node_rmmmmpStage1CutData3 = some ppmp_node_rmmmmpStage1CutBox3 := by
  decide +kernel

def ppmp_node_rmmmmpStage1CutData4 : List Cut := (ppmp_node_rmmmmpStage1.coordinate.updates.drop 15).take 5
def ppmp_node_rmmmmpStage1CutBox4 : Box := [((mkRat (6431) 15625), (mkRat (900751) 1000000)), ((mkRat (408839) 1000000), (mkRat (88327) 100000)), ((mkRat (105239) 1000000), (mkRat (28431) 125000)), ((mkRat (1612) 15625), (mkRat (11283) 50000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (15783) 125000), (mkRat (592991) 1000000)), ((mkRat (64487) 200000), (mkRat (895323) 1000000)), ((mkRat (786601) 1000000), 1), ((mkRat (57911) 200000), (mkRat (608133) 1000000)), ((mkRat (495879) 1000000), (mkRat (815143) 1000000)), ((mkRat (343331) 500000), 1), ((mkRat (390677) 1000000), (mkRat (815071) 1000000)), ((mkRat (111491) 250000), (mkRat (434689) 500000))]
theorem ppmp_node_rmmmmpStage1Cut4_checked : fastRefineBox (ppmp_node_rmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage1CutBox3 ppmp_node_rmmmmpStage1CutData4 = some ppmp_node_rmmmmpStage1CutBox4 := by
  decide +kernel

def ppmp_node_rmmmmpStage1CutData5 : List Cut := (ppmp_node_rmmmmpStage1.coordinate.updates.drop 20).take 5
def ppmp_node_rmmmmpStage1CutBox5 : Box := [((mkRat (103031) 250000), (mkRat (900751) 1000000)), ((mkRat (102221) 250000), (mkRat (88327) 100000)), ((mkRat (10529) 100000), (mkRat (28431) 125000)), ((mkRat (103247) 1000000), (mkRat (11283) 50000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (15783) 125000), (mkRat (592991) 1000000)), ((mkRat (64487) 200000), (mkRat (895323) 1000000)), ((mkRat (98573) 125000), 1), ((mkRat (57911) 200000), (mkRat (608133) 1000000)), ((mkRat (495879) 1000000), (mkRat (815143) 1000000)), ((mkRat (343331) 500000), 1), ((mkRat (390677) 1000000), (mkRat (815071) 1000000)), ((mkRat (111491) 250000), (mkRat (434689) 500000))]
theorem ppmp_node_rmmmmpStage1Cut5_checked : fastRefineBox (ppmp_node_rmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage1CutBox4 ppmp_node_rmmmmpStage1CutData5 = some ppmp_node_rmmmmpStage1CutBox5 := by
  decide +kernel

def ppmp_node_rmmmmpStage1CutData6 : List Cut := (ppmp_node_rmmmmpStage1.coordinate.updates.drop 25).take 5
def ppmp_node_rmmmmpStage1CutBox6 : Box := [((mkRat (103031) 250000), (mkRat (56277) 62500)), ((mkRat (102221) 250000), (mkRat (882019) 1000000)), ((mkRat (10529) 100000), (mkRat (28431) 125000)), ((mkRat (103247) 1000000), (mkRat (11283) 50000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (15783) 125000), (mkRat (592991) 1000000)), ((mkRat (64487) 200000), (mkRat (895323) 1000000)), ((mkRat (98573) 125000), 1), ((mkRat (289769) 1000000), (mkRat (608039) 1000000)), ((mkRat (495879) 1000000), (mkRat (203763) 250000)), ((mkRat (343331) 500000), 1), ((mkRat (390677) 1000000), (mkRat (815071) 1000000)), ((mkRat (111491) 250000), (mkRat (434689) 500000))]
theorem ppmp_node_rmmmmpStage1Cut6_checked : fastRefineBox (ppmp_node_rmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage1CutBox5 ppmp_node_rmmmmpStage1CutData6 = some ppmp_node_rmmmmpStage1CutBox6 := by
  decide +kernel

def ppmp_node_rmmmmpStage1CutData7 : List Cut := (ppmp_node_rmmmmpStage1.coordinate.updates.drop 30).take 5
def ppmp_node_rmmmmpStage1CutBox7 : Box := [((mkRat (103031) 250000), (mkRat (56277) 62500)), ((mkRat (102221) 250000), (mkRat (882019) 1000000)), ((mkRat (10529) 100000), (mkRat (28431) 125000)), ((mkRat (103247) 1000000), (mkRat (11283) 50000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (15783) 125000), (mkRat (592991) 1000000)), ((mkRat (64487) 200000), (mkRat (895053) 1000000)), ((mkRat (98573) 125000), 1), ((mkRat (289769) 1000000), (mkRat (608039) 1000000)), ((mkRat (124019) 250000), (mkRat (203763) 250000)), ((mkRat (343331) 500000), 1), ((mkRat (48849) 125000), (mkRat (407509) 500000)), ((mkRat (111491) 250000), (mkRat (869347) 1000000))]
theorem ppmp_node_rmmmmpStage1Cut7_checked : fastRefineBox (ppmp_node_rmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage1CutBox6 ppmp_node_rmmmmpStage1CutData7 = some ppmp_node_rmmmmpStage1CutBox7 := by
  decide +kernel

def ppmp_node_rmmmmpStage1CutData8 : List Cut := (ppmp_node_rmmmmpStage1.coordinate.updates.drop 35).take 5
def ppmp_node_rmmmmpStage1CutBox8 : Box := [((mkRat (103031) 250000), (mkRat (56277) 62500)), ((mkRat (102221) 250000), (mkRat (882019) 1000000)), ((mkRat (10529) 100000), (mkRat (11369) 50000)), ((mkRat (103247) 1000000), (mkRat (11283) 50000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (63183) 500000), (mkRat (148201) 250000)), ((mkRat (161587) 500000), (mkRat (895053) 1000000)), ((mkRat (98573) 125000), 1), ((mkRat (289769) 1000000), (mkRat (608039) 1000000)), ((mkRat (124019) 250000), (mkRat (203763) 250000)), ((mkRat (343331) 500000), 1), ((mkRat (48849) 125000), (mkRat (407509) 500000)), ((mkRat (446087) 1000000), (mkRat (869347) 1000000))]
theorem ppmp_node_rmmmmpStage1Cut8_checked : fastRefineBox (ppmp_node_rmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage1CutBox7 ppmp_node_rmmmmpStage1CutData8 = some ppmp_node_rmmmmpStage1CutBox8 := by
  decide +kernel

def ppmp_node_rmmmmpStage1CutData9 : List Cut := (ppmp_node_rmmmmpStage1.coordinate.updates.drop 40).take 5
def ppmp_node_rmmmmpStage1CutBox9 : Box := [((mkRat (103031) 250000), (mkRat (56277) 62500)), ((mkRat (204503) 500000), (mkRat (882019) 1000000)), ((mkRat (105439) 1000000), (mkRat (11369) 50000)), ((mkRat (103247) 1000000), (mkRat (14101) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (63183) 500000), (mkRat (148201) 250000)), ((mkRat (161587) 500000), (mkRat (895053) 1000000)), ((mkRat (788681) 1000000), 1), ((mkRat (289769) 1000000), (mkRat (608039) 1000000)), ((mkRat (124019) 250000), (mkRat (203763) 250000)), ((mkRat (85853) 125000), 1), ((mkRat (48849) 125000), (mkRat (407509) 500000)), ((mkRat (446087) 1000000), (mkRat (869347) 1000000))]
theorem ppmp_node_rmmmmpStage1Cut9_checked : fastRefineBox (ppmp_node_rmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage1CutBox8 ppmp_node_rmmmmpStage1CutData9 = some ppmp_node_rmmmmpStage1CutBox9 := by
  decide +kernel

def ppmp_node_rmmmmpStage1CutData10 : List Cut := (ppmp_node_rmmmmpStage1.coordinate.updates.drop 45).take 5
def ppmp_node_rmmmmpStage1CutBox10 : Box := [((mkRat (103051) 250000), (mkRat (56277) 62500)), ((mkRat (204503) 500000), (mkRat (176383) 200000)), ((mkRat (105439) 1000000), (mkRat (11369) 50000)), ((mkRat (103283) 1000000), (mkRat (14101) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (63183) 500000), (mkRat (148201) 250000)), ((mkRat (161587) 500000), (mkRat (895053) 1000000)), ((mkRat (788681) 1000000), 1), ((mkRat (28999) 100000), (mkRat (608039) 1000000)), ((mkRat (124019) 250000), (mkRat (814963) 1000000)), ((mkRat (85853) 125000), 1), ((mkRat (48849) 125000), (mkRat (407509) 500000)), ((mkRat (446087) 1000000), (mkRat (869347) 1000000))]
theorem ppmp_node_rmmmmpStage1Cut10_checked : fastRefineBox (ppmp_node_rmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage1CutBox9 ppmp_node_rmmmmpStage1CutData10 = some ppmp_node_rmmmmpStage1CutBox10 := by
  decide +kernel

def ppmp_node_rmmmmpStage1CutData11 : List Cut := (ppmp_node_rmmmmpStage1.coordinate.updates.drop 50).take 5
def ppmp_node_rmmmmpStage1CutBox11 : Box := [((mkRat (103051) 250000), (mkRat (112543) 125000)), ((mkRat (204503) 500000), (mkRat (176383) 200000)), ((mkRat (105439) 1000000), (mkRat (11369) 50000)), ((mkRat (103283) 1000000), (mkRat (14101) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (63183) 500000), (mkRat (148201) 250000)), ((mkRat (161587) 500000), (mkRat (44747) 50000)), ((mkRat (788681) 1000000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (99247) 200000), (mkRat (814963) 1000000)), ((mkRat (85853) 125000), 1), ((mkRat (48849) 125000), (mkRat (814937) 1000000)), ((mkRat (446087) 1000000), (mkRat (869347) 1000000))]
theorem ppmp_node_rmmmmpStage1Cut11_checked : fastRefineBox (ppmp_node_rmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage1CutBox10 ppmp_node_rmmmmpStage1CutData11 = some ppmp_node_rmmmmpStage1CutBox11 := by
  decide +kernel

def ppmp_node_rmmmmpStage1CutData12 : List Cut := (ppmp_node_rmmmmpStage1.coordinate.updates.drop 55).take 5
def ppmp_node_rmmmmpStage1CutBox12 : Box := [((mkRat (103051) 250000), (mkRat (112543) 125000)), ((mkRat (204503) 500000), (mkRat (176383) 200000)), ((mkRat (105439) 1000000), (mkRat (11369) 50000)), ((mkRat (103283) 1000000), (mkRat (14101) 62500)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148201) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (788681) 1000000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (99247) 200000), (mkRat (814963) 1000000)), ((mkRat (85853) 125000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]
theorem ppmp_node_rmmmmpStage1Cut12_checked : fastRefineBox (ppmp_node_rmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage1CutBox11 ppmp_node_rmmmmpStage1CutData12 = some ppmp_node_rmmmmpStage1CutBox12 := by
  decide +kernel

def ppmp_node_rmmmmpStage1CutData13 : List Cut := (ppmp_node_rmmmmpStage1.coordinate.updates.drop 60).take 5
def ppmp_node_rmmmmpStage1CutBox13 : Box := [((mkRat (103051) 250000), (mkRat (112543) 125000)), ((mkRat (204503) 500000), (mkRat (176383) 200000)), ((mkRat (105439) 1000000), (mkRat (227349) 1000000)), ((mkRat (103283) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (31551) 40000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (99247) 200000), (mkRat (814963) 1000000)), ((mkRat (687049) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]
theorem ppmp_node_rmmmmpStage1Cut13_checked : fastRefineBox (ppmp_node_rmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage1CutBox12 ppmp_node_rmmmmpStage1CutData13 = some ppmp_node_rmmmmpStage1CutBox13 := by
  decide +kernel

theorem ppmp_node_rmmmmpStage1Cuts_checked :
    fastRefineBox (ppmp_node_rmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage1Input ppmp_node_rmmmmpStage1.coordinate.updates = some ppmp_node_rmmmmpStage1.coordinate.final := by
  let chunks := ppmp_node_rmmmmpStage1CutData1 ++ (ppmp_node_rmmmmpStage1CutData2 ++ (ppmp_node_rmmmmpStage1CutData3 ++ (ppmp_node_rmmmmpStage1CutData4 ++ (ppmp_node_rmmmmpStage1CutData5 ++ (ppmp_node_rmmmmpStage1CutData6 ++ (ppmp_node_rmmmmpStage1CutData7 ++ (ppmp_node_rmmmmpStage1CutData8 ++ (ppmp_node_rmmmmpStage1CutData9 ++ (ppmp_node_rmmmmpStage1CutData10 ++ (ppmp_node_rmmmmpStage1CutData11 ++ (ppmp_node_rmmmmpStage1CutData12 ++ (ppmp_node_rmmmmpStage1CutData13))))))))))))
  have hUpdates : chunks = ppmp_node_rmmmmpStage1.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmmmmpStage1CutBox13 = ppmp_node_rmmmmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage1Input updates = some ppmp_node_rmmmmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmmmmpStage1Cut1_checked (fastRefineBox_compose ppmp_node_rmmmmpStage1Cut2_checked (fastRefineBox_compose ppmp_node_rmmmmpStage1Cut3_checked (fastRefineBox_compose ppmp_node_rmmmmpStage1Cut4_checked (fastRefineBox_compose ppmp_node_rmmmmpStage1Cut5_checked (fastRefineBox_compose ppmp_node_rmmmmpStage1Cut6_checked (fastRefineBox_compose ppmp_node_rmmmmpStage1Cut7_checked (fastRefineBox_compose ppmp_node_rmmmmpStage1Cut8_checked (fastRefineBox_compose ppmp_node_rmmmmpStage1Cut9_checked (fastRefineBox_compose ppmp_node_rmmmmpStage1Cut10_checked (fastRefineBox_compose ppmp_node_rmmmmpStage1Cut11_checked (fastRefineBox_compose ppmp_node_rmmmmpStage1Cut12_checked (ppmp_node_rmmmmpStage1Cut13_checked))))))))))))))

theorem ppmp_node_rmmmmpStage1Coordinate_checked :
    ppmp_node_rmmmmpStage1.coordinate.check .ppmp ppmp_node_rmmmmpStage1Input ppmp_node_rmmmmpStage1Facts3 ppmp_node_rmmmmpStage1Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmmmmpStage1Factors_checked ppmp_node_rmmmmpStage1Cuts_checked

theorem ppmp_node_rmmmmpStage1_checked : ppmp_node_rmmmmpStage1.check .ppmp ppmp_node_rmmmmpStage1Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmmmmpStage1Signs_checked ppmp_node_rmmmmpStage1Area_checked (ppmp_node_rmmmmpStage1Records_eq ▸ ppmp_node_rmmmmpStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
