module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppmmmmmpmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmmpmmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (8555438397) 226750000000)),
    .box (0, 4, 6) false ((mkRat (-37466388879) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-102614486763) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-6584987367) 100000000000)),
    .box (1, 5, 8) true ((mkRat (-8584029811) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-11480058731) 500000000000)),
    .box (2, 4, 9) false ((mkRat (1524631169) 25000000000)),
    .box (2, 5, 7) false ((mkRat (-50193993701) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (462131767) 7812500000)),
    .box (2, 5, 9) false ((mkRat (3739019643) 200000000000)),
    .box (3, 5, 8) false ((mkRat (-2389158471189) 181400000000000)),
    .box (3, 6, 8) false ((mkRat (17198870991) 500000000000)),
    .box (4, 5, 7) true ((mkRat (9487715119) 250000000000)),
    .box (4, 5, 9) true ((mkRat (17412712623) 200000000000)),
    .box (4, 6, 7) true ((mkRat (61134147159) 1000000000000)),
    .box (5, 8, 9) false ((mkRat (8757125911) 100000000000)),
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 8, ((5, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 1, ((1, 8, 9), false)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 5), [], 6, ((4, 5, 6), true)⟩ false ((mkRat (26231275189) 100000000000)),
    .capacity ⟨(3, 6, 7), [9], 1, ((1, 6, 7), true)⟩ false ((mkRat (21378708547) 40000000000)),
    .capacity ⟨(3, 6, 7), [9], 5, ((5, 6, 7), true)⟩ false ((mkRat (21378708547) 40000000000)),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 1, 8, 9⟩ ((6, 8, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (393601) 500000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (10130896139) 100000000000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.floor (0, 1, 8) false, ((mkRat (24047840297) 62500000000))),
    (.cost (0, 1, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (46171) 125000))),
    (.floor (0, 2, 5) true, ((mkRat (4430430647) 31250000000))),
    (.floor (0, 3, 4) true, ((mkRat (95122736277) 113375000000))),
    (.cost (0, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 5, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 6) false .box, ((mkRat (322491) 500000))),
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (176321) 200000))),
    (.cap (0, 1, 9) false .box, ((mkRat (881603) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (49550903) 50000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (7125706369) 10000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (8104661051) 10000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (5954962587) 6250000000))),
    (.cap (0, 4, 6) false .box, ((mkRat (311733597) 500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (239934889) 250000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (162534587) 200000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (170423563) 200000000))),
    (.cap (0, 5, 7) false .box, ((mkRat (33464345247) 50000000000))),
    (.cap (0, 5, 9) false .box, ((mkRat (23934402749) 40000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (22087533329) 28343750000))),
    (.cap (1, 3, 7) true .box, ((mkRat (785491) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (82165380831) 100000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (125633129927) 226750000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (712440337) 1000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (7124415291) 10000000000))),
    (.cap (3, 6, 7) false .box, ((mkRat (21378708547) 40000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [27, 8, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (168041) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [36, 2, 18], ⟨areaIndex (0, 1, 6), true, ((mkRat (71827) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [65, 51, 25], ⟨areaIndex (0, 3, 9), false, ((mkRat (116159) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 9⟩), [13, 5, 1, 20, 69], ⟨areaIndex (0, 1, 5), true, ((mkRat (106193) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [6, 15, 7, 10, 62], ⟨areaIndex (0, 2, 7), true, ((mkRat (84557) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 20, 12, 13, 69], ⟨areaIndex (0, 3, 5), true, ((mkRat (142429) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [9, 21, 10, 14, 67], ⟨areaIndex (0, 3, 6), true, ((mkRat (162407) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [17, 21, 14, 24, 67], ⟨areaIndex (0, 6, 9), true, ((mkRat (23571) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [30, 1, 34, 0, 60], ⟨areaIndex (1, 3, 4), true, ((mkRat (112473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [29, 82, 36, 0, 58], ⟨areaIndex (1, 3, 5), true, ((mkRat (64409) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [41, 0, 87, 11, 62], ⟨areaIndex (1, 3, 8), true, ((mkRat (300383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [43, 0, 88, 85, 63], ⟨areaIndex (1, 3, 6), true, ((mkRat (1321) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [42, 11, 51, 9, 77], ⟨areaIndex (0, 3, 9), true, ((mkRat (100057) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [41, 1, 34, 9, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (127941) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [42, 5, 35, 91, 69], ⟨areaIndex (1, 3, 9), true, ((mkRat (97583) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [42, 25, 51, 17, 81], ⟨areaIndex (4, 8, 9), true, ((mkRat (155801) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [43, 1, 36, 9, 90, 13, 66], ⟨areaIndex (1, 3, 5), true, ((mkRat (19841) 125000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [37, 21, 43, 83, 40, 10, 70], ⟨areaIndex (2, 3, 6), true, ((mkRat (20207) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 5), [92, 20, 31, 91, 95, 17, 61], ⟨areaIndex (3, 4, 5), true, ((mkRat (3731) 20000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [95, 86, 43, 5, 36, 91, 71], ⟨areaIndex (1, 3, 6), true, ((mkRat (81989) 500000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [97, 86, 52, 91, 43, 17, 71], ⟨areaIndex (3, 4, 6), true, ((mkRat (84181) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [84, 28, 43, 79, 85, 27, 72], ⟨areaIndex (0, 5, 6), true, ((mkRat (46743) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [42, 82, 17, 95, 91, 31, 62], ⟨areaIndex (1, 5, 9), true, ((mkRat (1399) 10000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [42, 80, 17, 98, 91, 32, 62], ⟨areaIndex (1, 6, 9), true, ((mkRat (160573) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 1 6 7), [80, 44, 21, 95, 3, 43, 63], ⟨areaIndex (1, 6, 7), true, ((mkRat (44757) 200000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [21, 45, 23, 43, 22, 44, 63], ⟨areaIndex (6, 7, 8), true, ((mkRat (109239) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [15, 51, 24, 41, 17, 49, 65], ⟨areaIndex (4, 7, 9), true, ((mkRat (162711) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 5), [95, 16, 84, 34, 82, 41, 57], ⟨areaIndex (4, 5, 8), true, ((mkRat (25101) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [92, 100, 9, 36, 1, 43, 57], ⟨areaIndex (4, 5, 6), true, ((mkRat (98637) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 8), [89, 100, 11, 36, 4, 43, 57], ⟨areaIndex (5, 6, 8), true, ((mkRat (64203) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 9), [42, 100, 17, 43, 91, 107, 62], ⟨areaIndex (5, 6, 9), true, ((mkRat (93817) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 94, 92, 25, 1, 51, 62], ⟨areaIndex (1, 8, 9), true, ((mkRat (21063) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [36, 82, 100], ⟨areaIndex (0, 1, 6), true, ((mkRat (292679) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [102, 61, 86], ⟨areaIndex (0, 1, 6), false, ((mkRat (313373) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [43, 85, 100], ⟨areaIndex (0, 3, 5), true, ((mkRat (348893) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [50, 91, 24], ⟨areaIndex (0, 3, 7), true, ((mkRat (193057) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [107, 13, 100], ⟨areaIndex (0, 4, 6), true, ((mkRat (285123) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [106, 13, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (71601) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [21, 22, 104], ⟨areaIndex (0, 7, 8), true, ((mkRat (295239) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [22, 86, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (70071) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [96, 40, 43], ⟨areaIndex (2, 3, 5), true, ((mkRat (57407) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [42, 50, 105], ⟨areaIndex (3, 4, 7), true, ((mkRat (348711) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [42, 51, 94], ⟨areaIndex (3, 4, 8), true, ((mkRat (341801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [57, 95, 113, 82, 15, 33, 120], ⟨areaIndex (4, 5, 7), true, ((mkRat (4311) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [57, 95, 113, 82, 116, 34, 121], ⟨areaIndex (4, 5, 8), true, ((mkRat (150119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [57, 98, 85, 111, 17, 35, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (3831) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [112, 36, 100, 82, 9, 92, 99], ⟨areaIndex (3, 4, 5), true, ((mkRat (120151) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [112, 36, 100, 82, 17, 35, 124], ⟨areaIndex (4, 5, 9), true, ((mkRat (198877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [59, 103, 21, 111, 0, 114], ⟨areaIndex (0, 3, 6), true, ((mkRat (186217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 0, 4, false⟩, [61, 102, 86, 111, 1, 69], ⟨areaIndex (0, 4, 6), false, ((mkRat (595839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [62, 125, 13, 113, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (53307) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [62, 125, 13, 113, 62], ⟨areaIndex (0, 3, 5), false, ((mkRat (657717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [62, 125, 13, 113, 114, 67], ⟨areaIndex (0, 5, 7), false, ((mkRat (150181) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 9, true⟩, [62, 125, 13, 113, 91, 69], ⟨areaIndex (0, 5, 9), false, ((mkRat (8543) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [62, 125, 13, 113, 117, 49, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (71019) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [130, 43, 100, 127, 5, 93, 101], ⟨areaIndex (1, 6, 9), true, ((mkRat (24237) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [130, 43, 100, 127, 15, 120, 122], ⟨areaIndex (4, 6, 7), true, ((mkRat (302129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [130, 43, 100, 127, 17, 42, 126], ⟨areaIndex (4, 6, 9), true, ((mkRat (51989) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [65, 51, 118, 91, 1, 92, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (51639) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 7, false⟩, [128, 107, 100, 13, 114, 120, 46], ⟨areaIndex (3, 5, 7), true, ((mkRat (307669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [128, 107, 100, 13, 11, 121, 47], ⟨areaIndex (3, 5, 8), true, ((mkRat (357553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [128, 107, 100, 13, 91, 42, 48], ⟨areaIndex (3, 5, 9), true, ((mkRat (110731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [67, 135, 21, 115, 9, 114], ⟨areaIndex (0, 3, 6), true, ((mkRat (196009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 9, false⟩, [67, 135, 21, 115, 17, 24], ⟨areaIndex (0, 6, 9), true, ((mkRat (47439) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [69, 136, 142, 115, 117, 53, 56], ⟨areaIndex (6, 7, 8), true, ((mkRat (28471) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [132, 109, 142, 100, 6, 119, 39], ⟨areaIndex (2, 3, 6), true, ((mkRat (12667) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [74, 51, 110, 93, 57, 60], ⟨areaIndex (0, 1, 9), false, ((mkRat (872753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [75, 43, 40, 144, 6, 130], ⟨areaIndex (0, 3, 6), false, ((mkRat (421309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [75, 43, 40, 144, 26, 92, 31], ⟨areaIndex (1, 4, 6), true, ((mkRat (6179) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [77, 94, 51, 42, 62, 68], ⟨areaIndex (0, 4, 9), false, ((mkRat (838373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [77, 94, 51, 42, 43, 107, 108], ⟨areaIndex (5, 6, 9), true, ((mkRat (98357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 5, 8, true⟩, [78, 54, 50, 48, 139, 108, 133], ⟨areaIndex (5, 8, 9), true, ((mkRat (3413) 20000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [27, 8, 129], ⟨areaIndex (0, 1, 2), true, ((mkRat (341387) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [36, 129, 100], ⟨areaIndex (0, 1, 6), true, ((mkRat (2931) 10000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [145, 134, 142], ⟨areaIndex (0, 1, 6), false, ((mkRat (583979) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [43, 141, 100], ⟨areaIndex (0, 3, 5), true, ((mkRat (76499) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [123, 13, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (336119) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [148, 136, 142], ⟨areaIndex (0, 4, 6), false, ((mkRat (535539) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [21, 22, 143], ⟨areaIndex (0, 7, 8), true, ((mkRat (65671) 200000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [22, 142, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (140439) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [144, 28, 98], ⟨areaIndex (1, 2, 3), true, ((mkRat (11989) 31250))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [144, 40, 43], ⟨areaIndex (2, 3, 5), true, ((mkRat (31267) 100000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [51, 140, 150], ⟨areaIndex (3, 5, 8), true, ((mkRat (374381) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [154, 1, 13, 0, 62], ⟨areaIndex (0, 1, 5), true, ((mkRat (109767) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [6, 13, 7, 154, 62], ⟨areaIndex (0, 2, 5), true, ((mkRat (151289) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [6, 15, 7, 114, 62], ⟨areaIndex (0, 2, 7), true, ((mkRat (209037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [121, 0, 92, 11, 62], ⟨areaIndex (1, 3, 8), true, ((mkRat (3611) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [121, 1, 34, 9, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (16891) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [42, 5, 137, 91, 148], ⟨areaIndex (1, 3, 9), true, ((mkRat (25409) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [43, 1, 36, 9, 98, 13, 156], ⟨areaIndex (1, 3, 5), true, ((mkRat (7613) 40000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [36, 17, 149, 1, 134, 13, 156], ⟨areaIndex (1, 5, 9), true, ((mkRat (171269) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [121, 142, 51, 115, 42, 22, 146], ⟨areaIndex (4, 8, 9), true, ((mkRat (4011) 25000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [168, 21, 43, 3, 36, 114, 131], ⟨areaIndex (1, 3, 6), true, ((mkRat (4917) 25000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [160, 21, 43, 164, 40, 114, 131], ⟨areaIndex (2, 3, 6), true, ((mkRat (70271) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [125, 21, 107, 114, 43, 15, 131], ⟨areaIndex (3, 4, 6), true, ((mkRat (5201) 25000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [154, 28, 43, 151, 141, 27, 72], ⟨areaIndex (0, 5, 6), true, ((mkRat (109781) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [120, 162, 15, 168, 114, 31, 62], ⟨areaIndex (1, 5, 7), true, ((mkRat (10407) 50000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [120, 152, 15, 171, 114, 147, 62], ⟨areaIndex (1, 6, 7), true, ((mkRat (55877) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [166, 163, 9, 27, 1, 160, 57], ⟨areaIndex (2, 4, 5), true, ((mkRat (127549) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [21, 161, 157, 43, 22, 138, 130], ⟨areaIndex (6, 7, 8), true, ((mkRat (142869) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [3, 51, 24, 165, 5, 49, 65], ⟨areaIndex (1, 7, 9), true, ((mkRat (6829) 40000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [15, 51, 24, 121, 17, 49, 65], ⟨areaIndex (4, 7, 9), true, ((mkRat (168841) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [166, 174, 9, 36, 1, 43, 57], ⟨areaIndex (4, 5, 6), true, ((mkRat (101511) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [120, 174, 15, 43, 114, 181, 62], ⟨areaIndex (5, 6, 7), true, ((mkRat (28661) 200000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 2 3), [151, 46, 159, 21, 6, 176, 57], ⟨areaIndex (2, 6, 7), true, ((mkRat (156909) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 4 7 8), [53, 142, 157, 136, 155, 54, 67], ⟨areaIndex (6, 8, 9), true, ((mkRat (7057) 62500))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 170, 166, 158, 1, 51, 62], ⟨areaIndex (1, 8, 9), true, ((mkRat (174469) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [36, 162, 174], ⟨areaIndex (0, 1, 6), true, ((mkRat (78137) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [177, 163, 13], ⟨areaIndex (0, 2, 4), true, ((mkRat (185919) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [43, 141, 174], ⟨areaIndex (0, 3, 5), true, ((mkRat (39879) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [181, 13, 174], ⟨areaIndex (0, 4, 6), true, ((mkRat (76073) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [135, 189, 21], ⟨areaIndex (0, 4, 7), true, ((mkRat (699421) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [174, 21, 182], ⟨areaIndex (0, 5, 7), true, ((mkRat (173043) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [21, 22, 178], ⟨areaIndex (0, 7, 8), true, ((mkRat (328869) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [22, 142, 184], ⟨areaIndex (0, 8, 9), true, ((mkRat (30079) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [172, 28, 171], ⟨areaIndex (1, 2, 3), true, ((mkRat (215111) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [50, 167, 179], ⟨areaIndex (1, 3, 7), true, ((mkRat (365361) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [172, 40, 43], ⟨areaIndex (2, 3, 5), true, ((mkRat (163271) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [42, 50, 180], ⟨areaIndex (3, 4, 7), true, ((mkRat (354841) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [42, 51, 170], ⟨areaIndex (3, 4, 8), true, ((mkRat (8661) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [57, 168, 188, 162, 190, 33, 197], ⟨areaIndex (4, 5, 7), true, ((mkRat (118579) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [57, 168, 188, 162, 155, 34, 198], ⟨areaIndex (4, 5, 8), true, ((mkRat (16709) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [57, 171, 141, 186, 17, 137, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (213219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [153, 36, 174, 162, 9, 166, 173], ⟨areaIndex (3, 4, 5), true, ((mkRat (260927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [153, 36, 174, 162, 17, 137, 201], ⟨areaIndex (4, 5, 9), true, ((mkRat (6813) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [62, 202, 13, 188, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (1739) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [62, 202, 13, 188, 6, 187], ⟨areaIndex (0, 2, 5), true, ((mkRat (39589) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [62, 202, 13, 188, 62], ⟨areaIndex (0, 3, 5), false, ((mkRat (159273) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [62, 202, 13, 188, 114, 67], ⟨areaIndex (0, 5, 7), false, ((mkRat (2323) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [62, 202, 13, 188, 57, 166], ⟨areaIndex (1, 3, 5), false, ((mkRat (449377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [206, 43, 174, 141, 3, 195, 175], ⟨areaIndex (1, 6, 7), true, ((mkRat (61231) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [206, 43, 174, 141, 5, 167, 169], ⟨areaIndex (1, 6, 9), true, ((mkRat (20953) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [206, 43, 174, 141, 190, 197, 199], ⟨areaIndex (4, 6, 7), true, ((mkRat (64983) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [206, 43, 174, 141, 17, 42, 203], ⟨areaIndex (4, 6, 9), true, ((mkRat (109597) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [65, 51, 193, 91, 1, 166, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (106299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 7, false⟩, [67, 199, 191, 13, 59, 33], ⟨areaIndex (1, 5, 7), false, ((mkRat (508959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [67, 211, 21, 189, 9, 114], ⟨areaIndex (0, 3, 6), true, ((mkRat (203721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 9, false⟩, [67, 211, 21, 189, 17, 24], ⟨areaIndex (0, 6, 9), true, ((mkRat (19347) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [148, 212, 216, 189, 148], ⟨areaIndex (0, 4, 6), false, ((mkRat (130611) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [148, 212, 216, 189, 192, 53, 56], ⟨areaIndex (6, 7, 8), true, ((mkRat (38667) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [74, 51, 185, 167, 57, 60], ⟨areaIndex (0, 1, 9), false, ((mkRat (872169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [75, 43, 40, 172, 6, 206], ⟨areaIndex (0, 3, 6), false, ((mkRat (50951) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 6, false⟩, [76, 180, 50, 42, 43, 181, 182], ⟨areaIndex (5, 6, 9), true, ((mkRat (100677) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [27, 205, 204], ⟨areaIndex (0, 1, 2), true, ((mkRat (90663) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [36, 204, 174], ⟨areaIndex (0, 1, 6), true, ((mkRat (314077) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [209, 223, 21], ⟨areaIndex (0, 1, 7), true, ((mkRat (44577) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [219, 210, 216], ⟨areaIndex (0, 1, 6), false, ((mkRat (35369) 62500))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [177, 205, 13], ⟨areaIndex (0, 2, 4), true, ((mkRat (75781) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [43, 215, 174], ⟨areaIndex (0, 3, 5), true, ((mkRat (203251) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [211, 189, 21], ⟨areaIndex (0, 4, 7), true, ((mkRat (722207) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [200, 13, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (35309) 100000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [21, 22, 218], ⟨areaIndex (0, 7, 8), true, ((mkRat (85167) 250000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [22, 216, 184], ⟨areaIndex (0, 8, 9), true, ((mkRat (302647) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [183, 28, 209], ⟨areaIndex (1, 2, 7), true, ((mkRat (17377) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [227, 1, 13, 0, 62], ⟨areaIndex (0, 1, 5), true, ((mkRat (5601) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [6, 228, 226, 114, 62], ⟨areaIndex (0, 2, 7), true, ((mkRat (1077) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [232, 31, 27, 33, 214], ⟨areaIndex (1, 2, 4), true, ((mkRat (593) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [198, 0, 166, 11, 62], ⟨areaIndex (1, 3, 8), true, ((mkRat (184909) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [198, 1, 34, 9, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (135659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [53, 1, 34, 228, 68], ⟨areaIndex (1, 4, 7), true, ((mkRat (93289) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 2, 3⟩), [196, 233, 27, 227, 208], ⟨areaIndex (0, 2, 5), true, ((mkRat (82763) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [42, 5, 213, 91, 148], ⟨areaIndex (1, 3, 9), true, ((mkRat (102357) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [235, 227, 31, 6, 27, 9, 57], ⟨areaIndex (2, 4, 5), true, ((mkRat (16861) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [43, 1, 36, 9, 171, 13, 217], ⟨areaIndex (1, 3, 5), true, ((mkRat (200917) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [36, 17, 221, 1, 210, 13, 217], ⟨areaIndex (1, 5, 9), true, ((mkRat (89379) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [198, 216, 51, 189, 42, 22, 220], ⟨areaIndex (4, 8, 9), true, ((mkRat (2701) 15625))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [242, 21, 43, 224, 36, 114, 207], ⟨areaIndex (1, 3, 6), true, ((mkRat (208221) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [196, 21, 43, 234, 40, 114, 207], ⟨areaIndex (2, 3, 6), true, ((mkRat (18577) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [202, 21, 181, 114, 43, 228, 207], ⟨areaIndex (3, 4, 6), true, ((mkRat (112463) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [227, 28, 43, 222, 215, 27, 72], ⟨areaIndex (0, 5, 6), true, ((mkRat (14513) 125000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [197, 233, 228, 242, 114, 31, 62], ⟨areaIndex (1, 5, 7), true, ((mkRat (111381) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [224, 51, 24, 236, 5, 49, 65], ⟨areaIndex (1, 7, 9), true, ((mkRat (173453) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [228, 51, 24, 198, 17, 49, 65], ⟨areaIndex (4, 7, 9), true, ((mkRat (172047) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [237, 248, 9, 36, 1, 43, 57], ⟨areaIndex (4, 5, 6), true, ((mkRat (102427) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [197, 248, 228, 43, 114, 252, 62], ⟨areaIndex (5, 6, 7), true, ((mkRat (37313) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 2 3), [222, 46, 194, 21, 6, 209, 57], ⟨areaIndex (2, 6, 7), true, ((mkRat (84831) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 4 7 8), [53, 216, 230, 212, 229, 54, 67], ⟨areaIndex (6, 8, 9), true, ((mkRat (121393) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 244, 237, 231, 1, 51, 62], ⟨areaIndex (1, 8, 9), true, ((mkRat (46867) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [36, 233, 248], ⟨areaIndex (0, 1, 6), true, ((mkRat (80281) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [209, 257, 21], ⟨areaIndex (0, 1, 7), true, ((mkRat (720279) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [241, 239, 13], ⟨areaIndex (0, 2, 4), true, ((mkRat (196707) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [43, 215, 248], ⟨areaIndex (0, 3, 5), true, ((mkRat (16513) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [252, 13, 248], ⟨areaIndex (0, 4, 6), true, ((mkRat (311531) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [211, 261, 21], ⟨areaIndex (0, 4, 7), true, ((mkRat (364723) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [248, 21, 253], ⟨areaIndex (0, 5, 7), true, ((mkRat (89589) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [22, 216, 255], ⟨areaIndex (0, 8, 9), true, ((mkRat (38891) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [246, 28, 245], ⟨areaIndex (1, 2, 3), true, ((mkRat (449837) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [50, 240, 250], ⟨areaIndex (1, 3, 7), true, ((mkRat (36881) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [51, 240, 256], ⟨areaIndex (1, 3, 8), true, ((mkRat (15313) 40000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [246, 40, 43], ⟨areaIndex (2, 3, 5), true, ((mkRat (41827) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [42, 50, 251], ⟨areaIndex (3, 4, 7), true, ((mkRat (358047) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [42, 51, 244], ⟨areaIndex (3, 4, 8), true, ((mkRat (22429) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [57, 242, 260, 233, 262, 238, 269], ⟨areaIndex (4, 5, 7), true, ((mkRat (250761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [57, 242, 260, 233, 229, 34, 270], ⟨areaIndex (4, 5, 8), true, ((mkRat (87519) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [57, 245, 215, 257, 17, 213, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (4417) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [225, 36, 248, 233, 9, 237, 247], ⟨areaIndex (3, 4, 5), true, ((mkRat (268917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [225, 36, 248, 233, 17, 213, 273], ⟨areaIndex (4, 5, 9), true, ((mkRat (56389) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [62, 274, 13, 260, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (56307) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [62, 274, 13, 260, 6, 259], ⟨areaIndex (0, 2, 5), true, ((mkRat (17261) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [62, 274, 13, 260, 62], ⟨areaIndex (0, 3, 5), false, ((mkRat (314551) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [62, 274, 13, 260, 114, 67], ⟨areaIndex (0, 5, 7), false, ((mkRat (143253) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [62, 274, 13, 260, 62], ⟨areaIndex (3, 4, 5), false, ((mkRat (242597) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [278, 43, 248, 215, 258, 266, 249], ⟨areaIndex (1, 6, 7), true, ((mkRat (323263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [278, 43, 248, 215, 5, 240, 243], ⟨areaIndex (1, 6, 9), true, ((mkRat (1341) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [278, 43, 248, 215, 262, 269, 271], ⟨areaIndex (4, 6, 7), true, ((mkRat (13653) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [278, 43, 248, 215, 17, 42, 275], ⟨areaIndex (4, 6, 9), true, ((mkRat (224771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [65, 51, 264, 91, 1, 237, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (106929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 7, false⟩, [67, 271, 263, 13, 59, 238], ⟨areaIndex (1, 5, 7), false, ((mkRat (494877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [67, 283, 21, 261, 9, 114], ⟨areaIndex (0, 3, 6), true, ((mkRat (206633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 9, false⟩, [67, 283, 21, 261, 17, 24], ⟨areaIndex (0, 6, 9), true, ((mkRat (97437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [148, 284, 288, 261, 148], ⟨areaIndex (0, 4, 6), false, ((mkRat (103233) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [148, 284, 288, 261, 230, 53, 56], ⟨areaIndex (6, 7, 8), true, ((mkRat (797) 5000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [74, 51, 256, 240, 57, 60], ⟨areaIndex (0, 1, 9), false, ((mkRat (174413) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [75, 43, 40, 246, 6, 278], ⟨areaIndex (0, 3, 6), false, ((mkRat (4023) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 6, false⟩, [76, 251, 50, 42, 43, 252, 253], ⟨areaIndex (5, 6, 9), true, ((mkRat (101573) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [27, 277, 276], ⟨areaIndex (0, 1, 2), true, ((mkRat (23639) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [36, 276, 248], ⟨areaIndex (0, 1, 6), true, ((mkRat (160859) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [281, 295, 21], ⟨areaIndex (0, 1, 7), true, ((mkRat (737981) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [291, 282, 288], ⟨areaIndex (0, 1, 6), false, ((mkRat (140017) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [241, 277, 13], ⟨areaIndex (0, 2, 4), true, ((mkRat (200249) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [43, 287, 248], ⟨areaIndex (0, 3, 5), true, ((mkRat (415737) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [283, 261, 21], ⟨areaIndex (0, 4, 7), true, ((mkRat (11654) 15625))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [272, 13, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (180519) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [21, 22, 290], ⟨areaIndex (0, 7, 8), true, ((mkRat (1727) 5000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [22, 288, 255], ⟨areaIndex (0, 8, 9), true, ((mkRat (31183) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [254, 28, 281], ⟨areaIndex (1, 2, 7), true, ((mkRat (23437) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [6, 300, 298, 114, 62], ⟨areaIndex (0, 2, 7), true, ((mkRat (14127) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [304, 31, 27, 238, 286], ⟨areaIndex (1, 2, 4), true, ((mkRat (127641) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [270, 1, 34, 9, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (137081) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [53, 1, 34, 300, 68], ⟨areaIndex (1, 4, 7), true, ((mkRat (23999) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [242, 13, 31, 299, 280], ⟨areaIndex (0, 1, 5), true, ((mkRat (118197) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [268, 13, 241, 299, 280], ⟨areaIndex (0, 2, 5), true, ((mkRat (44929) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [42, 5, 285, 91, 148], ⟨areaIndex (1, 3, 9), true, ((mkRat (25627) 250000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [306, 299, 31, 6, 27, 9, 57], ⟨areaIndex (2, 4, 5), true, ((mkRat (139741) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [43, 1, 36, 9, 245, 13, 289], ⟨areaIndex (1, 3, 5), true, ((mkRat (205441) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [36, 17, 293, 1, 282, 13, 289], ⟨areaIndex (1, 5, 9), true, ((mkRat (91) 500))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [270, 288, 51, 261, 42, 22, 292], ⟨areaIndex (4, 8, 9), true, ((mkRat (11277) 62500))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [313, 21, 43, 296, 36, 114, 279], ⟨areaIndex (1, 3, 6), true, ((mkRat (26973) 125000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [268, 21, 43, 305, 40, 114, 279], ⟨areaIndex (2, 3, 6), true, ((mkRat (153659) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [274, 21, 252, 114, 43, 300, 279], ⟨areaIndex (3, 4, 6), true, ((mkRat (58429) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [299, 28, 43, 294, 287, 27, 72], ⟨areaIndex (0, 5, 6), true, ((mkRat (29853) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [269, 309, 300, 313, 114, 31, 62], ⟨areaIndex (1, 5, 7), true, ((mkRat (46711) 200000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [296, 51, 24, 267, 5, 49, 65], ⟨areaIndex (1, 7, 9), true, ((mkRat (88569) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [300, 51, 24, 270, 17, 49, 65], ⟨areaIndex (4, 7, 9), true, ((mkRat (10973) 62500))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [307, 319, 9, 36, 1, 43, 57], ⟨areaIndex (4, 5, 6), true, ((mkRat (51523) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [269, 319, 300, 43, 114, 323, 62], ⟨areaIndex (5, 6, 7), true, ((mkRat (38321) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 2 3), [294, 46, 265, 21, 6, 281, 57], ⟨areaIndex (2, 6, 7), true, ((mkRat (88711) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 4 7 8), [53, 288, 302, 284, 301, 54, 67], ⟨areaIndex (6, 8, 9), true, ((mkRat (125319) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 315, 307, 303, 1, 51, 62], ⟨areaIndex (1, 8, 9), true, ((mkRat (12199) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [36, 309, 319], ⟨areaIndex (0, 1, 6), true, ((mkRat (330609) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [281, 328, 21], ⟨areaIndex (0, 1, 7), true, ((mkRat (93359) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [312, 310, 13], ⟨areaIndex (0, 2, 4), true, ((mkRat (412457) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [43, 287, 319], ⟨areaIndex (0, 3, 5), true, ((mkRat (83809) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [323, 13, 319], ⟨areaIndex (0, 4, 6), true, ((mkRat (157729) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [283, 332, 21], ⟨areaIndex (0, 4, 7), true, ((mkRat (749783) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [319, 21, 324], ⟨areaIndex (0, 5, 7), true, ((mkRat (5714) 15625))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [22, 288, 326], ⟨areaIndex (0, 8, 9), true, ((mkRat (78939) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [317, 28, 316], ⟨areaIndex (1, 2, 3), true, ((mkRat (462443) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [50, 311, 321], ⟨areaIndex (1, 3, 7), true, ((mkRat (186323) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [51, 311, 327], ⟨areaIndex (1, 3, 8), true, ((mkRat (97673) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [317, 40, 43], ⟨areaIndex (2, 3, 5), true, ((mkRat (339659) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [42, 50, 322], ⟨areaIndex (3, 4, 7), true, ((mkRat (11299) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [42, 51, 315], ⟨areaIndex (3, 4, 8), true, ((mkRat (11451) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [57, 313, 331, 309, 333, 308, 340], ⟨areaIndex (4, 5, 7), true, ((mkRat (2617) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [57, 313, 331, 309, 301, 34, 341], ⟨areaIndex (4, 5, 8), true, ((mkRat (5637) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [57, 316, 287, 328, 17, 285, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (56391) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [297, 36, 319, 309, 9, 307, 318], ⟨areaIndex (3, 4, 5), true, ((mkRat (274031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [297, 36, 319, 309, 17, 285, 344], ⟨areaIndex (4, 5, 9), true, ((mkRat (229449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [62, 345, 13, 331, 6, 330], ⟨areaIndex (0, 2, 5), true, ((mkRat (183131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [62, 345, 13, 331, 62], ⟨areaIndex (0, 3, 5), false, ((mkRat (155997) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [62, 345, 13, 331, 114, 67], ⟨areaIndex (0, 5, 7), false, ((mkRat (568059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [62, 345, 13, 331, 62], ⟨areaIndex (3, 4, 5), false, ((mkRat (239487) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [348, 43, 319, 287, 329, 337, 320], ⟨areaIndex (1, 6, 7), true, ((mkRat (168339) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [348, 43, 319, 287, 5, 311, 314], ⟨areaIndex (1, 6, 9), true, ((mkRat (54247) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [348, 43, 319, 287, 333, 340, 342], ⟨areaIndex (4, 6, 7), true, ((mkRat (88389) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [348, 43, 319, 287, 17, 42, 346], ⟨areaIndex (4, 6, 9), true, ((mkRat (113879) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [65, 51, 335, 91, 1, 307, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (13451) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 7, false⟩, [67, 342, 334, 13, 59, 308], ⟨areaIndex (1, 5, 7), false, ((mkRat (97097) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [67, 353, 21, 332, 9, 114], ⟨areaIndex (0, 3, 6), true, ((mkRat (208213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 9, false⟩, [67, 353, 21, 332, 17, 24], ⟨areaIndex (0, 6, 9), true, ((mkRat (97817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 4, false⟩, [148, 354, 358, 332, 148], ⟨areaIndex (0, 4, 6), false, ((mkRat (256399) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [148, 354, 358, 332, 302, 53, 56], ⟨areaIndex (6, 7, 8), true, ((mkRat (5049) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [74, 51, 327, 311, 57, 60], ⟨areaIndex (0, 1, 9), false, ((mkRat (872043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [75, 43, 40, 317, 6, 348], ⟨areaIndex (0, 3, 6), false, ((mkRat (398903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 6, false⟩, [76, 322, 50, 42, 43, 323, 324], ⟨areaIndex (5, 6, 9), true, ((mkRat (5109) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [27, 347, 309], ⟨areaIndex (0, 1, 2), true, ((mkRat (49291) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [351, 328, 21], ⟨areaIndex (0, 1, 7), true, ((mkRat (760287) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [361, 352, 358], ⟨areaIndex (0, 1, 6), false, ((mkRat (278619) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [312, 347, 13], ⟨areaIndex (0, 2, 4), true, ((mkRat (6498) 15625))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [43, 357, 319], ⟨areaIndex (0, 3, 5), true, ((mkRat (673) 1600))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [353, 332, 21], ⟨areaIndex (0, 4, 7), true, ((mkRat (381007) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [343, 13, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (22899) 62500))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [21, 22, 360], ⟨areaIndex (0, 7, 8), true, ((mkRat (21723) 62500))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [22, 358, 326], ⟨areaIndex (0, 8, 9), true, ((mkRat (39517) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [325, 28, 351], ⟨areaIndex (1, 2, 7), true, ((mkRat (6071) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [6, 369, 367, 114, 62], ⟨areaIndex (0, 2, 7), true, ((mkRat (116769) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [373, 31, 27, 308, 356], ⟨areaIndex (1, 2, 4), true, ((mkRat (26937) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [341, 1, 34, 9, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (137947) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [53, 1, 34, 369, 68], ⟨areaIndex (1, 4, 7), true, ((mkRat (19569) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [313, 13, 31, 368, 350], ⟨areaIndex (0, 1, 5), true, ((mkRat (3039) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [339, 13, 312, 368, 350], ⟨areaIndex (0, 2, 5), true, ((mkRat (188667) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [375, 368, 31, 6, 27, 9, 57], ⟨areaIndex (2, 4, 5), true, ((mkRat (4479) 31250))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [43, 1, 36, 9, 316, 13, 359], ⟨areaIndex (1, 3, 5), true, ((mkRat (208161) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [36, 17, 363, 1, 352, 13, 359], ⟨areaIndex (1, 5, 9), true, ((mkRat (91873) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [341, 358, 51, 332, 42, 22, 362], ⟨areaIndex (4, 8, 9), true, ((mkRat (92541) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [381, 21, 43, 365, 36, 114, 349], ⟨areaIndex (1, 3, 6), true, ((mkRat (110881) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [339, 21, 43, 374, 40, 114, 349], ⟨areaIndex (2, 3, 6), true, ((mkRat (157053) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [345, 21, 323, 114, 43, 369, 349], ⟨areaIndex (3, 4, 6), true, ((mkRat (239657) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [368, 28, 43, 364, 357, 27, 72], ⟨areaIndex (0, 5, 6), true, ((mkRat (61053) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [340, 378, 369, 381, 114, 31, 62], ⟨areaIndex (1, 5, 7), true, ((mkRat (240643) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [365, 51, 24, 338, 5, 49, 65], ⟨areaIndex (1, 7, 9), true, ((mkRat (45021) 250000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [369, 51, 24, 341, 17, 49, 65], ⟨areaIndex (4, 7, 9), true, ((mkRat (44471) 250000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [1, 50, 377, 91, 365, 42, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (51543) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [376, 387, 9, 36, 1, 43, 57], ⟨areaIndex (4, 5, 6), true, ((mkRat (103521) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [340, 387, 369, 43, 114, 392, 62], ⟨areaIndex (5, 6, 7), true, ((mkRat (19549) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [341, 387, 370, 43, 11, 392, 62], ⟨areaIndex (5, 6, 8), true, ((mkRat (76013) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 2 3), [364, 46, 336, 21, 6, 351, 57], ⟨areaIndex (2, 6, 7), true, ((mkRat (36867) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 4 7 8), [53, 358, 371, 354, 370, 54, 67], ⟨areaIndex (6, 8, 9), true, ((mkRat (127463) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 383, 376, 372, 1, 51, 62], ⟨areaIndex (1, 8, 9), true, ((mkRat (799) 4000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [36, 378, 387], ⟨areaIndex (0, 1, 6), true, ((mkRat (168333) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [351, 398, 21], ⟨areaIndex (0, 1, 7), true, ((mkRat (95793) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [380, 379, 13], ⟨areaIndex (0, 2, 4), true, ((mkRat (84999) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [43, 357, 387], ⟨areaIndex (0, 3, 5), true, ((mkRat (423319) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [392, 13, 387], ⟨areaIndex (0, 4, 6), true, ((mkRat (318627) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [353, 402, 21], ⟨areaIndex (0, 4, 7), true, ((mkRat (765183) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [387, 21, 393], ⟨areaIndex (0, 5, 7), true, ((mkRat (185749) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [22, 358, 396], ⟨areaIndex (0, 8, 9), true, ((mkRat (7957) 25000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [385, 28, 384], ⟨areaIndex (1, 2, 3), true, ((mkRat (94363) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [50, 391, 389], ⟨areaIndex (1, 3, 7), true, ((mkRat (37617) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [51, 391, 397], ⟨areaIndex (1, 3, 8), true, ((mkRat (98959) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [385, 40, 43], ⟨areaIndex (2, 3, 5), true, ((mkRat (343053) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [42, 50, 390], ⟨areaIndex (3, 4, 7), true, ((mkRat (90971) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [42, 51, 383], ⟨areaIndex (3, 4, 8), true, ((mkRat (185541) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [51, 48, 396], ⟨areaIndex (3, 6, 8), true, ((mkRat (313463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [57, 381, 401, 378, 403, 377, 410], ⟨areaIndex (4, 5, 7), true, ((mkRat (134549) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [57, 381, 401, 378, 370, 34, 411], ⟨areaIndex (4, 5, 8), true, ((mkRat (183711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [57, 384, 357, 398, 17, 355, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (5733) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [366, 36, 387, 378, 9, 376, 386], ⟨areaIndex (3, 4, 5), true, ((mkRat (138569) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [366, 36, 387, 378, 17, 355, 415], ⟨areaIndex (4, 5, 9), true, ((mkRat (29003) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [62, 416, 13, 401, 6, 400], ⟨areaIndex (0, 2, 5), true, ((mkRat (95133) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [62, 416, 13, 401, 62], ⟨areaIndex (0, 3, 5), false, ((mkRat (620881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [62, 416, 13, 401, 114, 67], ⟨areaIndex (0, 5, 7), false, ((mkRat (11301) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [62, 416, 13, 401, 62], ⟨areaIndex (3, 4, 5), false, ((mkRat (4747) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [62, 416, 13, 401, 371, 49, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (164189) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, true⟩, [62, 386, 402, 357, 64, 76], ⟨areaIndex (3, 6, 7), false, ((mkRat (105859) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [419, 43, 387, 357, 399, 407, 388], ⟨areaIndex (1, 6, 7), true, ((mkRat (346039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [419, 43, 387, 357, 5, 391, 382], ⟨areaIndex (1, 6, 9), true, ((mkRat (109323) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [419, 43, 387, 357, 403, 410, 413], ⟨areaIndex (4, 6, 7), true, ((mkRat (181023) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [419, 43, 387, 357, 17, 42, 417], ⟨areaIndex (4, 6, 9), true, ((mkRat (229643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [65, 51, 405, 91, 1, 376, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (54007) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [359, 392, 387, 13, 11, 411, 412], ⟨areaIndex (3, 5, 8), true, ((mkRat (404003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [359, 392, 387, 13, 91, 42, 48], ⟨areaIndex (3, 5, 9), true, ((mkRat (114623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 7, false⟩, [67, 413, 404, 13, 59, 377], ⟨areaIndex (1, 5, 7), false, ((mkRat (478143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [67, 426, 21, 402, 9, 114], ⟨areaIndex (0, 3, 6), true, ((mkRat (13093) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [67, 426, 21, 402, 67], ⟨areaIndex (0, 4, 6), false, ((mkRat (252347) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 9, false⟩, [67, 426, 21, 402, 17, 24], ⟨areaIndex (0, 6, 9), true, ((mkRat (24531) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [148, 427, 434, 402, 371, 53, 56], ⟨areaIndex (6, 7, 8), true, ((mkRat (16273) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [74, 51, 397, 391, 57, 60], ⟨areaIndex (0, 1, 9), false, ((mkRat (21799) 25000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [75, 43, 40, 385, 6, 419], ⟨areaIndex (0, 3, 6), false, ((mkRat (396839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 6, false⟩, [76, 390, 50, 42, 43, 392, 393], ⟨areaIndex (5, 6, 9), true, ((mkRat (12831) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 5, 8, true⟩, [423, 54, 50, 48, 429, 394, 422], ⟨areaIndex (5, 8, 9), true, ((mkRat (49609) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [27, 418, 378], ⟨areaIndex (0, 1, 2), true, ((mkRat (202413) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [424, 398, 21], ⟨areaIndex (0, 1, 7), true, ((mkRat (155141) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [436, 425, 434], ⟨areaIndex (0, 1, 6), false, ((mkRat (55519) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [380, 418, 13], ⟨areaIndex (0, 2, 4), true, ((mkRat (213297) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [43, 432, 387], ⟨areaIndex (0, 3, 5), true, ((mkRat (212297) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [426, 402, 21], ⟨areaIndex (0, 4, 7), true, ((mkRat (773673) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [414, 13, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (369711) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [21, 22, 435], ⟨areaIndex (0, 7, 8), true, ((mkRat (34873) 100000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [22, 434, 396], ⟨areaIndex (0, 8, 9), true, ((mkRat (318587) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [395, 28, 424], ⟨areaIndex (1, 2, 7), true, ((mkRat (311687) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [51, 430, 439], ⟨areaIndex (3, 5, 8), true, ((mkRat (406059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [6, 445, 443, 114, 62], ⟨areaIndex (0, 2, 7), true, ((mkRat (23881) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [449, 31, 27, 377, 431], ⟨areaIndex (1, 2, 4), true, ((mkRat (70139) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [411, 1, 34, 9, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (138479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [53, 1, 34, 445, 68], ⟨areaIndex (1, 4, 7), true, ((mkRat (99179) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [381, 13, 31, 444, 421], ⟨areaIndex (0, 1, 5), true, ((mkRat (24793) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [409, 13, 380, 444, 421], ⟨areaIndex (0, 2, 5), true, ((mkRat (195407) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [43, 1, 36, 9, 384, 13, 433], ⟨areaIndex (1, 3, 5), true, ((mkRat (42521) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [36, 17, 438, 1, 425, 13, 433], ⟨areaIndex (1, 5, 9), true, ((mkRat (11693) 62500))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [411, 434, 51, 402, 42, 22, 437], ⟨areaIndex (4, 8, 9), true, ((mkRat (9411) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 5), [452, 404, 31, 451, 27, 445, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (146273) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [457, 21, 43, 441, 36, 114, 420], ⟨areaIndex (1, 3, 6), true, ((mkRat (56553) 250000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [409, 21, 43, 451, 40, 114, 420], ⟨areaIndex (2, 3, 6), true, ((mkRat (39829) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [416, 21, 392, 114, 43, 445, 420], ⟨areaIndex (3, 4, 6), true, ((mkRat (30461) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [444, 28, 43, 440, 432, 27, 72], ⟨areaIndex (0, 5, 6), true, ((mkRat (24797) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [410, 455, 445, 457, 114, 31, 62], ⟨areaIndex (1, 5, 7), true, ((mkRat (247729) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [22, 430, 448, 43, 434, 450, 419], ⟨areaIndex (6, 8, 9), true, ((mkRat (64531) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [441, 51, 24, 408, 5, 49, 65], ⟨areaIndex (1, 7, 9), true, ((mkRat (182091) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [445, 51, 24, 411, 17, 49, 65], ⟨areaIndex (4, 7, 9), true, ((mkRat (44869) 250000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [1, 50, 454, 91, 441, 42, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (52429) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [453, 464, 9, 36, 1, 43, 57], ⟨areaIndex (4, 5, 6), true, ((mkRat (51923) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [410, 464, 445, 43, 114, 470, 62], ⟨areaIndex (5, 6, 7), true, ((mkRat (39647) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [411, 464, 446, 43, 11, 470, 62], ⟨areaIndex (5, 6, 8), true, ((mkRat (76921) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 2 3), [440, 46, 406, 21, 6, 424, 57], ⟨areaIndex (2, 6, 7), true, ((mkRat (94503) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 459, 453, 448, 1, 51, 62], ⟨areaIndex (1, 8, 9), true, ((mkRat (101377) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [36, 455, 464], ⟨areaIndex (0, 1, 6), true, ((mkRat (6819) 20000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [424, 475, 21], ⟨areaIndex (0, 1, 7), true, ((mkRat (779989) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [460, 456, 13], ⟨areaIndex (0, 2, 4), true, ((mkRat (10867) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [43, 432, 464], ⟨areaIndex (0, 3, 5), true, ((mkRat (426473) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [470, 13, 464], ⟨areaIndex (0, 4, 6), true, ((mkRat (320831) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [426, 479, 21], ⟨areaIndex (0, 4, 7), true, ((mkRat (775877) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [464, 21, 471], ⟨areaIndex (0, 5, 7), true, ((mkRat (375573) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [22, 434, 466], ⟨areaIndex (0, 8, 9), true, ((mkRat (160093) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [462, 28, 461], ⟨areaIndex (1, 2, 3), true, ((mkRat (7477) 15625))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [50, 469, 467], ⟨areaIndex (1, 3, 7), true, ((mkRat (379949) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [51, 469, 474], ⟨areaIndex (1, 3, 8), true, ((mkRat (100153) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [462, 40, 43], ⟨areaIndex (2, 3, 5), true, ((mkRat (86329) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [42, 50, 468], ⟨areaIndex (3, 4, 7), true, ((mkRat (91369) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [42, 51, 459], ⟨areaIndex (3, 4, 8), true, ((mkRat (18711) 50000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [51, 48, 466], ⟨areaIndex (3, 6, 8), true, ((mkRat (157531) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [57, 457, 478, 455, 480, 454, 487], ⟨areaIndex (4, 5, 7), true, ((mkRat (276059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [57, 457, 478, 455, 446, 34, 488], ⟨areaIndex (4, 5, 8), true, ((mkRat (186691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [57, 461, 432, 475, 17, 428, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (116049) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [442, 36, 464, 455, 9, 453, 463], ⟨areaIndex (3, 4, 5), true, ((mkRat (69829) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [62, 493, 13, 478, 6, 477], ⟨areaIndex (0, 2, 5), true, ((mkRat (97893) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [62, 493, 13, 478, 62], ⟨areaIndex (0, 3, 5), false, ((mkRat (618703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [62, 493, 13, 478, 114, 67], ⟨areaIndex (0, 5, 7), false, ((mkRat (562941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [62, 493, 13, 478, 62], ⟨areaIndex (3, 4, 5), false, ((mkRat (235773) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [62, 493, 13, 478, 447, 49, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (41269) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 7, true⟩, [62, 463, 479, 432, 64, 76], ⟨areaIndex (3, 6, 7), false, ((mkRat (263683) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [495, 43, 464, 432, 476, 484, 465], ⟨areaIndex (1, 6, 7), true, ((mkRat (354231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [495, 43, 464, 432, 5, 469, 458], ⟨areaIndex (1, 6, 9), true, ((mkRat (27657) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [495, 43, 464, 432, 480, 487, 490], ⟨areaIndex (4, 6, 7), true, ((mkRat (369107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [65, 51, 482, 91, 1, 453, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (108283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [433, 470, 464, 13, 11, 488, 489], ⟨areaIndex (3, 5, 8), true, ((mkRat (81513) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [433, 470, 464, 13, 91, 42, 48], ⟨areaIndex (3, 5, 9), true, ((mkRat (115039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 7, false⟩, [67, 490, 481, 13, 59, 454], ⟨areaIndex (1, 5, 7), false, ((mkRat (1478) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [67, 502, 21, 479, 9, 114], ⟨areaIndex (0, 3, 6), true, ((mkRat (1683) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [67, 502, 21, 479, 67], ⟨areaIndex (0, 4, 6), false, ((mkRat (497633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 9, false⟩, [67, 502, 21, 479, 17, 24], ⟨areaIndex (0, 6, 9), true, ((mkRat (49169) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [148, 492, 509, 479, 447, 53, 56], ⟨areaIndex (6, 7, 8), true, ((mkRat (163797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [74, 51, 474, 469, 57, 60], ⟨areaIndex (0, 1, 9), false, ((mkRat (174341) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [75, 43, 40, 462, 6, 495], ⟨areaIndex (0, 3, 6), false, ((mkRat (6178) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 5, 8, true⟩, [499, 54, 50, 48, 504, 472, 498], ⟨areaIndex (5, 8, 9), true, ((mkRat (100283) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [27, 494, 455], ⟨areaIndex (0, 1, 2), true, ((mkRat (412751) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [500, 475, 21], ⟨areaIndex (0, 1, 7), true, ((mkRat (788181) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [511, 501, 509], ⟨areaIndex (0, 1, 6), false, ((mkRat (552111) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [460, 494, 13], ⟨areaIndex (0, 2, 4), true, ((mkRat (435059) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [43, 507, 464], ⟨areaIndex (0, 3, 5), true, ((mkRat (2671) 6250))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [502, 479, 21], ⟨areaIndex (0, 4, 7), true, ((mkRat (391469) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [491, 13, 19], ⟨areaIndex (0, 4, 8), true, ((mkRat (372691) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [21, 22, 510], ⟨areaIndex (0, 7, 8), true, ((mkRat (349797) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [22, 509, 466], ⟨areaIndex (0, 8, 9), true, ((mkRat (801) 2500))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [473, 28, 500], ⟨areaIndex (1, 2, 7), true, ((mkRat (636237) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [51, 505, 513], ⟨areaIndex (3, 5, 8), true, ((mkRat (81721) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [6, 519, 517, 114, 62], ⟨areaIndex (0, 2, 7), true, ((mkRat (121489) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [523, 31, 27, 454, 506], ⟨areaIndex (1, 2, 4), true, ((mkRat (144607) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [488, 1, 34, 9, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (69419) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [53, 1, 34, 519, 68], ⟨areaIndex (1, 4, 7), true, ((mkRat (100239) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [457, 13, 31, 518, 497], ⟨areaIndex (0, 1, 5), true, ((mkRat (15777) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [486, 13, 460, 518, 497], ⟨areaIndex (0, 2, 5), true, ((mkRat (200671) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [43, 1, 36, 9, 461, 13, 508], ⟨areaIndex (1, 3, 5), true, ((mkRat (216453) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [488, 509, 51, 479, 42, 22, 512], ⟨areaIndex (4, 8, 9), true, ((mkRat (190409) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 5), [526, 481, 31, 525, 27, 519, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (3743) 25000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [531, 21, 43, 515, 36, 114, 496], ⟨areaIndex (1, 3, 6), true, ((mkRat (57439) 250000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [486, 21, 43, 525, 40, 114, 496], ⟨areaIndex (2, 3, 6), true, ((mkRat (6439) 40000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [493, 21, 470, 114, 43, 519, 496], ⟨areaIndex (3, 4, 6), true, ((mkRat (49343) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [518, 28, 43, 514, 507, 27, 72], ⟨areaIndex (0, 5, 6), true, ((mkRat (125367) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [487, 529, 519, 531, 114, 31, 62], ⟨areaIndex (1, 5, 7), true, ((mkRat (126893) 500000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [22, 505, 522, 43, 509, 524, 495], ⟨areaIndex (6, 8, 9), true, ((mkRat (130397) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [515, 51, 24, 485, 5, 49, 65], ⟨areaIndex (1, 7, 9), true, ((mkRat (7351) 40000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [519, 51, 24, 488, 17, 49, 65], ⟨areaIndex (4, 7, 9), true, ((mkRat (180687) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [1, 50, 528, 91, 515, 42, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (6643) 62500))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [527, 537, 9, 36, 1, 43, 57], ⟨areaIndex (4, 5, 6), true, ((mkRat (52041) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [487, 537, 519, 43, 114, 543, 62], ⟨areaIndex (5, 6, 7), true, ((mkRat (80129) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 8), [488, 537, 520, 43, 11, 543, 62], ⟨areaIndex (5, 6, 8), true, ((mkRat (77601) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 2 3), [514, 46, 483, 21, 6, 500, 57], ⟨areaIndex (2, 6, 7), true, ((mkRat (48151) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 532, 527, 522, 1, 51, 62], ⟨areaIndex (1, 8, 9), true, ((mkRat (204863) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [27, 530, 529], ⟨areaIndex (0, 1, 2), true, ((mkRat (419887) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [36, 529, 537], ⟨areaIndex (0, 1, 6), true, ((mkRat (344583) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [500, 549, 21], ⟨areaIndex (0, 1, 7), true, ((mkRat (395907) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [533, 530, 13], ⟨areaIndex (0, 2, 4), true, ((mkRat (443391) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [43, 507, 537], ⟨areaIndex (0, 3, 5), true, ((mkRat (214371) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [543, 13, 537], ⟨areaIndex (0, 4, 6), true, ((mkRat (322449) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [502, 553, 21], ⟨areaIndex (0, 4, 7), true, ((mkRat (196139) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [537, 21, 544], ⟨areaIndex (0, 5, 7), true, ((mkRat (3029) 8000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [535, 28, 534], ⟨areaIndex (1, 2, 3), true, ((mkRat (483731) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [50, 542, 540], ⟨areaIndex (1, 3, 7), true, ((mkRat (383063) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [51, 542, 547], ⟨areaIndex (1, 3, 8), true, ((mkRat (404151) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [535, 40, 43], ⟨areaIndex (2, 3, 5), true, ((mkRat (13879) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [42, 50, 541], ⟨areaIndex (3, 4, 7), true, ((mkRat (366687) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [42, 51, 532], ⟨areaIndex (3, 4, 8), true, ((mkRat (376409) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [51, 48, 539], ⟨areaIndex (3, 6, 8), true, ((mkRat (316397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [57, 531, 552, 529, 554, 528, 560], ⟨areaIndex (4, 5, 7), true, ((mkRat (281991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 7, true⟩, [57, 534, 507, 549, 64, 73], ⟨areaIndex (3, 6, 7), false, ((mkRat (26297) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [57, 534, 507, 549, 17, 503, 42], ⟨areaIndex (4, 6, 9), true, ((mkRat (117149) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [516, 36, 537, 529, 9, 527, 536], ⟨areaIndex (3, 4, 5), true, ((mkRat (281439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [62, 566, 13, 552, 62], ⟨areaIndex (0, 3, 5), false, ((mkRat (30829) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [62, 566, 13, 552, 114, 67], ⟨areaIndex (0, 5, 7), false, ((mkRat (112177) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [62, 566, 13, 552, 521, 49, 53], ⟨areaIndex (5, 7, 8), true, ((mkRat (165927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [567, 43, 537, 507, 550, 557, 538], ⟨areaIndex (1, 6, 7), true, ((mkRat (361223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [567, 43, 537, 507, 554, 560, 563], ⟨areaIndex (4, 6, 7), true, ((mkRat (187507) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [508, 543, 537, 13, 11, 561, 562], ⟨areaIndex (3, 5, 8), true, ((mkRat (102623) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [508, 543, 537, 13, 91, 42, 48], ⟨areaIndex (3, 5, 9), true, ((mkRat (115403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 7, false⟩, [67, 563, 555, 13, 59, 528], ⟨areaIndex (1, 5, 7), false, ((mkRat (234523) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [67, 563, 555, 13, 62, 560], ⟨areaIndex (3, 4, 5), false, ((mkRat (468491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [67, 571, 21, 553, 9, 114], ⟨areaIndex (0, 3, 6), true, ((mkRat (8441) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [67, 571, 21, 553, 67], ⟨areaIndex (0, 4, 6), false, ((mkRat (245863) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 9, false⟩, [67, 571, 21, 553, 17, 24], ⟨areaIndex (0, 6, 9), true, ((mkRat (19699) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [148, 565, 578, 553, 521, 53, 56], ⟨areaIndex (6, 7, 8), true, ((mkRat (82383) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [75, 43, 40, 535, 6, 567], ⟨areaIndex (0, 3, 6), false, ((mkRat (196991) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [75, 43, 40, 535, 526, 527, 31], ⟨areaIndex (1, 4, 6), true, ((mkRat (27339) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 4, true⟩, [564, 54, 50, 48, 527, 581, 528], ⟨areaIndex (1, 4, 9), true, ((mkRat (27169) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 5, 8, true⟩, [564, 54, 50, 48, 572, 545, 569], ⟨areaIndex (5, 8, 9), true, ((mkRat (632) 3125))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [570, 549, 21], ⟨areaIndex (0, 1, 7), true, ((mkRat (399403) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [59, 570, 21], ⟨areaIndex (0, 1, 6), false, ((mkRat (545777) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [43, 576, 537], ⟨areaIndex (0, 3, 5), true, ((mkRat (26837) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [571, 553, 21], ⟨areaIndex (0, 4, 7), true, ((mkRat (790463) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [21, 22, 579], ⟨areaIndex (0, 7, 8), true, ((mkRat (175383) 500000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [22, 578, 539], ⟨areaIndex (0, 8, 9), true, ((mkRat (80473) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [546, 28, 570], ⟨areaIndex (1, 2, 7), true, ((mkRat (646827) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [51, 573, 583], ⟨areaIndex (3, 5, 8), true, ((mkRat (410643) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [6, 587, 551, 114, 62], ⟨areaIndex (0, 2, 7), true, ((mkRat (24693) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [590, 31, 27, 528, 574], ⟨areaIndex (1, 2, 4), true, ((mkRat (37031) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [561, 1, 34, 9, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (139089) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [53, 1, 34, 587, 68], ⟨areaIndex (1, 4, 7), true, ((mkRat (101101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [531, 13, 31, 586, 575], ⟨areaIndex (0, 1, 5), true, ((mkRat (64103) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [559, 13, 533, 586, 575], ⟨areaIndex (0, 2, 5), true, ((mkRat (103051) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [43, 1, 36, 9, 534, 13, 577], ⟨areaIndex (1, 3, 5), true, ((mkRat (54931) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [561, 578, 51, 553, 42, 22, 580], ⟨areaIndex (4, 8, 9), true, ((mkRat (192169) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 5), [593, 555, 31, 592, 27, 587, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (1907) 12500))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [598, 21, 43, 584, 36, 114, 568], ⟨areaIndex (1, 3, 6), true, ((mkRat (232903) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 4 8 9), [34, 24, 599, 584, 582, 588, 67], ⟨areaIndex (1, 8, 9), true, ((mkRat (8347) 40000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [559, 21, 43, 592, 40, 114, 568], ⟨areaIndex (2, 3, 6), true, ((mkRat (2539) 15625))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [566, 21, 543, 114, 43, 587, 568], ⟨areaIndex (3, 4, 6), true, ((mkRat (249381) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [586, 28, 43, 548, 576, 27, 72], ⟨areaIndex (0, 5, 6), true, ((mkRat (63269) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [560, 596, 587, 598, 114, 31, 62], ⟨areaIndex (1, 5, 7), true, ((mkRat (258929) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [22, 573, 589, 43, 578, 591, 567], ⟨areaIndex (6, 8, 9), true, ((mkRat (26311) 200000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [584, 51, 24, 558, 5, 49, 65], ⟨areaIndex (1, 7, 9), true, ((mkRat (185157) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [587, 51, 24, 561, 17, 49, 65], ⟨areaIndex (4, 7, 9), true, ((mkRat (36327) 200000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [1, 50, 595, 91, 584, 42, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (107497) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [594, 605, 9, 36, 1, 43, 57], ⟨areaIndex (4, 5, 6), true, ((mkRat (26069) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [560, 605, 587, 43, 114, 611, 62], ⟨areaIndex (5, 6, 7), true, ((mkRat (161627) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 2 3), [548, 46, 556, 21, 6, 570, 57], ⟨areaIndex (2, 6, 7), true, ((mkRat (195729) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [27, 597, 596], ⟨areaIndex (0, 1, 2), true, ((mkRat (106827) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [36, 596, 605], ⟨areaIndex (0, 1, 6), true, ((mkRat (10867) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [570, 615, 21], ⟨areaIndex (0, 1, 7), true, ((mkRat (801967) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [600, 597, 13], ⟨areaIndex (0, 2, 4), true, ((mkRat (225831) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [43, 576, 605], ⟨areaIndex (0, 3, 5), true, ((mkRat (430563) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [611, 13, 605], ⟨areaIndex (0, 4, 6), true, ((mkRat (161907) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [571, 619, 21], ⟨areaIndex (0, 4, 7), true, ((mkRat (197957) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [605, 21, 612], ⟨areaIndex (0, 5, 7), true, ((mkRat (76233) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [603, 28, 601], ⟨areaIndex (1, 2, 3), true, ((mkRat (488399) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [50, 610, 608], ⟨areaIndex (1, 3, 7), true, ((mkRat (192827) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [51, 610, 602], ⟨areaIndex (1, 3, 8), true, ((mkRat (102293) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [603, 40, 43], ⟨areaIndex (2, 3, 5), true, ((mkRat (21781) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [42, 50, 609], ⟨areaIndex (3, 4, 7), true, ((mkRat (73527) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [42, 51, 599], ⟨areaIndex (3, 4, 8), true, ((mkRat (378169) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [51, 48, 607], ⟨areaIndex (3, 6, 8), true, ((mkRat (63511) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [57, 598, 618, 596, 620, 595, 626], ⟨areaIndex (4, 5, 7), true, ((mkRat (287041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [585, 36, 605, 596, 9, 594, 604], ⟨areaIndex (3, 4, 5), true, ((mkRat (284263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [62, 630, 13, 618, 62], ⟨areaIndex (0, 3, 5), false, ((mkRat (153439) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [62, 630, 13, 618, 114, 67], ⟨areaIndex (0, 5, 7), false, ((mkRat (11163) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [631, 43, 605, 576, 616, 623, 606], ⟨areaIndex (1, 6, 7), true, ((mkRat (18367) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [631, 43, 605, 576, 620, 626, 629], ⟨areaIndex (4, 6, 7), true, ((mkRat (76029) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [577, 611, 605, 13, 11, 627, 628], ⟨areaIndex (3, 5, 8), true, ((mkRat (206491) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [577, 611, 605, 13, 91, 42, 48], ⟨areaIndex (3, 5, 9), true, ((mkRat (57857) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 7, false⟩, [67, 629, 621, 13, 59, 595], ⟨areaIndex (1, 5, 7), false, ((mkRat (7278) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [67, 629, 621, 13, 62, 626], ⟨areaIndex (3, 4, 5), false, ((mkRat (29111) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [67, 634, 21, 619, 9, 114], ⟨areaIndex (0, 3, 6), true, ((mkRat (8463) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [67, 634, 21, 619, 67], ⟨areaIndex (0, 4, 6), false, ((mkRat (97319) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 9, false⟩, [67, 634, 21, 619, 17, 24], ⟨areaIndex (0, 6, 9), true, ((mkRat (98627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 1, 7, false⟩, [67, 634, 21, 619, 59, 595], ⟨areaIndex (1, 6, 7), false, ((mkRat (111181) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [75, 43, 40, 603, 6, 631], ⟨areaIndex (0, 3, 6), false, ((mkRat (196053) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [633, 615, 21], ⟨areaIndex (0, 1, 7), true, ((mkRat (202021) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [59, 633, 21], ⟨areaIndex (0, 1, 6), false, ((mkRat (26983) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [43, 639, 605], ⟨areaIndex (0, 3, 5), true, ((mkRat (431113) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [634, 619, 21], ⟨areaIndex (0, 4, 7), true, ((mkRat (796959) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [22, 641, 607], ⟨areaIndex (0, 8, 9), true, ((mkRat (161591) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [613, 28, 633], ⟨areaIndex (1, 2, 7), true, ((mkRat (656069) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [6, 647, 617, 114, 62], ⟨areaIndex (0, 2, 7), true, ((mkRat (125381) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [649, 31, 27, 595, 637], ⟨areaIndex (1, 2, 4), true, ((mkRat (18897) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [627, 1, 34, 9, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (13929) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [53, 1, 34, 647, 68], ⟨areaIndex (1, 4, 7), true, ((mkRat (25461) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [598, 13, 31, 646, 638], ⟨areaIndex (0, 1, 5), true, ((mkRat (2599) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [625, 13, 600, 646, 638], ⟨areaIndex (0, 2, 5), true, ((mkRat (210789) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 7⟩), [46, 615, 601, 21, 642], ⟨areaIndex (0, 3, 6), true, ((mkRat (21349) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [43, 1, 36, 9, 601, 13, 640], ⟨areaIndex (1, 3, 5), true, ((mkRat (111321) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [627, 641, 51, 619, 42, 22, 643], ⟨areaIndex (4, 8, 9), true, ((mkRat (193981) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 5), [651, 621, 31, 650, 27, 647, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (155061) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [657, 21, 43, 644, 36, 114, 632], ⟨areaIndex (1, 3, 6), true, ((mkRat (59019) 250000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [625, 21, 43, 650, 40, 114, 632], ⟨areaIndex (2, 3, 6), true, ((mkRat (20523) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [630, 21, 611, 114, 43, 647, 632], ⟨areaIndex (3, 4, 6), true, ((mkRat (25229) 100000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [646, 28, 43, 614, 656, 27, 72], ⟨areaIndex (0, 5, 6), true, ((mkRat (127923) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [626, 654, 647, 657, 114, 31, 62], ⟨areaIndex (1, 5, 7), true, ((mkRat (52697) 200000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [22, 636, 648, 43, 641, 635, 631], ⟨areaIndex (6, 8, 9), true, ((mkRat (132867) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [644, 51, 24, 624, 5, 49, 65], ⟨areaIndex (1, 7, 9), true, ((mkRat (186553) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [647, 51, 24, 627, 17, 49, 65], ⟨areaIndex (4, 7, 9), true, ((mkRat (182441) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [1, 50, 653, 91, 644, 42, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (108551) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [652, 663, 9, 36, 1, 43, 57], ⟨areaIndex (4, 5, 6), true, ((mkRat (20899) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [626, 663, 647, 43, 114, 669, 62], ⟨areaIndex (5, 6, 7), true, ((mkRat (40739) 250000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 2 3), [614, 46, 622, 21, 6, 633, 57], ⟨areaIndex (2, 6, 7), true, ((mkRat (99401) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [36, 654, 663], ⟨areaIndex (0, 1, 6), true, ((mkRat (350873) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [633, 672, 21], ⟨areaIndex (0, 1, 7), true, ((mkRat (811213) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [659, 655, 13], ⟨areaIndex (0, 2, 4), true, ((mkRat (9177) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [43, 656, 663], ⟨areaIndex (0, 3, 5), true, ((mkRat (434413) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [669, 13, 663], ⟨areaIndex (0, 4, 6), true, ((mkRat (162709) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [634, 676, 21], ⟨areaIndex (0, 4, 7), true, ((mkRat (798563) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [663, 21, 670], ⟨areaIndex (0, 5, 7), true, ((mkRat (383879) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [50, 668, 666], ⟨areaIndex (1, 3, 7), true, ((mkRat (48513) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [661, 40, 43], ⟨areaIndex (2, 3, 5), true, ((mkRat (43773) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [42, 50, 667], ⟨areaIndex (3, 4, 7), true, ((mkRat (368441) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [42, 51, 658], ⟨areaIndex (3, 4, 8), true, ((mkRat (379981) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [51, 48, 665], ⟨areaIndex (3, 6, 8), true, ((mkRat (318867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [57, 657, 675, 654, 677, 653, 681], ⟨areaIndex (4, 5, 7), true, ((mkRat (291607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [645, 36, 663, 654, 9, 652, 662], ⟨areaIndex (3, 4, 5), true, ((mkRat (287083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [62, 685, 13, 675, 62], ⟨areaIndex (0, 3, 5), false, ((mkRat (76367) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [62, 685, 13, 675, 114, 67], ⟨areaIndex (0, 5, 7), false, ((mkRat (555419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [62, 685, 13, 675, 57, 652], ⟨areaIndex (1, 3, 5), false, ((mkRat (1627) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 3, true⟩, [686, 43, 663, 656, 686], ⟨areaIndex (0, 3, 6), false, ((mkRat (390013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [686, 43, 663, 656, 673, 679, 664], ⟨areaIndex (1, 6, 7), true, ((mkRat (93239) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [686, 43, 663, 656, 677, 681, 684], ⟨areaIndex (4, 6, 7), true, ((mkRat (192433) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [640, 669, 663, 13, 11, 682, 683], ⟨areaIndex (3, 5, 8), true, ((mkRat (103873) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [640, 669, 663, 13, 91, 42, 48], ⟨areaIndex (3, 5, 9), true, ((mkRat (58001) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 7, false⟩, [67, 684, 678, 13, 59, 653], ⟨areaIndex (1, 5, 7), false, ((mkRat (462381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [67, 684, 678, 13, 62, 681], ⟨areaIndex (3, 4, 5), false, ((mkRat (92579) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [67, 691, 21, 676, 67], ⟨areaIndex (0, 4, 6), false, ((mkRat (240937) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 9, false⟩, [67, 691, 21, 676, 17, 24], ⟨areaIndex (0, 6, 9), true, ((mkRat (49391) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 1, 7, false⟩, [67, 691, 21, 676, 59, 653], ⟨areaIndex (1, 6, 7), false, ((mkRat (554161) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [690, 672, 21], ⟨areaIndex (0, 1, 7), true, ((mkRat (816829) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [59, 690, 21], ⟨areaIndex (0, 1, 6), false, ((mkRat (133511) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [691, 676, 21], ⟨areaIndex (0, 4, 7), true, ((mkRat (200821) 250000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [22, 697, 665], ⟨areaIndex (0, 8, 9), true, ((mkRat (324649) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [671, 28, 690], ⟨areaIndex (1, 2, 7), true, ((mkRat (332379) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [6, 701, 674, 114, 62], ⟨areaIndex (0, 2, 7), true, ((mkRat (63539) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [703, 31, 27, 653, 694], ⟨areaIndex (1, 2, 4), true, ((mkRat (38547) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [682, 1, 34, 9, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (139497) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [53, 1, 34, 701, 68], ⟨areaIndex (1, 4, 7), true, ((mkRat (12821) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [657, 13, 31, 675, 695], ⟨areaIndex (0, 1, 5), true, ((mkRat (16501) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [43, 708, 36, 675, 688], ⟨areaIndex (0, 5, 6), true, ((mkRat (129507) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [680, 13, 659, 675, 695], ⟨areaIndex (0, 2, 5), true, ((mkRat (1727) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 7⟩), [46, 672, 660, 21, 698], ⟨areaIndex (0, 3, 6), true, ((mkRat (21627) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [43, 1, 36, 9, 660, 13, 696], ⟨areaIndex (1, 3, 5), true, ((mkRat (56359) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [682, 697, 51, 676, 42, 22, 689], ⟨areaIndex (4, 8, 9), true, ((mkRat (98007) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 5), [705, 678, 31, 704, 27, 701, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (157531) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [712, 21, 43, 699, 36, 114, 687], ⟨areaIndex (1, 3, 6), true, ((mkRat (239169) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [680, 21, 43, 704, 40, 114, 687], ⟨areaIndex (2, 3, 6), true, ((mkRat (82921) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [685, 21, 669, 114, 43, 701, 687], ⟨areaIndex (3, 4, 6), true, ((mkRat (127607) 500000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 8 9), [22, 693, 702, 43, 697, 692, 686], ⟨areaIndex (6, 8, 9), true, ((mkRat (134259) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [701, 51, 24, 682, 17, 49, 65], ⟨areaIndex (4, 7, 9), true, ((mkRat (36647) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [706, 709, 9, 36, 1, 43, 57], ⟨areaIndex (4, 5, 6), true, ((mkRat (52371) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [681, 709, 701, 43, 114, 720, 62], ⟨areaIndex (5, 6, 7), true, ((mkRat (164339) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [715, 711, 672], ⟨areaIndex (0, 1, 3), true, ((mkRat (100789) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [36, 700, 709], ⟨areaIndex (0, 1, 5), false, ((mkRat (311537) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [36, 708, 709], ⟨areaIndex (0, 1, 6), true, ((mkRat (70903) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [690, 724, 21], ⟨areaIndex (0, 1, 7), true, ((mkRat (820471) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [714, 710, 13], ⟨areaIndex (0, 2, 4), true, ((mkRat (233203) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [43, 711, 709], ⟨areaIndex (0, 3, 5), true, ((mkRat (438777) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [720, 13, 709], ⟨areaIndex (0, 4, 6), true, ((mkRat (327249) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [691, 728, 21], ⟨areaIndex (0, 4, 7), true, ((mkRat (161023) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [709, 21, 721], ⟨areaIndex (0, 5, 7), true, ((mkRat (193423) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [716, 28, 715], ⟨areaIndex (1, 2, 3), true, ((mkRat (498011) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [716, 40, 43], ⟨areaIndex (2, 3, 5), true, ((mkRat (175921) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [42, 50, 719], ⟨areaIndex (3, 4, 7), true, ((mkRat (73847) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [42, 51, 713], ⟨areaIndex (3, 4, 8), true, ((mkRat (191007) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [51, 48, 718], ⟨areaIndex (3, 6, 8), true, ((mkRat (320259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [57, 712, 727, 708, 729, 707, 733], ⟨areaIndex (4, 5, 7), true, ((mkRat (296149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [700, 36, 709, 708, 9, 706, 717], ⟨areaIndex (3, 4, 5), true, ((mkRat (57983) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [62, 737, 13, 727, 62], ⟨areaIndex (0, 3, 5), false, ((mkRat (76013) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [738, 43, 709, 711, 729, 733, 736], ⟨areaIndex (4, 6, 7), true, ((mkRat (24347) 62500))⟩⟩]⟩,
   ⟨[⟨.endpoint 726 (0, 2, 4) true, [((mkRat (-233203) 500000), []), (1, [1])]⟩,
    ⟨.endpoint 114 (0, 3, 7) true, [((mkRat (-193057) 500000), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 722 (0, 1, 3) false, [((mkRat (-100789) 125000), []), (1, [0])]⟩,
    ⟨.endpoint 729 (0, 4, 7) false, [((mkRat (-161023) 200000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 725 (0, 1, 7) false, [((mkRat (-820471) 1000000), []), (1, [0, 8])]⟩,
    ⟨.endpoint 38 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 731 (1, 2, 3) true, [((mkRat (-498011) 1000000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 733 (3, 4, 7) false, [((mkRat (-273847) 200000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 734 (3, 4, 8) false, [((mkRat (-691007) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 708 (0, 1, 5) false, [((mkRat (-16501) 125000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 723 (0, 1, 5) false, [((mkRat (311537) 1000000), []), (-1, [0, 4])]⟩,
    ⟨.endpoint 732 (2, 3, 5) true, [((mkRat (-175921) 500000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 46 (3, 6, 7) false, [((mkRat (-279) 1000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 724 (0, 1, 6) false, [((mkRat (-70903) 200000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 713 (4, 8, 9) false, [((mkRat (-98007) 500000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 719 (4, 7, 9) false, [((mkRat (-36647) 200000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 43 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 727 (0, 3, 5) true, [((mkRat (-438777) 1000000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 711 (0, 3, 6) true, [((mkRat (-21627) 100000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 13 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 730 (0, 5, 7) false, [((mkRat (-193423) 500000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 21 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 735 (3, 6, 8) false, [((mkRat (-320259) 1000000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 736 (4, 5, 7) true, [((mkRat (-296149) 1000000), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    ⟨.endpoint 739 (4, 6, 7) true, [((mkRat (-24347) 62500), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 712 (1, 3, 5) false, [((mkRat (-56359) 250000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 6 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 11 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 49 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 53 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 27 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 50 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 42 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 17 (0, 4, 9) false, [((mkRat (-347) 500), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 34 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩],
    [⟨0, 1, true, ((mkRat (233203) 500000))⟩,
    ⟨1, 9, true, ((mkRat (228859) 500000))⟩,
    ⟨2, 0, true, ((mkRat (100789) 125000))⟩,
    ⟨3, 8, true, ((mkRat (423841) 500000))⟩,
    ⟨4, 0, true, ((mkRat (820471) 1000000))⟩,
    ⟨5, 1, false, ((mkRat (466951) 500000))⟩,
    ⟨6, 1, false, ((mkRat (840039) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (251837) 500000))⟩,
    ⟨8, 10, true, ((mkRat (515853) 1000000))⟩,
    ⟨9, 4, true, ((mkRat (16501) 125000))⟩,
    ⟨10, 4, false, ((mkRat (189853) 500000))⟩,
    ⟨11, 5, true, ((mkRat (101797) 250000))⟩,
    ⟨12, 6, false, ((mkRat (644809) 1000000))⟩,
    ⟨12, 9, true, ((mkRat (506617) 1000000))⟩,
    ⟨13, 6, true, ((mkRat (70903) 200000))⟩,
    ⟨14, 13, false, ((mkRat (751443) 1000000))⟩,
    ⟨15, 13, false, ((mkRat (716001) 1000000))⟩,
    ⟨16, 7, false, ((mkRat (600593) 1000000))⟩,
    ⟨17, 5, true, ((mkRat (225763) 500000))⟩,
    ⟨18, 7, true, ((mkRat (250509) 1000000))⟩,
    ⟨19, 4, true, ((mkRat (134991) 1000000))⟩,
    ⟨20, 5, true, ((mkRat (227617) 500000))⟩,
    ⟨21, 7, true, ((mkRat (272603) 1000000))⟩,
    ⟨22, 6, false, ((mkRat (155609) 250000))⟩,
    ⟨23, 5, false, ((mkRat (724357) 1000000))⟩,
    ⟨24, 7, false, ((mkRat (536503) 1000000))⟩,
    ⟨25, 5, false, ((mkRat (693897) 1000000))⟩,
    ⟨26, 2, true, ((mkRat (110709) 1000000))⟩,
    ⟨27, 11, true, ((mkRat (751109) 1000000))⟩,
    ⟨3, 3, false, ((mkRat (9617) 25000))⟩,
    ⟨3, 8, true, ((mkRat (85223) 100000))⟩,
    ⟨28, 10, false, ((mkRat (175887) 200000))⟩,
    ⟨7, 9, true, ((mkRat (517803) 1000000))⟩,
    ⟨8, 10, true, ((mkRat (522571) 1000000))⟩,
    ⟨29, 9, false, ((mkRat (176349) 200000))⟩,
    ⟨30, 4, false, ((mkRat (2917) 8000))⟩,
    ⟨12, 9, true, ((mkRat (271471) 500000))⟩,
    ⟨31, 12, false, ((mkRat (109923) 125000))⟩,
    ⟨32, 13, true, ((mkRat (66301) 200000))⟩,
    ⟨15, 13, false, ((mkRat (357887) 500000))⟩,
    ⟨19, 4, true, ((mkRat (16917) 125000))⟩,
    ⟨20, 5, true, ((mkRat (18413) 40000))⟩,
    ⟨21, 7, true, ((mkRat (285481) 1000000))⟩,
    ⟨33, 12, true, ((mkRat (724829) 1000000))⟩,
    ⟨22, 6, false, ((mkRat (616177) 1000000))⟩,
    ⟨24, 7, false, ((mkRat (536409) 1000000))⟩,
    ⟨25, 5, false, ((mkRat (693691) 1000000))⟩,
    ⟨27, 11, true, ((mkRat (751853) 1000000))⟩,
    ⟨3, 3, false, ((mkRat (358943) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (106951) 125000))⟩,
    ⟨28, 10, false, ((mkRat (109923) 125000))⟩,
    ⟨34, 0, false, ((mkRat (19849) 20000))⟩,
    ⟨30, 4, false, ((mkRat (356699) 1000000))⟩,
    ⟨13, 6, true, ((mkRat (357211) 1000000))⟩,
    ⟨15, 13, false, ((mkRat (715599) 1000000))⟩,
    ⟨19, 4, true, ((mkRat (13581) 100000))⟩,
    ⟨20, 5, true, ((mkRat (230291) 500000))⟩,
    ⟨21, 7, true, ((mkRat (8967) 31250))⟩,
    ⟨22, 6, false, ((mkRat (615969) 1000000))⟩,
    ⟨24, 7, false, ((mkRat (268029) 500000))⟩,
    ⟨25, 5, false, ((mkRat (686883) 1000000))⟩],
    [((mkRat (820471) 1000000), (mkRat (19849) 20000)), ((mkRat (233203) 500000), (mkRat (840039) 1000000)), ((mkRat (110709) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (358943) 1000000)), ((mkRat (13581) 100000), (mkRat (356699) 1000000)), ((mkRat (230291) 500000), (mkRat (686883) 1000000)), ((mkRat (357211) 1000000), (mkRat (615969) 1000000)), ((mkRat (8967) 31250), (mkRat (268029) 500000)), ((mkRat (106951) 125000), 1), ((mkRat (271471) 500000), (mkRat (176349) 200000)), ((mkRat (522571) 1000000), (mkRat (109923) 125000)), ((mkRat (751853) 1000000), 1), ((mkRat (724829) 1000000), (mkRat (109923) 125000)), ((mkRat (66301) 200000), (mkRat (715599) 1000000))]⟩⟩

def bittt_node_rmpppmmmmmpmmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (2537075933) 113375000000)),
    .box (0, 4, 6) false ((mkRat (-82398366653) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-467969748143) 1000000000000)),
    .box (0, 8, 9) false ((mkRat (84321452879) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-32827392839) 200000000000)),
    .box (1, 5, 7) true ((mkRat (-15304644733) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-22666621383) 500000000000)),
    .box (1, 5, 9) true ((mkRat (38792613391) 500000000000)),
    .box (1, 6, 7) true ((mkRat (-72396777503) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-90296930339) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (66902848327) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (-1106893237) 25000000000)),
    .box (2, 5, 7) false ((mkRat (-119411986779) 500000000000)),
    .box (2, 5, 8) false ((mkRat (-108352125101) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-8109383627) 100000000000)),
    .box (2, 6, 7) false ((mkRat (20197248747) 1000000000000)),
    .box (2, 6, 9) false ((mkRat (1314968157) 40000000000)),
    .box (3, 4, 5) true ((mkRat (-49491971591) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-40352211800011) 453500000000000)),
    .box (3, 6, 8) false ((mkRat (-43145223743) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (74697902093011) 907000000000000)),
    .box (4, 5, 7) true ((mkRat (-59129895797) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-5388734497) 250000000000)),
    .box (4, 6, 7) true ((mkRat (-56473981961) 500000000000)),
    .box (4, 6, 9) true ((mkRat (56470151737) 1000000000000)),
    .box (5, 6, 7) true ((mkRat (12127904489) 250000000000)),
    .box (5, 6, 8) true ((mkRat (9825260577) 250000000000)),
    .box (5, 8, 9) false ((mkRat (5213593483) 200000000000)),
    .box (6, 8, 9) false ((mkRat (12460832617) 200000000000)),
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .capacity ⟨(1, 4, 5), [], 6, ((4, 5, 6), true)⟩ false ((mkRat (96801686487) 500000000000)),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (820471) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (11142816651) 100000000000))),
    (.floor (0, 1, 7) false, ((mkRat (87750193921) 125000000000))),
    (.floor (0, 1, 8) false, ((mkRat (428754350941) 1000000000000))),
    (.cost (0, 1, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (233203) 500000))),
    (.floor (0, 2, 5) true, ((mkRat (53704552073) 250000000000))),
    (.floor (0, 2, 7) true, ((mkRat (63307851613) 250000000000))),
    (.floor (0, 3, 4) true, ((mkRat (193996810193) 226750000000))),
    (.floor (0, 3, 5) true, ((mkRat (71888541449) 226750000000))),
    (.cost (0, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (468866367737) 1000000000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (26652832133) 125000000000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 5, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (19849) 20000))),
    (.cap (0, 1, 6) false .box, ((mkRat (12226368681) 20000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (19849) 20000))),
    (.cap (0, 1, 8) false .box, ((mkRat (2181861627) 2500000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (2181861627) 2500000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989704063) 1000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (67184761071) 100000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (942146687161) 1000000000000))),
    (.cap (0, 4, 6) false .box, ((mkRat (73660401) 125000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (474753197) 500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (809461671) 1000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (169710807) 200000000))),
    (.cap (0, 5, 7) false .box, ((mkRat (30657302349) 50000000000))),
    (.cap (0, 5, 9) false .box, ((mkRat (279506113011) 500000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (6505521107031) 9070000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (55664210473) 125000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (94081652377) 100000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (50230146663) 62500000000))),
    (.cap (1, 5, 7) true .box, ((mkRat (10336663079) 20000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (226548408450157) 453500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (174832413) 250000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (43707763359) 62500000000))),
    (.cap (3, 6, 7) false .box, ((mkRat (123903364851) 250000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (13255927641) 31250000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (11231971821) 31250000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [28, 8, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (209623) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [38, 2, 19], ⟨areaIndex (0, 1, 6), true, ((mkRat (74357) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [65, 53, 26], ⟨areaIndex (0, 3, 9), false, ((mkRat (570147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [10, 22, 12, 15, 67], ⟨areaIndex (0, 3, 6), true, ((mkRat (82889) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 9⟩), [18, 22, 15, 25, 67], ⟨areaIndex (0, 6, 9), true, ((mkRat (95301) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [32, 1, 36, 0, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (2929) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [31, 2, 38, 0, 59], ⟨areaIndex (1, 3, 5), true, ((mkRat (14177) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [30, 33, 28, 35, 76], ⟨areaIndex (1, 2, 4), true, ((mkRat (101103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [44, 0, 88, 13, 63], ⟨areaIndex (1, 3, 8), true, ((mkRat (313447) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [46, 0, 89, 86, 64], ⟨areaIndex (1, 3, 6), true, ((mkRat (74277) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [45, 13, 53, 10, 79], ⟨areaIndex (0, 3, 9), true, ((mkRat (51517) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [44, 1, 36, 10, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (2607) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [55, 3, 35, 24, 67], ⟨areaIndex (1, 7, 8), true, ((mkRat (24021) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 3, 4⟩), [45, 5, 37, 93, 69], ⟨areaIndex (1, 3, 9), true, ((mkRat (19729) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [45, 26, 53, 18, 85], ⟨areaIndex (4, 8, 9), true, ((mkRat (158711) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [46, 1, 38, 10, 92, 14, 66], ⟨areaIndex (1, 3, 5), true, ((mkRat (21643) 125000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [40, 22, 46, 9, 42, 12, 70], ⟨areaIndex (2, 3, 6), true, ((mkRat (30761) 250000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 5), [94, 21, 33, 93, 98, 18, 62], ⟨areaIndex (3, 4, 5), true, ((mkRat (201311) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [98, 87, 46, 5, 38, 93, 71], ⟨areaIndex (1, 3, 6), true, ((mkRat (179257) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [100, 87, 54, 93, 46, 18, 71], ⟨areaIndex (3, 4, 6), true, ((mkRat (184059) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [11, 29, 46, 83, 86, 28, 72], ⟨areaIndex (0, 5, 6), true, ((mkRat (58481) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 6 7), [49, 83, 22, 27, 12, 29, 74], ⟨areaIndex (0, 3, 6), true, ((mkRat (89743) 500000))⟩⟩,
    ⟨.relation (.six 1 2 3 5 6 7), [46, 30, 49, 28, 47, 29, 72], ⟨areaIndex (5, 6, 7), true, ((mkRat (16643) 125000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [43, 2, 16, 98, 12, 33, 63], ⟨areaIndex (1, 5, 7), true, ((mkRat (1119) 6250))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [45, 2, 18, 98, 93, 33, 63], ⟨areaIndex (1, 5, 9), true, ((mkRat (75623) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [10, 38, 14, 101, 11, 34, 59], ⟨areaIndex (3, 4, 5), true, ((mkRat (205657) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [45, 84, 18, 101, 93, 34, 63], ⟨areaIndex (1, 6, 9), true, ((mkRat (17301) 100000))⟩⟩,
    ⟨.relation (.six 3 5 0 1 6 7), [84, 47, 22, 98, 3, 46, 64], ⟨areaIndex (1, 6, 7), true, ((mkRat (48931) 200000))⟩⟩,
    ⟨.relation (.six 3 5 0 4 6 7), [15, 47, 22, 108, 16, 46, 64], ⟨areaIndex (4, 6, 7), true, ((mkRat (48079) 200000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [22, 48, 24, 46, 23, 47, 64], ⟨areaIndex (6, 7, 8), true, ((mkRat (115861) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [3, 53, 25, 91, 5, 51, 65], ⟨areaIndex (1, 7, 9), true, ((mkRat (8437) 50000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [16, 53, 25, 44, 18, 51, 65], ⟨areaIndex (4, 7, 9), true, ((mkRat (3291) 20000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 3 5), [98, 17, 11, 36, 2, 44, 58], ⟨areaIndex (4, 5, 8), true, ((mkRat (27427) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [94, 103, 10, 38, 1, 46, 58], ⟨areaIndex (4, 5, 6), true, ((mkRat (13031) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 8), [91, 103, 13, 38, 4, 46, 58], ⟨areaIndex (5, 6, 8), true, ((mkRat (2843) 20000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 9), [45, 103, 18, 46, 93, 116, 63], ⟨areaIndex (5, 6, 9), true, ((mkRat (97909) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [6, 111, 39, 22, 7, 49, 63], ⟨areaIndex (2, 6, 7), true, ((mkRat (87053) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 7 8), [95, 87, 24, 109, 4, 56, 60], ⟨areaIndex (6, 8, 9), true, ((mkRat (98041) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 97, 94, 26, 1, 53, 63], ⟨areaIndex (1, 8, 9), true, ((mkRat (177057) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [38, 2, 103], ⟨areaIndex (0, 1, 6), true, ((mkRat (32139) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [109, 62, 87], ⟨areaIndex (0, 1, 6), false, ((mkRat (302217) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [46, 104, 103], ⟨areaIndex (0, 3, 5), true, ((mkRat (48681) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [52, 93, 25], ⟨areaIndex (0, 3, 7), true, ((mkRat (98017) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [116, 14, 103], ⟨areaIndex (0, 4, 6), true, ((mkRat (31421) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [115, 14, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (73927) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [103, 22, 105], ⟨areaIndex (0, 5, 7), true, ((mkRat (171553) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [22, 23, 112], ⟨areaIndex (0, 7, 8), true, ((mkRat (301861) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [23, 87, 120], ⟨areaIndex (0, 8, 9), true, ((mkRat (143171) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [99, 29, 101], ⟨areaIndex (1, 2, 3), true, ((mkRat (395301) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [52, 96, 113], ⟨areaIndex (1, 3, 7), true, ((mkRat (72077) 200000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [99, 42, 46], ⟨areaIndex (2, 3, 5), true, ((mkRat (77261) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [45, 52, 114], ⟨areaIndex (3, 4, 7), true, ((mkRat (7011) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [45, 53, 97], ⟨areaIndex (3, 4, 8), true, ((mkRat (344711) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [53, 50, 120], ⟨areaIndex (3, 6, 8), true, ((mkRat (284041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [58, 98, 124, 2, 16, 35, 134], ⟨areaIndex (4, 5, 7), true, ((mkRat (226767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [58, 98, 124, 2, 127, 36, 135], ⟨areaIndex (4, 5, 8), true, ((mkRat (1253) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [58, 101, 104, 122, 127, 36, 135], ⟨areaIndex (4, 6, 8), true, ((mkRat (105563) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [58, 101, 104, 122, 18, 37, 45], ⟨areaIndex (4, 6, 9), true, ((mkRat (201553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [123, 38, 103, 2, 10, 94, 102], ⟨areaIndex (3, 4, 5), true, ((mkRat (251833) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [123, 38, 103, 2, 18, 37, 140], ⟨areaIndex (4, 5, 9), true, ((mkRat (205483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 7, 9, true⟩, [123, 38, 103, 2, 25, 113, 56], ⟨areaIndex (5, 7, 9), true, ((mkRat (13457) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [60, 110, 22, 122, 0, 125], ⟨areaIndex (0, 3, 6), true, ((mkRat (203849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 0, 4, false⟩, [62, 109, 87, 122, 1, 69], ⟨areaIndex (0, 4, 6), false, ((mkRat (23101) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [63, 141, 14, 124, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (113693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [63, 141, 14, 124, 63], ⟨areaIndex (0, 3, 5), false, ((mkRat (80609) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [63, 141, 14, 124, 125, 67], ⟨areaIndex (0, 5, 7), false, ((mkRat (290919) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 9, true⟩, [63, 141, 14, 124, 93, 69], ⟨areaIndex (0, 5, 9), false, ((mkRat (533537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [63, 141, 14, 124, 129, 51, 55], ⟨areaIndex (5, 7, 8), true, ((mkRat (29229) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [147, 46, 103, 144, 3, 132, 106], ⟨areaIndex (1, 6, 7), true, ((mkRat (287349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [147, 46, 103, 144, 5, 96, 107], ⟨areaIndex (1, 6, 9), true, ((mkRat (201131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [147, 46, 103, 144, 16, 134, 137], ⟨areaIndex (4, 6, 7), true, ((mkRat (316599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [147, 46, 103, 144, 18, 45, 142], ⟨areaIndex (4, 6, 9), true, ((mkRat (215229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [65, 53, 130, 93, 1, 94, 36], ⟨areaIndex (1, 4, 9), true, ((mkRat (104351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [145, 116, 103, 14, 13, 135, 136], ⟨areaIndex (3, 5, 8), true, ((mkRat (370329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [145, 116, 103, 14, 93, 45, 50], ⟨areaIndex (3, 5, 9), true, ((mkRat (113409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 7, false⟩, [67, 137, 128, 14, 60, 35], ⟨areaIndex (1, 5, 7), false, ((mkRat (100603) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [67, 153, 22, 126, 10, 125], ⟨areaIndex (0, 3, 6), true, ((mkRat (10677) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 9, false⟩, [67, 153, 22, 126, 18, 25], ⟨areaIndex (0, 6, 9), true, ((mkRat (98749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [69, 154, 160, 126, 129, 55, 57], ⟨areaIndex (6, 7, 8), true, ((mkRat (5839) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 5), 6, 2, 3, false⟩, [149, 118, 160, 103, 6, 133, 41], ⟨areaIndex (2, 3, 6), true, ((mkRat (66493) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [75, 53, 121, 96, 58, 61], ⟨areaIndex (0, 1, 9), false, ((mkRat (431457) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [77, 46, 42, 162, 6, 147], ⟨areaIndex (0, 3, 6), false, ((mkRat (387453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [77, 46, 42, 162, 90, 94, 33], ⟨areaIndex (1, 4, 6), true, ((mkRat (101461) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [79, 97, 53, 45, 63, 68], ⟨areaIndex (0, 4, 9), false, ((mkRat (834119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 5, 6, false⟩, [79, 97, 53, 45, 46, 116, 117], ⟨areaIndex (5, 6, 9), true, ((mkRat (12629) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 4, 8, true⟩, [80, 56, 52, 50, 135, 139, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (81199) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 5, 8, true⟩, [80, 56, 52, 50, 156, 117, 150], ⟨areaIndex (5, 8, 9), true, ((mkRat (46429) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (77532681797) 113375000000))⟩, ⟨.seed (.floor (1, 2, 4) true), ((mkRat (958192153) 10000000000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (217146550783) 500000000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [131, 73], ⟨areaIndex (2, 3, 4), true, ((mkRat (258893) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [28, 8, 146], ⟨areaIndex (0, 1, 2), true, ((mkRat (421511) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [38, 146, 103], ⟨areaIndex (0, 1, 6), true, ((mkRat (64731) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [151, 172, 22], ⟨areaIndex (0, 1, 7), true, ((mkRat (176001) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [163, 152, 160], ⟨areaIndex (0, 1, 6), false, ((mkRat (281517) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [46, 159, 103], ⟨areaIndex (0, 3, 5), true, ((mkRat (211751) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [153, 126, 22], ⟨areaIndex (0, 4, 7), true, ((mkRat (723809) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [138, 14, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (2741) 8000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [166, 154, 160], ⟨areaIndex (0, 4, 6), false, ((mkRat (520141) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [22, 23, 161], ⟨areaIndex (0, 7, 8), true, ((mkRat (13279) 40000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [119, 29, 151], ⟨areaIndex (1, 2, 7), true, ((mkRat (110891) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 5) 6), [162, 42, 46], ⟨areaIndex (2, 3, 5), true, ((mkRat (159493) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [45, 53, 168], ⟨areaIndex (3, 4, 8), true, ((mkRat (174199) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [52, 157, 143], ⟨areaIndex (3, 5, 7), true, ((mkRat (62813) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [53, 157, 169], ⟨areaIndex (3, 5, 8), true, ((mkRat (3137) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 5⟩), [175, 1, 14, 0, 63], ⟨areaIndex (0, 1, 5), true, ((mkRat (116893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [180, 33, 28, 35, 158], ⟨areaIndex (1, 2, 4), true, ((mkRat (14963) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [182, 0, 94, 13, 63], ⟨areaIndex (1, 3, 8), true, ((mkRat (95057) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [45, 0, 94, 93, 63], ⟨areaIndex (1, 3, 9), true, ((mkRat (104237) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [182, 1, 36, 10, 68], ⟨areaIndex (1, 3, 4), true, ((mkRat (138323) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [55, 1, 36, 176, 68], ⟨areaIndex (1, 4, 7), true, ((mkRat (23461) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [46, 1, 38, 10, 101, 14, 178], ⟨areaIndex (1, 3, 5), true, ((mkRat (201649) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [38, 18, 167, 1, 152, 14, 178], ⟨areaIndex (1, 5, 9), true, ((mkRat (178111) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [182, 160, 53, 126, 45, 23, 164], ⟨areaIndex (4, 8, 9), true, ((mkRat (186537) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [191, 22, 46, 173, 38, 125, 148], ⟨areaIndex (1, 3, 6), true, ((mkRat (8297) 40000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [181, 22, 46, 9, 42, 125, 148], ⟨areaIndex (2, 3, 6), true, ((mkRat (154129) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [141, 22, 116, 125, 46, 176, 148], ⟨areaIndex (3, 4, 6), true, ((mkRat (226191) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [175, 29, 46, 171, 159, 28, 72], ⟨areaIndex (0, 5, 6), true, ((mkRat (34313) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 6 7), [49, 185, 22, 191, 125, 38, 164], ⟨areaIndex (1, 5, 7), true, ((mkRat (113341) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [134, 172, 176, 194, 125, 165, 63], ⟨areaIndex (1, 6, 7), true, ((mkRat (9579) 31250))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [22, 184, 179, 46, 23, 183, 147], ⟨areaIndex (6, 7, 8), true, ((mkRat (74859) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [173, 53, 25, 187, 5, 51, 65], ⟨areaIndex (1, 7, 9), true, ((mkRat (17553) 100000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [176, 53, 25, 182, 18, 51, 65], ⟨areaIndex (4, 7, 9), true, ((mkRat (174343) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [189, 197, 10, 38, 1, 46, 58], ⟨areaIndex (4, 5, 6), true, ((mkRat (6751) 62500))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 8), [187, 197, 13, 38, 4, 46, 58], ⟨areaIndex (5, 6, 8), true, ((mkRat (78897) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [134, 197, 176, 46, 125, 203, 63], ⟨areaIndex (5, 6, 7), true, ((mkRat (79709) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 2 3 4), [6, 153, 170, 22, 7, 49, 63], ⟨areaIndex (2, 6, 7), true, ((mkRat (92779) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 4 7 8), [55, 160, 179, 154, 177, 56, 67], ⟨areaIndex (6, 8, 9), true, ((mkRat (1481) 12500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [38, 185, 197], ⟨areaIndex (0, 1, 6), true, ((mkRat (69429) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [199, 208, 22], ⟨areaIndex (0, 1, 7), true, ((mkRat (746673) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [46, 159, 197], ⟨areaIndex (0, 3, 5), true, ((mkRat (27737) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [203, 14, 197], ⟨areaIndex (0, 4, 6), true, ((mkRat (84567) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [153, 211, 22], ⟨areaIndex (0, 4, 7), true, ((mkRat (747867) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [67, 211, 22], ⟨areaIndex (4, 6, 7), false, ((mkRat (518239) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [197, 22, 205], ⟨areaIndex (0, 5, 7), true, ((mkRat (38967) 100000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [22, 23, 200], ⟨areaIndex (0, 7, 8), true, ((mkRat (167859) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [23, 160, 207], ⟨areaIndex (0, 8, 9), true, ((mkRat (310229) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [52, 188, 201], ⟨areaIndex (1, 3, 7), true, ((mkRat (372767) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 5, 6)), [195, 42, 46], ⟨areaIndex (2, 3, 5), true, ((mkRat (340129) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [45, 52, 202], ⟨areaIndex (3, 4, 7), true, ((mkRat (360343) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [45, 53, 193], ⟨areaIndex (3, 4, 8), true, ((mkRat (372537) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [53, 50, 207], ⟨areaIndex (3, 6, 8), true, ((mkRat (1903) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [58, 191, 210, 185, 212, 190, 219], ⟨areaIndex (4, 5, 7), true, ((mkRat (258119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [58, 194, 159, 208, 18, 155, 45], ⟨areaIndex (4, 6, 9), true, ((mkRat (221053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [174, 38, 197, 185, 10, 189, 196], ⟨areaIndex (3, 4, 5), true, ((mkRat (55007) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [174, 38, 197, 185, 18, 155, 223], ⟨areaIndex (4, 5, 9), true, ((mkRat (9039) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [60, 199, 22, 208, 0, 125], ⟨areaIndex (0, 3, 6), true, ((mkRat (26753) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 1, true⟩, [63, 224, 14, 210, 0, 1], ⟨areaIndex (0, 1, 5), true, ((mkRat (118799) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 2, false⟩, [63, 224, 14, 210, 6, 7], ⟨areaIndex (0, 2, 5), true, ((mkRat (217879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [63, 224, 14, 210, 63], ⟨areaIndex (0, 3, 5), false, ((mkRat (62167) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [63, 224, 14, 210, 125, 67], ⟨areaIndex (0, 5, 7), false, ((mkRat (279789) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 6, 7, true⟩, [63, 224, 14, 210, 22, 49, 213], ⟨areaIndex (5, 6, 7), false, ((mkRat (34183) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [63, 224, 14, 210, 215, 51, 55], ⟨areaIndex (5, 7, 8), true, ((mkRat (3209) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [229, 46, 197, 226, 209, 217, 198], ⟨areaIndex (1, 6, 7), true, ((mkRat (336723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [229, 46, 197, 226, 5, 188, 192], ⟨areaIndex (1, 6, 9), true, ((mkRat (27237) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [229, 46, 197, 226, 212, 219, 222], ⟨areaIndex (4, 6, 7), true, ((mkRat (11061) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [229, 46, 197, 226, 18, 45, 225], ⟨areaIndex (4, 6, 9), true, ((mkRat (228687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [65, 53, 216, 93, 1, 189, 36], ⟨areaIndex (1, 4, 9), true, ((mkRat (107923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 7, false⟩, [178, 203, 197, 14, 125, 219, 49], ⟨areaIndex (3, 5, 7), true, ((mkRat (40493) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 8, false⟩, [178, 203, 197, 14, 13, 220, 221], ⟨areaIndex (3, 5, 8), true, ((mkRat (6302) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [178, 203, 197, 14, 93, 45, 50], ⟨areaIndex (3, 5, 9), true, ((mkRat (364) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 7, false⟩, [67, 222, 214, 14, 60, 190], ⟨areaIndex (1, 5, 7), false, ((mkRat (224719) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [67, 222, 214, 14, 63, 219], ⟨areaIndex (3, 4, 5), false, ((mkRat (451307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [67, 235, 22, 211, 10, 125], ⟨areaIndex (0, 3, 6), true, ((mkRat (111737) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [67, 235, 22, 211, 67], ⟨areaIndex (0, 4, 6), false, ((mkRat (100511) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 9, false⟩, [67, 235, 22, 211, 18, 25], ⟨areaIndex (0, 6, 9), true, ((mkRat (50553) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [166, 236, 245, 211, 215, 55, 57], ⟨areaIndex (6, 7, 8), true, ((mkRat (31909) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 0, 3, true⟩, [77, 46, 42, 195, 6, 229], ⟨areaIndex (0, 3, 6), false, ((mkRat (37289) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [77, 46, 42, 195, 186, 189, 33], ⟨areaIndex (1, 4, 6), true, ((mkRat (13301) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 5, 6, false⟩, [78, 202, 52, 45, 46, 203, 205], ⟨areaIndex (5, 6, 9), true, ((mkRat (103829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 5, 8, true⟩, [80, 56, 52, 50, 239, 204, 232], ⟨areaIndex (5, 8, 9), true, ((mkRat (40873) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [28, 228, 227], ⟨areaIndex (0, 1, 2), true, ((mkRat (214839) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [38, 227, 197], ⟨areaIndex (0, 1, 6), true, ((mkRat (349051) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [233, 252, 22], ⟨areaIndex (0, 1, 7), true, ((mkRat (389387) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [46, 243, 197], ⟨areaIndex (0, 3, 5), true, ((mkRat (226863) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [235, 211, 22], ⟨areaIndex (0, 4, 7), true, ((mkRat (39261) 50000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [22, 23, 246], ⟨areaIndex (0, 7, 8), true, ((mkRat (69109) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [206, 29, 233], ⟨areaIndex (1, 2, 7), true, ((mkRat (615281) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [53, 240, 250], ⟨areaIndex (3, 5, 8), true, ((mkRat (82769) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [6, 255, 7, 125, 63], ⟨areaIndex (0, 2, 7), true, ((mkRat (5171) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 5, 7⟩), [257, 33, 28, 190, 241], ⟨areaIndex (1, 2, 4), true, ((mkRat (29347) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [220, 0, 189, 13, 63], ⟨areaIndex (1, 3, 8), true, ((mkRat (40583) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [55, 1, 36, 255, 68], ⟨areaIndex (1, 4, 7), true, ((mkRat (100899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 8⟩), [220, 33, 224, 36, 81], ⟨areaIndex (1, 3, 4), true, ((mkRat (70987) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [191, 14, 33, 254, 242], ⟨areaIndex (0, 1, 5), true, ((mkRat (135051) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 7, 9⟩), [236, 22, 211, 56, 213], ⟨areaIndex (0, 6, 9), true, ((mkRat (50871) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 5, 7⟩), [46, 233, 49, 38, 231], ⟨areaIndex (1, 3, 6), true, ((mkRat (41879) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [46, 1, 38, 10, 266, 14, 244], ⟨areaIndex (1, 3, 5), true, ((mkRat (214283) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 5 6 9), [38, 18, 249, 1, 234, 14, 244], ⟨areaIndex (1, 5, 9), true, ((mkRat (46991) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 8 9), [220, 265, 53, 211, 45, 23, 247], ⟨areaIndex (4, 8, 9), true, ((mkRat (41841) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [267, 22, 46, 253, 38, 125, 230], ⟨areaIndex (1, 3, 6), true, ((mkRat (230203) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 5 6), [218, 22, 46, 259, 42, 125, 230], ⟨areaIndex (2, 3, 6), true, ((mkRat (82329) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [224, 22, 203, 125, 46, 255, 230], ⟨areaIndex (3, 4, 6), true, ((mkRat (62973) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [254, 29, 46, 251, 243, 28, 72], ⟨areaIndex (0, 5, 6), true, ((mkRat (71759) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [219, 264, 255, 267, 125, 33, 63], ⟨areaIndex (1, 5, 7), true, ((mkRat (128011) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [219, 252, 255, 270, 125, 248, 63], ⟨areaIndex (1, 6, 7), true, ((mkRat (8797) 25000))⟩⟩,
    ⟨.relation (.six 3 5 0 6 7 8), [22, 258, 256, 46, 23, 238, 229], ⟨areaIndex (6, 7, 8), true, ((mkRat (162063) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [253, 53, 25, 261, 5, 51, 65], ⟨areaIndex (1, 7, 9), true, ((mkRat (92719) 500000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [255, 53, 25, 220, 18, 51, 65], ⟨areaIndex (4, 7, 9), true, ((mkRat (45697) 250000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [1, 52, 262, 93, 253, 45, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (26821) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [263, 273, 10, 38, 1, 46, 58], ⟨areaIndex (4, 5, 6), true, ((mkRat (109417) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [219, 273, 255, 46, 125, 280, 63], ⟨areaIndex (5, 6, 7), true, ((mkRat (21173) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [270, 243, 58], ⟨areaIndex (0, 1, 6), false, ((mkRat (538773) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [38, 264, 273], ⟨areaIndex (0, 1, 6), true, ((mkRat (371569) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [275, 283, 22], ⟨areaIndex (0, 1, 7), true, ((mkRat (816449) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [46, 243, 273], ⟨areaIndex (0, 3, 5), true, ((mkRat (57499) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [280, 14, 273], ⟨areaIndex (0, 4, 6), true, ((mkRat (69187) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [235, 286, 22], ⟨areaIndex (0, 4, 7), true, ((mkRat (792887) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [67, 286, 22], ⟨areaIndex (4, 6, 7), false, ((mkRat (127643) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [273, 22, 281], ⟨areaIndex (0, 5, 7), true, ((mkRat (202951) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [22, 23, 276], ⟨areaIndex (0, 7, 8), true, ((mkRat (348063) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [52, 279, 277], ⟨areaIndex (1, 3, 7), true, ((mkRat (192861) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [45, 52, 278], ⟨areaIndex (3, 4, 7), true, ((mkRat (92197) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [45, 53, 269], ⟨areaIndex (3, 4, 8), true, ((mkRat (79041) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [58, 267, 285, 264, 287, 262, 292], ⟨areaIndex (4, 5, 7), true, ((mkRat (143381) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [58, 270, 243, 283, 18, 237, 45], ⟨areaIndex (4, 6, 9), true, ((mkRat (58941) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [282, 38, 273, 264, 10, 263, 272], ⟨areaIndex (3, 4, 5), true, ((mkRat (2927) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [282, 38, 273, 264, 18, 237, 295], ⟨areaIndex (4, 5, 9), true, ((mkRat (241133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 0, 3, false⟩, [60, 275, 22, 283, 0, 125], ⟨areaIndex (0, 3, 6), true, ((mkRat (27959) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [63, 296, 14, 285, 63], ⟨areaIndex (0, 3, 5), false, ((mkRat (120801) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [63, 296, 14, 285, 125, 67], ⟨areaIndex (0, 5, 7), false, ((mkRat (542631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [63, 296, 14, 285, 58, 263], ⟨areaIndex (1, 3, 5), false, ((mkRat (185969) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 6, 7, true⟩, [63, 296, 14, 285, 22, 49, 288], ⟨areaIndex (5, 6, 7), false, ((mkRat (2063) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [299, 46, 273, 298, 284, 291, 274], ⟨areaIndex (1, 6, 7), true, ((mkRat (37313) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [299, 46, 273, 298, 5, 279, 268], ⟨areaIndex (1, 6, 9), true, ((mkRat (113749) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [299, 46, 273, 298, 287, 292, 294], ⟨areaIndex (4, 6, 7), true, ((mkRat (384181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [299, 46, 273, 298, 18, 45, 297], ⟨areaIndex (4, 6, 9), true, ((mkRat (240393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 3, 4, true⟩, [67, 294, 289, 14, 63, 292], ⟨areaIndex (3, 4, 5), false, ((mkRat (10839) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 4, 8, false⟩, [67, 294, 289, 14, 68, 82], ⟨areaIndex (4, 5, 8), false, ((mkRat (104837) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [67, 305, 22, 286, 10, 125], ⟨areaIndex (0, 3, 6), true, ((mkRat (2833) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [67, 305, 22, 286, 67], ⟨areaIndex (0, 4, 6), false, ((mkRat (236163) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 9, false⟩, [67, 305, 22, 286, 18, 25], ⟨areaIndex (0, 6, 9), true, ((mkRat (101857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 1, 7, false⟩, [67, 305, 22, 286, 60, 262], ⟨areaIndex (1, 6, 7), false, ((mkRat (523781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [166, 306, 311, 286, 290, 55, 57], ⟨areaIndex (6, 7, 8), true, ((mkRat (166509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 1, 4, true⟩, [77, 46, 42, 271, 260, 263, 33], ⟨areaIndex (1, 4, 6), true, ((mkRat (2803) 25000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [303, 283, 22], ⟨areaIndex (0, 1, 7), true, ((mkRat (837699) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [304, 283, 311], ⟨areaIndex (0, 1, 9), true, ((mkRat (175231) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 5) 6), [46, 309, 273], ⟨areaIndex (0, 3, 5), true, ((mkRat (231579) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [305, 286, 22], ⟨areaIndex (0, 4, 7), true, ((mkRat (205779) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [22, 23, 313], ⟨areaIndex (0, 7, 8), true, ((mkRat (352509) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [55, 1, 36, 318, 68], ⟨areaIndex (1, 4, 7), true, ((mkRat (105253) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 5, 8⟩), [293, 33, 296, 36, 308], ⟨areaIndex (1, 3, 4), true, ((mkRat (76279) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [267, 14, 33, 317, 307], ⟨areaIndex (0, 1, 5), true, ((mkRat (145313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [46, 322, 38, 317, 301], ⟨areaIndex (0, 5, 6), true, ((mkRat (152143) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 7⟩), [49, 283, 270, 22, 312], ⟨areaIndex (0, 3, 6), true, ((mkRat (47759) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 5, 7⟩), [46, 303, 49, 38, 302], ⟨areaIndex (1, 3, 6), true, ((mkRat (14699) 62500))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [46, 1, 38, 10, 325, 14, 310], ⟨areaIndex (1, 3, 5), true, ((mkRat (9323) 40000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 8), [321, 319, 293, 315, 36, 125, 67], ⟨areaIndex (1, 3, 8), true, ((mkRat (443707) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [326, 22, 46, 315, 38, 125, 300], ⟨areaIndex (1, 3, 6), true, ((mkRat (31339) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [296, 22, 280, 125, 46, 318, 300], ⟨areaIndex (3, 4, 6), true, ((mkRat (270293) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [292, 322, 318, 326, 125, 33, 63], ⟨areaIndex (1, 5, 7), true, ((mkRat (8901) 31250))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [292, 283, 318, 328, 125, 314, 63], ⟨areaIndex (1, 6, 7), true, ((mkRat (391383) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 1 7 9), [315, 53, 25, 327, 316, 51, 65], ⟨areaIndex (1, 7, 9), true, ((mkRat (195677) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [318, 53, 25, 293, 18, 51, 65], ⟨areaIndex (4, 7, 9), true, ((mkRat (94383) 500000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [1, 52, 320, 93, 315, 45, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (57) 500))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [321, 323, 10, 38, 1, 46, 58], ⟨areaIndex (4, 5, 6), true, ((mkRat (112273) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 4 7), [292, 323, 318, 46, 125, 335, 63], ⟨areaIndex (5, 6, 7), true, ((mkRat (89257) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [328, 324, 58], ⟨areaIndex (0, 1, 6), false, ((mkRat (502943) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [38, 322, 323], ⟨areaIndex (0, 1, 6), true, ((mkRat (48807) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [331, 338, 22], ⟨areaIndex (0, 1, 7), true, ((mkRat (874839) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [46, 324, 323], ⟨areaIndex (0, 3, 5), true, ((mkRat (241969) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [335, 14, 323], ⟨areaIndex (0, 4, 6), true, ((mkRat (44677) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [305, 341, 22], ⟨areaIndex (0, 4, 7), true, ((mkRat (834597) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [67, 341, 22], ⟨areaIndex (4, 6, 7), false, ((mkRat (499091) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [323, 22, 336], ⟨areaIndex (0, 5, 7), true, ((mkRat (423657) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [52, 334, 332], ⟨areaIndex (1, 3, 7), true, ((mkRat (402677) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [45, 52, 333], ⟨areaIndex (3, 4, 7), true, ((mkRat (187383) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [58, 328, 324, 338, 342, 320, 346], ⟨areaIndex (4, 6, 7), true, ((mkRat (98883) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [337, 38, 323, 322, 10, 321, 329], ⟨areaIndex (3, 4, 5), true, ((mkRat (158283) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [337, 38, 323, 322, 342, 320, 347], ⟨areaIndex (4, 5, 7), true, ((mkRat (161993) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [63, 348, 14, 340, 63], ⟨areaIndex (0, 3, 5), false, ((mkRat (580139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 7, true⟩, [63, 348, 14, 340, 125, 67], ⟨areaIndex (0, 5, 7), false, ((mkRat (259867) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [63, 348, 14, 340, 58, 321], ⟨areaIndex (1, 3, 5), false, ((mkRat (67863) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 4, true⟩, [63, 348, 14, 340, 63], ⟨areaIndex (3, 4, 5), false, ((mkRat (412767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 6, 7, true⟩, [63, 348, 14, 340, 22, 49, 343], ⟨areaIndex (5, 6, 7), false, ((mkRat (23659) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 7, true⟩, [350, 46, 323, 324, 339, 345, 330], ⟨areaIndex (1, 6, 7), true, ((mkRat (410319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 7, true⟩, [350, 46, 323, 324, 342, 346, 349], ⟨areaIndex (4, 6, 7), true, ((mkRat (419157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 1, 7, false⟩, [67, 349, 344, 14, 60, 320], ⟨areaIndex (1, 5, 7), false, ((mkRat (50683) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [67, 356, 22, 341, 67], ⟨areaIndex (0, 4, 6), false, ((mkRat (8747) 20000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [328, 324, 338], ⟨areaIndex (0, 1, 3), true, ((mkRat (879963) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [355, 338, 22], ⟨areaIndex (0, 1, 7), true, ((mkRat (35751) 40000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [60, 355, 22], ⟨areaIndex (0, 1, 6), false, ((mkRat (489131) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 5), [348, 340, 14], ⟨areaIndex (0, 3, 4), true, ((mkRat (13961) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 5, 6⟩), [328, 322, 38, 359, 361], ⟨areaIndex (1, 3, 5), true, ((mkRat (3778) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [363, 14, 33, 340, 353], ⟨areaIndex (0, 1, 5), true, ((mkRat (163513) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 6⟩), [46, 364, 38, 340, 352], ⟨areaIndex (0, 5, 6), true, ((mkRat (88727) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 5, 7⟩), [46, 355, 49, 38, 354], ⟨areaIndex (1, 3, 6), true, ((mkRat (270961) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 6), [46, 1, 38, 362, 366, 14, 358], ⟨areaIndex (1, 3, 5), true, ((mkRat (4178) 15625))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [367, 22, 46, 360, 38, 125, 351], ⟨areaIndex (1, 3, 6), true, ((mkRat (69483) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 6 7), [49, 364, 22, 367, 125, 38, 357], ⟨areaIndex (0, 3, 6), true, ((mkRat (263771) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [368, 369, 58], ⟨areaIndex (0, 1, 6), false, ((mkRat (450747) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [46, 369, 365], ⟨areaIndex (0, 3, 5), true, ((mkRat (21369) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 1, 6, false⟩, [58, 367, 371, 364, 370, 368], ⟨areaIndex (1, 5, 6), false, ((mkRat (4403) 50000))⟩⟩]⟩, .interval 38 372⟩

def bittt_node_rmpppmmmmmpmmStage0Input : Box := [((mkRat (393601) 500000), 1), ((mkRat (46171) 125000), (mkRat (481463) 500000)), ((mkRat (4829) 50000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (200027) 500000)), ((mkRat (25739) 200000), (mkRat (474353) 1000000)), ((mkRat (95957) 250000), (mkRat (29) 40)), ((mkRat (12783) 40000), (mkRat (322491) 500000)), ((mkRat (115671) 500000), (mkRat (611523) 1000000)), ((mkRat (148281) 200000), 1), ((mkRat (108227) 250000), (mkRat (882071) 1000000)), ((mkRat (61097) 125000), (mkRat (176321) 200000)), ((mkRat (148241) 200000), 1), ((mkRat (144697) 200000), (mkRat (881603) 1000000)), ((mkRat (63409) 200000), (mkRat (391231) 500000))]

def bittt_node_rmpppmmmmmpmmStage0Facts0 : List SFact := (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmpppmmmmmpmmStage0SignData1 : List SignStep := (bittt_node_rmpppmmmmmpmmStage0.signs.drop 0).take 8
def bittt_node_rmpppmmmmmpmmStage0Facts1 : List SFact := bittt_node_rmpppmmmmmpmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpmmStage0Facts0
theorem bittt_node_rmpppmmmmmpmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts0 bittt_node_rmpppmmmmmpmmStage0SignData1 = some bittt_node_rmpppmmmmmpmmStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmmStage0SignData2 : List SignStep := (bittt_node_rmpppmmmmmpmmStage0.signs.drop 8).take 8
def bittt_node_rmpppmmmmmpmmStage0Facts2 : List SFact := bittt_node_rmpppmmmmmpmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpmmStage0Facts1
theorem bittt_node_rmpppmmmmmpmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts1 bittt_node_rmpppmmmmmpmmStage0SignData2 = some bittt_node_rmpppmmmmmpmmStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmmStage0SignData3 : List SignStep := (bittt_node_rmpppmmmmmpmmStage0.signs.drop 16).take 8
def bittt_node_rmpppmmmmmpmmStage0Facts3 : List SFact := bittt_node_rmpppmmmmmpmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpmmStage0Facts2
theorem bittt_node_rmpppmmmmmpmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts2 bittt_node_rmpppmmmmmpmmStage0SignData3 = some bittt_node_rmpppmmmmmpmmStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmmStage0SignData4 : List SignStep := (bittt_node_rmpppmmmmmpmmStage0.signs.drop 24).take 8
def bittt_node_rmpppmmmmmpmmStage0Facts4 : List SFact := bittt_node_rmpppmmmmmpmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpmmStage0Facts3
theorem bittt_node_rmpppmmmmmpmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts3 bittt_node_rmpppmmmmmpmmStage0SignData4 = some bittt_node_rmpppmmmmmpmmStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmmStage0SignData5 : List SignStep := (bittt_node_rmpppmmmmmpmmStage0.signs.drop 32).take 8
def bittt_node_rmpppmmmmmpmmStage0Facts5 : List SFact := bittt_node_rmpppmmmmmpmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpmmStage0Facts4
theorem bittt_node_rmpppmmmmmpmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts4 bittt_node_rmpppmmmmmpmmStage0SignData5 = some bittt_node_rmpppmmmmmpmmStage0Facts5 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmmStage0SignData6 : List SignStep := (bittt_node_rmpppmmmmmpmmStage0.signs.drop 40).take 2
def bittt_node_rmpppmmmmmpmmStage0Facts6 : List SFact := bittt_node_rmpppmmmmmpmmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpmmStage0Facts5
theorem bittt_node_rmpppmmmmmpmmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts5 bittt_node_rmpppmmmmmpmmStage0SignData6 = some bittt_node_rmpppmmmmmpmmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts0 bittt_node_rmpppmmmmmpmmStage0.signs = some bittt_node_rmpppmmmmmpmmStage0Facts6 := by
  let chunks := bittt_node_rmpppmmmmmpmmStage0SignData1 ++ (bittt_node_rmpppmmmmmpmmStage0SignData2 ++ (bittt_node_rmpppmmmmmpmmStage0SignData3 ++ (bittt_node_rmpppmmmmmpmmStage0SignData4 ++ (bittt_node_rmpppmmmmmpmmStage0SignData5 ++ (bittt_node_rmpppmmmmmpmmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmpppmmmmmpmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts0 steps = some bittt_node_rmpppmmmmmpmmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmmpmmStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmmpmmStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmmpmmStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmmpmmStage0Signs4_checked (replaySigns_compose bittt_node_rmpppmmmmmpmmStage0Signs5_checked (bittt_node_rmpppmmmmmpmmStage0Signs6_checked))))))

theorem bittt_node_rmpppmmmmmpmmStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmmpmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmmpmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmmpmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmmpmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmmpmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmmpmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmmpmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Seeds7_checked :
    (listSlice bittt_node_rmpppmmmmmpmmStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Seeds8_checked :
    (listSlice bittt_node_rmpppmmmmmpmmStage0.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Seeds9_checked :
    (listSlice bittt_node_rmpppmmmmmpmmStage0.area.seeds (72,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Seeds_checked : bittt_node_rmpppmmmmmpmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmpmmStage0Seeds0_checked, bittt_node_rmpppmmmmmpmmStage0Seeds1_checked, bittt_node_rmpppmmmmmpmmStage0Seeds2_checked, bittt_node_rmpppmmmmmpmmStage0Seeds3_checked, bittt_node_rmpppmmmmmpmmStage0Seeds4_checked, bittt_node_rmpppmmmmmpmmStage0Seeds5_checked, bittt_node_rmpppmmmmmpmmStage0Seeds6_checked, bittt_node_rmpppmmmmmpmmStage0Seeds7_checked, bittt_node_rmpppmmmmmpmmStage0Seeds8_checked, bittt_node_rmpppmmmmmpmmStage0Seeds9_checked]

def bittt_node_rmpppmmmmmpmmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (393601) 500000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (10130896139) 100000000000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (24047840297) 62500000000))⟩,
    ⟨19, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (46171) 125000))⟩,
    ⟨25, true, ((mkRat (4430430647) 31250000000))⟩,
    ⟨34, true, ((mkRat (95122736277) 113375000000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (93) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (279) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨358, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨16, false, ((mkRat (322491) 500000))⟩,
    ⟨17, false, (1)⟩,
    ⟨18, false, ((mkRat (176321) 200000))⟩,
    ⟨19, false, ((mkRat (881603) 1000000))⟩,
    ⟨34, false, ((mkRat (49550903) 50000000))⟩,
    ⟨35, false, ((mkRat (7125706369) 10000000000))⟩,
    ⟨37, false, ((mkRat (8104661051) 10000000000))⟩,
    ⟨38, false, ((mkRat (5954962587) 6250000000))⟩,
    ⟨46, false, ((mkRat (311733597) 500000000))⟩,
    ⟨47, false, ((mkRat (239934889) 250000000))⟩,
    ⟨48, false, ((mkRat (162534587) 200000000))⟩,
    ⟨49, false, ((mkRat (170423563) 200000000))⟩,
    ⟨57, false, ((mkRat (33464345247) 50000000000))⟩,
    ⟨59, false, ((mkRat (23934402749) 40000000000))⟩,
    ⟨123, false, ((mkRat (22087533329) 28343750000))⟩,
    ⟨137, false, ((mkRat (785491) 1000000))⟩,
    ⟨138, false, ((mkRat (82165380831) 100000000000))⟩,
    ⟨235, false, ((mkRat (125633129927) 226750000000))⟩,
    ⟨347, false, ((mkRat (712440337) 1000000000))⟩,
    ⟨348, false, ((mkRat (7124415291) 10000000000))⟩,
    ⟨367, false, ((mkRat (21378708547) 40000000000))⟩,
    ⟨12, true, ((mkRat (168041) 500000))⟩,
    ⟨16, true, ((mkRat (71827) 250000))⟩,
    ⟨39, false, ((mkRat (116159) 200000))⟩,
    ⟨15, true, ((mkRat (106193) 1000000))⟩,
    ⟨27, true, ((mkRat (84557) 500000))⟩,
    ⟨35, true, ((mkRat (142429) 500000))⟩,
    ⟨36, true, ((mkRat (162407) 1000000))⟩,
    ⟨69, true, ((mkRat (23571) 250000))⟩,
    ⟨134, true, ((mkRat (112473) 1000000))⟩,
    ⟨135, true, ((mkRat (64409) 500000))⟩,
    ⟨138, true, ((mkRat (300383) 1000000))⟩,
    ⟨136, true, ((mkRat (1321) 10000))⟩,
    ⟨39, true, ((mkRat (100057) 500000))⟩,
    ⟨134, true, ((mkRat (127941) 1000000))⟩,
    ⟨139, true, ((mkRat (97583) 1000000))⟩,
    ⟨489, true, ((mkRat (155801) 1000000))⟩,
    ⟨135, true, ((mkRat (19841) 125000))⟩,
    ⟨236, true, ((mkRat (20207) 200000))⟩,
    ⟨345, true, ((mkRat (3731) 20000))⟩,
    ⟨136, true, ((mkRat (81989) 500000))⟩,
    ⟨346, true, ((mkRat (84181) 500000))⟩,
    ⟨56, true, ((mkRat (46743) 500000))⟩,
    ⟨159, true, ((mkRat (1399) 10000))⟩,
    ⟨169, true, ((mkRat (160573) 1000000))⟩,
    ⟨167, true, ((mkRat (44757) 200000))⟩,
    ⟨678, true, ((mkRat (109239) 1000000))⟩,
    ⟨479, true, ((mkRat (162711) 1000000))⟩,
    ⟨458, true, ((mkRat (25101) 250000))⟩,
    ⟨456, true, ((mkRat (98637) 1000000))⟩,
    ⟨568, true, ((mkRat (64203) 500000))⟩,
    ⟨569, true, ((mkRat (93817) 1000000))⟩,
    ⟨189, true, ((mkRat (21063) 125000))⟩,
    ⟨16, true, ((mkRat (292679) 1000000))⟩,
    ⟨16, false, ((mkRat (313373) 500000))⟩,
    ⟨35, true, ((mkRat (348893) 1000000))⟩,
    ⟨37, true, ((mkRat (193057) 500000))⟩,
    ⟨46, true, ((mkRat (285123) 1000000))⟩,
    ⟨48, true, ((mkRat (71601) 250000))⟩,
    ⟨78, true, ((mkRat (295239) 1000000))⟩,
    ⟨89, true, ((mkRat (70071) 250000))⟩,
    ⟨235, true, ((mkRat (57407) 200000))⟩,
    ⟨347, true, ((mkRat (348711) 1000000))⟩,
    ⟨348, true, ((mkRat (341801) 1000000))⟩,
    ⟨457, true, ((mkRat (4311) 20000))⟩,
    ⟨458, true, ((mkRat (150119) 1000000))⟩,
    ⟨469, true, ((mkRat (3831) 20000))⟩,
    ⟨345, true, ((mkRat (120151) 500000))⟩,
    ⟨459, true, ((mkRat (198877) 1000000))⟩,
    ⟨36, true, ((mkRat (186217) 1000000))⟩,
    ⟨46, false, ((mkRat (595839) 1000000))⟩,
    ⟨15, true, ((mkRat (53307) 500000))⟩,
    ⟨35, false, ((mkRat (657717) 1000000))⟩,
    ⟨57, false, ((mkRat (150181) 250000))⟩,
    ⟨59, false, ((mkRat (8543) 15625))⟩,
    ⟨578, true, ((mkRat (71019) 500000))⟩,
    ⟨169, true, ((mkRat (24237) 125000))⟩,
    ⟨467, true, ((mkRat (302129) 1000000))⟩,
    ⟨469, true, ((mkRat (51989) 250000))⟩,
    ⟨149, true, ((mkRat (51639) 500000))⟩,
    ⟨357, true, ((mkRat (307669) 1000000))⟩,
    ⟨358, true, ((mkRat (357553) 1000000))⟩,
    ⟨359, true, ((mkRat (110731) 1000000))⟩,
    ⟨36, true, ((mkRat (196009) 1000000))⟩,
    ⟨69, true, ((mkRat (47439) 500000))⟩,
    ⟨678, true, ((mkRat (28471) 200000))⟩,
    ⟨236, true, ((mkRat (12667) 100000))⟩,
    ⟨19, false, ((mkRat (872753) 1000000))⟩,
    ⟨36, false, ((mkRat (421309) 1000000))⟩,
    ⟨146, true, ((mkRat (6179) 62500))⟩,
    ⟨49, false, ((mkRat (838373) 1000000))⟩,
    ⟨569, true, ((mkRat (98357) 1000000))⟩,
    ⟨589, true, ((mkRat (3413) 20000))⟩,
    ⟨12, true, ((mkRat (341387) 1000000))⟩,
    ⟨16, true, ((mkRat (2931) 10000))⟩,
    ⟨16, false, ((mkRat (583979) 1000000))⟩,
    ⟨35, true, ((mkRat (76499) 200000))⟩,
    ⟨48, true, ((mkRat (336119) 1000000))⟩,
    ⟨46, false, ((mkRat (535539) 1000000))⟩,
    ⟨78, true, ((mkRat (65671) 200000))⟩,
    ⟨89, true, ((mkRat (140439) 500000))⟩,
    ⟨123, true, ((mkRat (11989) 31250))⟩,
    ⟨235, true, ((mkRat (31267) 100000))⟩,
    ⟨358, true, ((mkRat (374381) 1000000))⟩,
    ⟨15, true, ((mkRat (109767) 1000000))⟩,
    ⟨25, true, ((mkRat (151289) 1000000))⟩,
    ⟨27, true, ((mkRat (209037) 1000000))⟩,
    ⟨138, true, ((mkRat (3611) 10000))⟩,
    ⟨134, true, ((mkRat (16891) 125000))⟩,
    ⟨139, true, ((mkRat (25409) 250000))⟩,
    ⟨135, true, ((mkRat (7613) 40000))⟩,
    ⟨159, true, ((mkRat (171269) 1000000))⟩,
    ⟨489, true, ((mkRat (4011) 25000))⟩,
    ⟨136, true, ((mkRat (4917) 25000))⟩,
    ⟨236, true, ((mkRat (70271) 500000))⟩,
    ⟨346, true, ((mkRat (5201) 25000))⟩,
    ⟨56, true, ((mkRat (109781) 1000000))⟩,
    ⟨157, true, ((mkRat (10407) 50000))⟩,
    ⟨167, true, ((mkRat (55877) 200000))⟩,
    ⟨245, true, ((mkRat (127549) 1000000))⟩,
    ⟨678, true, ((mkRat (142869) 1000000))⟩,
    ⟨179, true, ((mkRat (6829) 40000))⟩,
    ⟨479, true, ((mkRat (168841) 1000000))⟩,
    ⟨456, true, ((mkRat (101511) 1000000))⟩,
    ⟨567, true, ((mkRat (28661) 200000))⟩,
    ⟨267, true, ((mkRat (156909) 1000000))⟩,
    ⟨689, true, ((mkRat (7057) 62500))⟩,
    ⟨189, true, ((mkRat (174469) 1000000))⟩,
    ⟨16, true, ((mkRat (78137) 250000))⟩,
    ⟨24, true, ((mkRat (185919) 500000))⟩,
    ⟨35, true, ((mkRat (39879) 100000))⟩,
    ⟨46, true, ((mkRat (76073) 250000))⟩,
    ⟨47, true, ((mkRat (699421) 1000000))⟩,
    ⟨57, true, ((mkRat (173043) 500000))⟩,
    ⟨78, true, ((mkRat (328869) 1000000))⟩,
    ⟨89, true, ((mkRat (30079) 100000))⟩,
    ⟨123, true, ((mkRat (215111) 500000))⟩,
    ⟨137, true, ((mkRat (365361) 1000000))⟩,
    ⟨235, true, ((mkRat (163271) 500000))⟩,
    ⟨347, true, ((mkRat (354841) 1000000))⟩,
    ⟨348, true, ((mkRat (8661) 25000))⟩,
    ⟨457, true, ((mkRat (118579) 500000))⟩,
    ⟨458, true, ((mkRat (16709) 100000))⟩,
    ⟨469, true, ((mkRat (213219) 1000000))⟩,
    ⟨345, true, ((mkRat (260927) 1000000))⟩,
    ⟨459, true, ((mkRat (6813) 31250))⟩,
    ⟨15, true, ((mkRat (1739) 15625))⟩,
    ⟨25, true, ((mkRat (39589) 250000))⟩,
    ⟨35, false, ((mkRat (159273) 250000))⟩,
    ⟨57, false, ((mkRat (2323) 4000))⟩,
    ⟨135, false, ((mkRat (449377) 1000000))⟩,
    ⟨167, true, ((mkRat (61231) 200000))⟩,
    ⟨169, true, ((mkRat (20953) 100000))⟩,
    ⟨467, true, ((mkRat (64983) 200000))⟩,
    ⟨469, true, ((mkRat (109597) 500000))⟩,
    ⟨149, true, ((mkRat (106299) 1000000))⟩,
    ⟨157, false, ((mkRat (508959) 1000000))⟩,
    ⟨36, true, ((mkRat (203721) 1000000))⟩,
    ⟨69, true, ((mkRat (19347) 200000))⟩,
    ⟨46, false, ((mkRat (130611) 250000))⟩,
    ⟨678, true, ((mkRat (38667) 250000))⟩,
    ⟨19, false, ((mkRat (872169) 1000000))⟩,
    ⟨36, false, ((mkRat (50951) 125000))⟩,
    ⟨569, true, ((mkRat (100677) 1000000))⟩,
    ⟨12, true, ((mkRat (90663) 250000))⟩,
    ⟨16, true, ((mkRat (314077) 1000000))⟩,
    ⟨17, true, ((mkRat (44577) 62500))⟩,
    ⟨16, false, ((mkRat (35369) 62500))⟩,
    ⟨24, true, ((mkRat (75781) 200000))⟩,
    ⟨35, true, ((mkRat (203251) 500000))⟩,
    ⟨47, true, ((mkRat (722207) 1000000))⟩,
    ⟨48, true, ((mkRat (35309) 100000))⟩,
    ⟨78, true, ((mkRat (85167) 250000))⟩,
    ⟨89, true, ((mkRat (302647) 1000000))⟩,
    ⟨127, true, ((mkRat (17377) 31250))⟩,
    ⟨15, true, ((mkRat (5601) 50000))⟩,
    ⟨27, true, ((mkRat (1077) 5000))⟩,
    ⟨124, true, ((mkRat (593) 5000))⟩,
    ⟨138, true, ((mkRat (184909) 500000))⟩,
    ⟨134, true, ((mkRat (135659) 1000000))⟩,
    ⟨147, true, ((mkRat (93289) 1000000))⟩,
    ⟨25, true, ((mkRat (82763) 500000))⟩,
    ⟨139, true, ((mkRat (102357) 1000000))⟩,
    ⟨245, true, ((mkRat (16861) 125000))⟩,
    ⟨135, true, ((mkRat (200917) 1000000))⟩,
    ⟨159, true, ((mkRat (89379) 500000))⟩,
    ⟨489, true, ((mkRat (2701) 15625))⟩,
    ⟨136, true, ((mkRat (208221) 1000000))⟩,
    ⟨236, true, ((mkRat (18577) 125000))⟩,
    ⟨346, true, ((mkRat (112463) 500000))⟩,
    ⟨56, true, ((mkRat (14513) 125000))⟩,
    ⟨157, true, ((mkRat (111381) 500000))⟩,
    ⟨179, true, ((mkRat (173453) 1000000))⟩,
    ⟨479, true, ((mkRat (172047) 1000000))⟩,
    ⟨456, true, ((mkRat (102427) 1000000))⟩,
    ⟨567, true, ((mkRat (37313) 250000))⟩,
    ⟨267, true, ((mkRat (84831) 500000))⟩,
    ⟨689, true, ((mkRat (121393) 1000000))⟩,
    ⟨189, true, ((mkRat (46867) 250000))⟩,
    ⟨16, true, ((mkRat (80281) 250000))⟩,
    ⟨17, true, ((mkRat (720279) 1000000))⟩,
    ⟨24, true, ((mkRat (196707) 500000))⟩,
    ⟨35, true, ((mkRat (16513) 40000))⟩,
    ⟨46, true, ((mkRat (311531) 1000000))⟩,
    ⟨47, true, ((mkRat (364723) 500000))⟩,
    ⟨57, true, ((mkRat (89589) 250000))⟩,
    ⟨89, true, ((mkRat (38891) 125000))⟩,
    ⟨123, true, ((mkRat (449837) 1000000))⟩,
    ⟨137, true, ((mkRat (36881) 100000))⟩,
    ⟨138, true, ((mkRat (15313) 40000))⟩,
    ⟨235, true, ((mkRat (41827) 125000))⟩,
    ⟨347, true, ((mkRat (358047) 1000000))⟩,
    ⟨348, true, ((mkRat (22429) 62500))⟩,
    ⟨457, true, ((mkRat (250761) 1000000))⟩,
    ⟨458, true, ((mkRat (87519) 500000))⟩,
    ⟨469, true, ((mkRat (4417) 20000))⟩,
    ⟨345, true, ((mkRat (268917) 1000000))⟩,
    ⟨459, true, ((mkRat (56389) 250000))⟩,
    ⟨15, true, ((mkRat (56307) 500000))⟩,
    ⟨25, true, ((mkRat (17261) 100000))⟩,
    ⟨35, false, ((mkRat (314551) 500000))⟩,
    ⟨57, false, ((mkRat (143253) 250000))⟩,
    ⟨345, false, ((mkRat (242597) 500000))⟩,
    ⟨167, true, ((mkRat (323263) 1000000))⟩,
    ⟨169, true, ((mkRat (1341) 6250))⟩,
    ⟨467, true, ((mkRat (13653) 40000))⟩,
    ⟨469, true, ((mkRat (224771) 1000000))⟩,
    ⟨149, true, ((mkRat (106929) 1000000))⟩,
    ⟨157, false, ((mkRat (494877) 1000000))⟩,
    ⟨36, true, ((mkRat (206633) 1000000))⟩,
    ⟨69, true, ((mkRat (97437) 1000000))⟩,
    ⟨46, false, ((mkRat (103233) 200000))⟩,
    ⟨678, true, ((mkRat (797) 5000))⟩,
    ⟨19, false, ((mkRat (174413) 200000))⟩,
    ⟨36, false, ((mkRat (4023) 10000))⟩,
    ⟨569, true, ((mkRat (101573) 1000000))⟩,
    ⟨12, true, ((mkRat (23639) 62500))⟩,
    ⟨16, true, ((mkRat (160859) 500000))⟩,
    ⟨17, true, ((mkRat (737981) 1000000))⟩,
    ⟨16, false, ((mkRat (140017) 250000))⟩,
    ⟨24, true, ((mkRat (200249) 500000))⟩,
    ⟨35, true, ((mkRat (415737) 1000000))⟩,
    ⟨47, true, ((mkRat (11654) 15625))⟩,
    ⟨48, true, ((mkRat (180519) 500000))⟩,
    ⟨78, true, ((mkRat (1727) 5000))⟩,
    ⟨89, true, ((mkRat (31183) 100000))⟩,
    ⟨127, true, ((mkRat (23437) 40000))⟩,
    ⟨27, true, ((mkRat (14127) 62500))⟩,
    ⟨124, true, ((mkRat (127641) 1000000))⟩,
    ⟨134, true, ((mkRat (137081) 1000000))⟩,
    ⟨147, true, ((mkRat (23999) 250000))⟩,
    ⟨15, true, ((mkRat (118197) 1000000))⟩,
    ⟨25, true, ((mkRat (44929) 250000))⟩,
    ⟨139, true, ((mkRat (25627) 250000))⟩,
    ⟨245, true, ((mkRat (139741) 1000000))⟩,
    ⟨135, true, ((mkRat (205441) 1000000))⟩,
    ⟨159, true, ((mkRat (91) 500))⟩,
    ⟨489, true, ((mkRat (11277) 62500))⟩,
    ⟨136, true, ((mkRat (26973) 125000))⟩,
    ⟨236, true, ((mkRat (153659) 1000000))⟩,
    ⟨346, true, ((mkRat (58429) 250000))⟩,
    ⟨56, true, ((mkRat (29853) 250000))⟩,
    ⟨157, true, ((mkRat (46711) 200000))⟩,
    ⟨179, true, ((mkRat (88569) 500000))⟩,
    ⟨479, true, ((mkRat (10973) 62500))⟩,
    ⟨456, true, ((mkRat (51523) 500000))⟩,
    ⟨567, true, ((mkRat (38321) 250000))⟩,
    ⟨267, true, ((mkRat (88711) 500000))⟩,
    ⟨689, true, ((mkRat (125319) 1000000))⟩,
    ⟨189, true, ((mkRat (12199) 62500))⟩,
    ⟨16, true, ((mkRat (330609) 1000000))⟩,
    ⟨17, true, ((mkRat (93359) 125000))⟩,
    ⟨24, true, ((mkRat (412457) 1000000))⟩,
    ⟨35, true, ((mkRat (83809) 200000))⟩,
    ⟨46, true, ((mkRat (157729) 500000))⟩,
    ⟨47, true, ((mkRat (749783) 1000000))⟩,
    ⟨57, true, ((mkRat (5714) 15625))⟩,
    ⟨89, true, ((mkRat (78939) 250000))⟩,
    ⟨123, true, ((mkRat (462443) 1000000))⟩,
    ⟨137, true, ((mkRat (186323) 500000))⟩,
    ⟨138, true, ((mkRat (97673) 250000))⟩,
    ⟨235, true, ((mkRat (339659) 1000000))⟩,
    ⟨347, true, ((mkRat (11299) 31250))⟩,
    ⟨348, true, ((mkRat (11451) 31250))⟩,
    ⟨457, true, ((mkRat (2617) 10000))⟩,
    ⟨458, true, ((mkRat (5637) 31250))⟩,
    ⟨469, true, ((mkRat (56391) 250000))⟩,
    ⟨345, true, ((mkRat (274031) 1000000))⟩,
    ⟨459, true, ((mkRat (229449) 1000000))⟩,
    ⟨25, true, ((mkRat (183131) 1000000))⟩,
    ⟨35, false, ((mkRat (155997) 250000))⟩,
    ⟨57, false, ((mkRat (568059) 1000000))⟩,
    ⟨345, false, ((mkRat (239487) 500000))⟩,
    ⟨167, true, ((mkRat (168339) 500000))⟩,
    ⟨169, true, ((mkRat (54247) 250000))⟩,
    ⟨467, true, ((mkRat (88389) 250000))⟩,
    ⟨469, true, ((mkRat (113879) 500000))⟩,
    ⟨149, true, ((mkRat (13451) 125000))⟩,
    ⟨157, false, ((mkRat (97097) 200000))⟩,
    ⟨36, true, ((mkRat (208213) 1000000))⟩,
    ⟨69, true, ((mkRat (97817) 1000000))⟩,
    ⟨46, false, ((mkRat (256399) 500000))⟩,
    ⟨678, true, ((mkRat (5049) 31250))⟩,
    ⟨19, false, ((mkRat (872043) 1000000))⟩,
    ⟨36, false, ((mkRat (398903) 1000000))⟩,
    ⟨569, true, ((mkRat (5109) 50000))⟩,
    ⟨12, true, ((mkRat (49291) 125000))⟩,
    ⟨17, true, ((mkRat (760287) 1000000))⟩,
    ⟨16, false, ((mkRat (278619) 500000))⟩,
    ⟨24, true, ((mkRat (6498) 15625))⟩,
    ⟨35, true, ((mkRat (673) 1600))⟩,
    ⟨47, true, ((mkRat (381007) 500000))⟩,
    ⟨48, true, ((mkRat (22899) 62500))⟩,
    ⟨78, true, ((mkRat (21723) 62500))⟩,
    ⟨89, true, ((mkRat (39517) 125000))⟩,
    ⟨127, true, ((mkRat (6071) 10000))⟩,
    ⟨27, true, ((mkRat (116769) 500000))⟩,
    ⟨124, true, ((mkRat (26937) 200000))⟩,
    ⟨134, true, ((mkRat (137947) 1000000))⟩,
    ⟨147, true, ((mkRat (19569) 200000))⟩,
    ⟨15, true, ((mkRat (3039) 25000))⟩,
    ⟨25, true, ((mkRat (188667) 1000000))⟩,
    ⟨245, true, ((mkRat (4479) 31250))⟩,
    ⟨135, true, ((mkRat (208161) 1000000))⟩,
    ⟨159, true, ((mkRat (91873) 500000))⟩,
    ⟨489, true, ((mkRat (92541) 500000))⟩,
    ⟨136, true, ((mkRat (110881) 500000))⟩,
    ⟨236, true, ((mkRat (157053) 1000000))⟩,
    ⟨346, true, ((mkRat (239657) 1000000))⟩,
    ⟨56, true, ((mkRat (61053) 500000))⟩,
    ⟨157, true, ((mkRat (240643) 1000000))⟩,
    ⟨179, true, ((mkRat (45021) 250000))⟩,
    ⟨479, true, ((mkRat (44471) 250000))⟩,
    ⟨139, true, ((mkRat (51543) 500000))⟩,
    ⟨456, true, ((mkRat (103521) 1000000))⟩,
    ⟨567, true, ((mkRat (19549) 125000))⟩,
    ⟨568, true, ((mkRat (76013) 500000))⟩,
    ⟨267, true, ((mkRat (36867) 200000))⟩,
    ⟨689, true, ((mkRat (127463) 1000000))⟩,
    ⟨189, true, ((mkRat (799) 4000))⟩,
    ⟨16, true, ((mkRat (168333) 500000))⟩,
    ⟨17, true, ((mkRat (95793) 125000))⟩,
    ⟨24, true, ((mkRat (84999) 200000))⟩,
    ⟨35, true, ((mkRat (423319) 1000000))⟩,
    ⟨46, true, ((mkRat (318627) 1000000))⟩,
    ⟨47, true, ((mkRat (765183) 1000000))⟩,
    ⟨57, true, ((mkRat (185749) 500000))⟩,
    ⟨89, true, ((mkRat (7957) 25000))⟩,
    ⟨123, true, ((mkRat (94363) 200000))⟩,
    ⟨137, true, ((mkRat (37617) 100000))⟩,
    ⟨138, true, ((mkRat (98959) 250000))⟩,
    ⟨235, true, ((mkRat (343053) 1000000))⟩,
    ⟨347, true, ((mkRat (90971) 250000))⟩,
    ⟨348, true, ((mkRat (185541) 500000))⟩,
    ⟨368, true, ((mkRat (313463) 1000000))⟩,
    ⟨457, true, ((mkRat (134549) 500000))⟩,
    ⟨458, true, ((mkRat (183711) 1000000))⟩,
    ⟨469, true, ((mkRat (5733) 25000))⟩,
    ⟨345, true, ((mkRat (138569) 500000))⟩,
    ⟨459, true, ((mkRat (29003) 125000))⟩,
    ⟨25, true, ((mkRat (95133) 500000))⟩,
    ⟨35, false, ((mkRat (620881) 1000000))⟩,
    ⟨57, false, ((mkRat (11301) 20000))⟩,
    ⟨345, false, ((mkRat (4747) 10000))⟩,
    ⟨578, true, ((mkRat (164189) 1000000))⟩,
    ⟨367, false, ((mkRat (105859) 200000))⟩,
    ⟨167, true, ((mkRat (346039) 1000000))⟩,
    ⟨169, true, ((mkRat (109323) 500000))⟩,
    ⟨467, true, ((mkRat (181023) 500000))⟩,
    ⟨469, true, ((mkRat (229643) 1000000))⟩,
    ⟨149, true, ((mkRat (54007) 500000))⟩,
    ⟨358, true, ((mkRat (404003) 1000000))⟩,
    ⟨359, true, ((mkRat (114623) 1000000))⟩,
    ⟨157, false, ((mkRat (478143) 1000000))⟩,
    ⟨36, true, ((mkRat (13093) 62500))⟩,
    ⟨46, false, ((mkRat (252347) 500000))⟩,
    ⟨69, true, ((mkRat (24531) 250000))⟩,
    ⟨678, true, ((mkRat (16273) 100000))⟩,
    ⟨19, false, ((mkRat (21799) 25000))⟩,
    ⟨36, false, ((mkRat (396839) 1000000))⟩,
    ⟨569, true, ((mkRat (12831) 125000))⟩,
    ⟨589, true, ((mkRat (49609) 250000))⟩,
    ⟨12, true, ((mkRat (202413) 500000))⟩,
    ⟨17, true, ((mkRat (155141) 200000))⟩,
    ⟨16, false, ((mkRat (55519) 100000))⟩,
    ⟨24, true, ((mkRat (213297) 500000))⟩,
    ⟨35, true, ((mkRat (212297) 500000))⟩,
    ⟨47, true, ((mkRat (773673) 1000000))⟩,
    ⟨48, true, ((mkRat (369711) 1000000))⟩,
    ⟨78, true, ((mkRat (34873) 100000))⟩,
    ⟨89, true, ((mkRat (318587) 1000000))⟩,
    ⟨127, true, ((mkRat (311687) 500000))⟩,
    ⟨358, true, ((mkRat (406059) 1000000))⟩,
    ⟨27, true, ((mkRat (23881) 100000))⟩,
    ⟨124, true, ((mkRat (70139) 500000))⟩,
    ⟨134, true, ((mkRat (138479) 1000000))⟩,
    ⟨147, true, ((mkRat (99179) 1000000))⟩,
    ⟨15, true, ((mkRat (24793) 200000))⟩,
    ⟨25, true, ((mkRat (195407) 1000000))⟩,
    ⟨135, true, ((mkRat (42521) 200000))⟩,
    ⟨159, true, ((mkRat (11693) 62500))⟩,
    ⟨489, true, ((mkRat (9411) 50000))⟩,
    ⟨245, true, ((mkRat (146273) 1000000))⟩,
    ⟨136, true, ((mkRat (56553) 250000))⟩,
    ⟨236, true, ((mkRat (39829) 250000))⟩,
    ⟨346, true, ((mkRat (30461) 125000))⟩,
    ⟨56, true, ((mkRat (24797) 200000))⟩,
    ⟨157, true, ((mkRat (247729) 1000000))⟩,
    ⟨689, true, ((mkRat (64531) 500000))⟩,
    ⟨179, true, ((mkRat (182091) 1000000))⟩,
    ⟨479, true, ((mkRat (44869) 250000))⟩,
    ⟨139, true, ((mkRat (52429) 500000))⟩,
    ⟨456, true, ((mkRat (51923) 500000))⟩,
    ⟨567, true, ((mkRat (39647) 250000))⟩,
    ⟨568, true, ((mkRat (76921) 500000))⟩,
    ⟨267, true, ((mkRat (94503) 500000))⟩,
    ⟨189, true, ((mkRat (101377) 500000))⟩,
    ⟨16, true, ((mkRat (6819) 20000))⟩,
    ⟨17, true, ((mkRat (779989) 1000000))⟩,
    ⟨24, true, ((mkRat (10867) 25000))⟩,
    ⟨35, true, ((mkRat (426473) 1000000))⟩,
    ⟨46, true, ((mkRat (320831) 1000000))⟩,
    ⟨47, true, ((mkRat (775877) 1000000))⟩,
    ⟨57, true, ((mkRat (375573) 1000000))⟩,
    ⟨89, true, ((mkRat (160093) 500000))⟩,
    ⟨123, true, ((mkRat (7477) 15625))⟩,
    ⟨137, true, ((mkRat (379949) 1000000))⟩,
    ⟨138, true, ((mkRat (100153) 250000))⟩,
    ⟨235, true, ((mkRat (86329) 250000))⟩,
    ⟨347, true, ((mkRat (91369) 250000))⟩,
    ⟨348, true, ((mkRat (18711) 50000))⟩,
    ⟨368, true, ((mkRat (157531) 500000))⟩,
    ⟨457, true, ((mkRat (276059) 1000000))⟩,
    ⟨458, true, ((mkRat (186691) 1000000))⟩,
    ⟨469, true, ((mkRat (116049) 500000))⟩,
    ⟨345, true, ((mkRat (69829) 250000))⟩,
    ⟨25, true, ((mkRat (97893) 500000))⟩,
    ⟨35, false, ((mkRat (618703) 1000000))⟩,
    ⟨57, false, ((mkRat (562941) 1000000))⟩,
    ⟨345, false, ((mkRat (235773) 500000))⟩,
    ⟨578, true, ((mkRat (41269) 250000))⟩,
    ⟨367, false, ((mkRat (263683) 500000))⟩,
    ⟨167, true, ((mkRat (354231) 1000000))⟩,
    ⟨169, true, ((mkRat (27657) 125000))⟩,
    ⟨467, true, ((mkRat (369107) 1000000))⟩,
    ⟨149, true, ((mkRat (108283) 1000000))⟩,
    ⟨358, true, ((mkRat (81513) 200000))⟩,
    ⟨359, true, ((mkRat (115039) 1000000))⟩,
    ⟨157, false, ((mkRat (1478) 3125))⟩,
    ⟨36, true, ((mkRat (1683) 8000))⟩,
    ⟨46, false, ((mkRat (497633) 1000000))⟩,
    ⟨69, true, ((mkRat (49169) 500000))⟩,
    ⟨678, true, ((mkRat (163797) 1000000))⟩,
    ⟨19, false, ((mkRat (174341) 200000))⟩,
    ⟨36, false, ((mkRat (6178) 15625))⟩,
    ⟨589, true, ((mkRat (100283) 500000))⟩,
    ⟨12, true, ((mkRat (412751) 1000000))⟩,
    ⟨17, true, ((mkRat (788181) 1000000))⟩,
    ⟨16, false, ((mkRat (552111) 1000000))⟩,
    ⟨24, true, ((mkRat (435059) 1000000))⟩,
    ⟨35, true, ((mkRat (2671) 6250))⟩,
    ⟨47, true, ((mkRat (391469) 500000))⟩,
    ⟨48, true, ((mkRat (372691) 1000000))⟩,
    ⟨78, true, ((mkRat (349797) 1000000))⟩,
    ⟨89, true, ((mkRat (801) 2500))⟩,
    ⟨127, true, ((mkRat (636237) 1000000))⟩,
    ⟨358, true, ((mkRat (81721) 200000))⟩,
    ⟨27, true, ((mkRat (121489) 500000))⟩,
    ⟨124, true, ((mkRat (144607) 1000000))⟩,
    ⟨134, true, ((mkRat (69419) 500000))⟩,
    ⟨147, true, ((mkRat (100239) 1000000))⟩,
    ⟨15, true, ((mkRat (15777) 125000))⟩,
    ⟨25, true, ((mkRat (200671) 1000000))⟩,
    ⟨135, true, ((mkRat (216453) 1000000))⟩,
    ⟨489, true, ((mkRat (190409) 1000000))⟩,
    ⟨245, true, ((mkRat (3743) 25000))⟩,
    ⟨136, true, ((mkRat (57439) 250000))⟩,
    ⟨236, true, ((mkRat (6439) 40000))⟩,
    ⟨346, true, ((mkRat (49343) 200000))⟩,
    ⟨56, true, ((mkRat (125367) 1000000))⟩,
    ⟨157, true, ((mkRat (126893) 500000))⟩,
    ⟨689, true, ((mkRat (130397) 1000000))⟩,
    ⟨179, true, ((mkRat (7351) 40000))⟩,
    ⟨479, true, ((mkRat (180687) 1000000))⟩,
    ⟨139, true, ((mkRat (6643) 62500))⟩,
    ⟨456, true, ((mkRat (52041) 500000))⟩,
    ⟨567, true, ((mkRat (80129) 500000))⟩,
    ⟨568, true, ((mkRat (77601) 500000))⟩,
    ⟨267, true, ((mkRat (48151) 250000))⟩,
    ⟨189, true, ((mkRat (204863) 1000000))⟩,
    ⟨12, true, ((mkRat (419887) 1000000))⟩,
    ⟨16, true, ((mkRat (344583) 1000000))⟩,
    ⟨17, true, ((mkRat (395907) 500000))⟩,
    ⟨24, true, ((mkRat (443391) 1000000))⟩,
    ⟨35, true, ((mkRat (214371) 500000))⟩,
    ⟨46, true, ((mkRat (322449) 1000000))⟩,
    ⟨47, true, ((mkRat (196139) 250000))⟩,
    ⟨57, true, ((mkRat (3029) 8000))⟩,
    ⟨123, true, ((mkRat (483731) 1000000))⟩,
    ⟨137, true, ((mkRat (383063) 1000000))⟩,
    ⟨138, true, ((mkRat (404151) 1000000))⟩,
    ⟨235, true, ((mkRat (13879) 40000))⟩,
    ⟨347, true, ((mkRat (366687) 1000000))⟩,
    ⟨348, true, ((mkRat (376409) 1000000))⟩,
    ⟨368, true, ((mkRat (316397) 1000000))⟩,
    ⟨457, true, ((mkRat (281991) 1000000))⟩,
    ⟨367, false, ((mkRat (26297) 50000))⟩,
    ⟨469, true, ((mkRat (117149) 500000))⟩,
    ⟨345, true, ((mkRat (281439) 1000000))⟩,
    ⟨35, false, ((mkRat (30829) 50000))⟩,
    ⟨57, false, ((mkRat (112177) 200000))⟩,
    ⟨578, true, ((mkRat (165927) 1000000))⟩,
    ⟨167, true, ((mkRat (361223) 1000000))⟩,
    ⟨467, true, ((mkRat (187507) 500000))⟩,
    ⟨358, true, ((mkRat (102623) 250000))⟩,
    ⟨359, true, ((mkRat (115403) 1000000))⟩,
    ⟨157, false, ((mkRat (234523) 500000))⟩,
    ⟨345, false, ((mkRat (468491) 1000000))⟩,
    ⟨36, true, ((mkRat (8441) 40000))⟩,
    ⟨46, false, ((mkRat (245863) 500000))⟩,
    ⟨69, true, ((mkRat (19699) 200000))⟩,
    ⟨678, true, ((mkRat (82383) 500000))⟩,
    ⟨36, false, ((mkRat (196991) 500000))⟩,
    ⟨146, true, ((mkRat (27339) 250000))⟩,
    ⟨149, true, ((mkRat (27169) 250000))⟩,
    ⟨589, true, ((mkRat (632) 3125))⟩,
    ⟨17, true, ((mkRat (399403) 500000))⟩,
    ⟨16, false, ((mkRat (545777) 1000000))⟩,
    ⟨35, true, ((mkRat (26837) 62500))⟩,
    ⟨47, true, ((mkRat (790463) 1000000))⟩,
    ⟨78, true, ((mkRat (175383) 500000))⟩,
    ⟨89, true, ((mkRat (80473) 250000))⟩,
    ⟨127, true, ((mkRat (646827) 1000000))⟩,
    ⟨358, true, ((mkRat (410643) 1000000))⟩,
    ⟨27, true, ((mkRat (24693) 100000))⟩,
    ⟨124, true, ((mkRat (37031) 250000))⟩,
    ⟨134, true, ((mkRat (139089) 1000000))⟩,
    ⟨147, true, ((mkRat (101101) 1000000))⟩,
    ⟨15, true, ((mkRat (64103) 500000))⟩,
    ⟨25, true, ((mkRat (103051) 500000))⟩,
    ⟨135, true, ((mkRat (54931) 250000))⟩,
    ⟨489, true, ((mkRat (192169) 1000000))⟩,
    ⟨245, true, ((mkRat (1907) 12500))⟩,
    ⟨136, true, ((mkRat (232903) 1000000))⟩,
    ⟨189, true, ((mkRat (8347) 40000))⟩,
    ⟨236, true, ((mkRat (2539) 15625))⟩,
    ⟨346, true, ((mkRat (249381) 1000000))⟩,
    ⟨56, true, ((mkRat (63269) 500000))⟩,
    ⟨157, true, ((mkRat (258929) 1000000))⟩,
    ⟨689, true, ((mkRat (26311) 200000))⟩,
    ⟨179, true, ((mkRat (185157) 1000000))⟩,
    ⟨479, true, ((mkRat (36327) 200000))⟩,
    ⟨139, true, ((mkRat (107497) 1000000))⟩,
    ⟨456, true, ((mkRat (26069) 250000))⟩,
    ⟨567, true, ((mkRat (161627) 1000000))⟩,
    ⟨267, true, ((mkRat (195729) 1000000))⟩,
    ⟨12, true, ((mkRat (106827) 250000))⟩,
    ⟨16, true, ((mkRat (10867) 31250))⟩,
    ⟨17, true, ((mkRat (801967) 1000000))⟩,
    ⟨24, true, ((mkRat (225831) 500000))⟩,
    ⟨35, true, ((mkRat (430563) 1000000))⟩,
    ⟨46, true, ((mkRat (161907) 500000))⟩,
    ⟨47, true, ((mkRat (197957) 250000))⟩,
    ⟨57, true, ((mkRat (76233) 200000))⟩,
    ⟨123, true, ((mkRat (488399) 1000000))⟩,
    ⟨137, true, ((mkRat (192827) 500000))⟩,
    ⟨138, true, ((mkRat (102293) 250000))⟩,
    ⟨235, true, ((mkRat (21781) 62500))⟩,
    ⟨347, true, ((mkRat (73527) 200000))⟩,
    ⟨348, true, ((mkRat (378169) 1000000))⟩,
    ⟨368, true, ((mkRat (63511) 200000))⟩,
    ⟨457, true, ((mkRat (287041) 1000000))⟩,
    ⟨345, true, ((mkRat (284263) 1000000))⟩,
    ⟨35, false, ((mkRat (153439) 250000))⟩,
    ⟨57, false, ((mkRat (11163) 20000))⟩,
    ⟨167, true, ((mkRat (18367) 50000))⟩,
    ⟨467, true, ((mkRat (76029) 200000))⟩,
    ⟨358, true, ((mkRat (206491) 500000))⟩,
    ⟨359, true, ((mkRat (57857) 500000))⟩,
    ⟨157, false, ((mkRat (7278) 15625))⟩,
    ⟨345, false, ((mkRat (29111) 62500))⟩,
    ⟨36, true, ((mkRat (8463) 40000))⟩,
    ⟨46, false, ((mkRat (97319) 200000))⟩,
    ⟨69, true, ((mkRat (98627) 1000000))⟩,
    ⟨167, false, ((mkRat (111181) 200000))⟩,
    ⟨36, false, ((mkRat (196053) 500000))⟩,
    ⟨17, true, ((mkRat (202021) 250000))⟩,
    ⟨16, false, ((mkRat (26983) 50000))⟩,
    ⟨35, true, ((mkRat (431113) 1000000))⟩,
    ⟨47, true, ((mkRat (796959) 1000000))⟩,
    ⟨89, true, ((mkRat (161591) 500000))⟩,
    ⟨127, true, ((mkRat (656069) 1000000))⟩,
    ⟨27, true, ((mkRat (125381) 500000))⟩,
    ⟨124, true, ((mkRat (18897) 125000))⟩,
    ⟨134, true, ((mkRat (13929) 100000))⟩,
    ⟨147, true, ((mkRat (25461) 250000))⟩,
    ⟨15, true, ((mkRat (2599) 20000))⟩,
    ⟨25, true, ((mkRat (210789) 1000000))⟩,
    ⟨36, true, ((mkRat (21349) 100000))⟩,
    ⟨135, true, ((mkRat (111321) 500000))⟩,
    ⟨489, true, ((mkRat (193981) 1000000))⟩,
    ⟨245, true, ((mkRat (155061) 1000000))⟩,
    ⟨136, true, ((mkRat (59019) 250000))⟩,
    ⟨236, true, ((mkRat (20523) 125000))⟩,
    ⟨346, true, ((mkRat (25229) 100000))⟩,
    ⟨56, true, ((mkRat (127923) 1000000))⟩,
    ⟨157, true, ((mkRat (52697) 200000))⟩,
    ⟨689, true, ((mkRat (132867) 1000000))⟩,
    ⟨179, true, ((mkRat (186553) 1000000))⟩,
    ⟨479, true, ((mkRat (182441) 1000000))⟩,
    ⟨139, true, ((mkRat (108551) 1000000))⟩,
    ⟨456, true, ((mkRat (20899) 200000))⟩,
    ⟨567, true, ((mkRat (40739) 250000))⟩,
    ⟨267, true, ((mkRat (99401) 500000))⟩,
    ⟨16, true, ((mkRat (350873) 1000000))⟩,
    ⟨17, true, ((mkRat (811213) 1000000))⟩,
    ⟨24, true, ((mkRat (9177) 20000))⟩,
    ⟨35, true, ((mkRat (434413) 1000000))⟩,
    ⟨46, true, ((mkRat (162709) 500000))⟩,
    ⟨47, true, ((mkRat (798563) 1000000))⟩,
    ⟨57, true, ((mkRat (383879) 1000000))⟩,
    ⟨137, true, ((mkRat (48513) 125000))⟩,
    ⟨235, true, ((mkRat (43773) 125000))⟩,
    ⟨347, true, ((mkRat (368441) 1000000))⟩,
    ⟨348, true, ((mkRat (379981) 1000000))⟩,
    ⟨368, true, ((mkRat (318867) 1000000))⟩,
    ⟨457, true, ((mkRat (291607) 1000000))⟩,
    ⟨345, true, ((mkRat (287083) 1000000))⟩,
    ⟨35, false, ((mkRat (76367) 125000))⟩,
    ⟨57, false, ((mkRat (555419) 1000000))⟩,
    ⟨135, false, ((mkRat (1627) 4000))⟩,
    ⟨36, false, ((mkRat (390013) 1000000))⟩,
    ⟨167, true, ((mkRat (93239) 250000))⟩,
    ⟨467, true, ((mkRat (192433) 500000))⟩,
    ⟨358, true, ((mkRat (103873) 250000))⟩,
    ⟨359, true, ((mkRat (58001) 500000))⟩,
    ⟨157, false, ((mkRat (462381) 1000000))⟩,
    ⟨345, false, ((mkRat (92579) 200000))⟩,
    ⟨46, false, ((mkRat (240937) 500000))⟩,
    ⟨69, true, ((mkRat (49391) 500000))⟩,
    ⟨167, false, ((mkRat (554161) 1000000))⟩,
    ⟨17, true, ((mkRat (816829) 1000000))⟩,
    ⟨16, false, ((mkRat (133511) 250000))⟩,
    ⟨47, true, ((mkRat (200821) 250000))⟩,
    ⟨89, true, ((mkRat (324649) 1000000))⟩,
    ⟨127, true, ((mkRat (332379) 500000))⟩,
    ⟨27, true, ((mkRat (63539) 250000))⟩,
    ⟨124, true, ((mkRat (38547) 250000))⟩,
    ⟨134, true, ((mkRat (139497) 1000000))⟩,
    ⟨147, true, ((mkRat (12821) 125000))⟩,
    ⟨15, true, ((mkRat (16501) 125000))⟩,
    ⟨56, true, ((mkRat (129507) 1000000))⟩,
    ⟨25, true, ((mkRat (1727) 8000))⟩,
    ⟨36, true, ((mkRat (21627) 100000))⟩,
    ⟨135, true, ((mkRat (56359) 250000))⟩,
    ⟨489, true, ((mkRat (98007) 500000))⟩,
    ⟨245, true, ((mkRat (157531) 1000000))⟩,
    ⟨136, true, ((mkRat (239169) 1000000))⟩,
    ⟨236, true, ((mkRat (82921) 500000))⟩,
    ⟨346, true, ((mkRat (127607) 500000))⟩,
    ⟨689, true, ((mkRat (134259) 1000000))⟩,
    ⟨479, true, ((mkRat (36647) 200000))⟩,
    ⟨456, true, ((mkRat (52371) 500000))⟩,
    ⟨567, true, ((mkRat (164339) 1000000))⟩,
    ⟨13, true, ((mkRat (100789) 125000))⟩,
    ⟨15, false, ((mkRat (311537) 1000000))⟩,
    ⟨16, true, ((mkRat (70903) 200000))⟩,
    ⟨17, true, ((mkRat (820471) 1000000))⟩,
    ⟨24, true, ((mkRat (233203) 500000))⟩,
    ⟨35, true, ((mkRat (438777) 1000000))⟩,
    ⟨46, true, ((mkRat (327249) 1000000))⟩,
    ⟨47, true, ((mkRat (161023) 200000))⟩,
    ⟨57, true, ((mkRat (193423) 500000))⟩,
    ⟨123, true, ((mkRat (498011) 1000000))⟩,
    ⟨235, true, ((mkRat (175921) 500000))⟩,
    ⟨347, true, ((mkRat (73847) 200000))⟩,
    ⟨348, true, ((mkRat (191007) 500000))⟩,
    ⟨368, true, ((mkRat (320259) 1000000))⟩,
    ⟨457, true, ((mkRat (296149) 1000000))⟩,
    ⟨345, true, ((mkRat (57983) 200000))⟩,
    ⟨35, false, ((mkRat (76013) 125000))⟩,
    ⟨467, true, ((mkRat (24347) 62500))⟩]
theorem bittt_node_rmpppmmmmmpmmStage0Records_eq : bittt_node_rmpppmmmmmpmmStage0Records = bittt_node_rmpppmmmmmpmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmmpmmStage0Area0_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area1_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area2_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area3_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area4_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area5_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area6_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area7_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area8_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area9_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area10_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area11_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area12_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area13_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area14_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area15_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area16_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area17_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area18_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area19_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area20_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area21_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area22_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area23_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area24_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area25_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area26_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area27_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area28_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area29_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area30_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area31_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area32_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area33_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area34_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area35_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area36_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area37_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area38_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area39_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area40_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area41_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area42_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (504,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area43_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (516,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area44_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (528,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area45_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (540,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area46_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (552,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area47_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (564,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area48_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (576,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area49_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (588,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area50_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (600,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area51_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (612,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area52_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (624,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area53_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (636,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area54_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (648,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area55_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records (660,1) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Area_checked :
    bittt_node_rmpppmmmmmpmmStage0.area.check .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmmpmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 12), (576, 12), (588, 12), (600, 12), (612, 12), (624, 12), (636, 12), (648, 12), (660, 1)] bittt_node_rmpppmmmmmpmmStage0Records_eq (by decide +kernel) bittt_node_rmpppmmmmmpmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmpmmStage0Area0_checked, bittt_node_rmpppmmmmmpmmStage0Area1_checked, bittt_node_rmpppmmmmmpmmStage0Area2_checked, bittt_node_rmpppmmmmmpmmStage0Area3_checked, bittt_node_rmpppmmmmmpmmStage0Area4_checked, bittt_node_rmpppmmmmmpmmStage0Area5_checked, bittt_node_rmpppmmmmmpmmStage0Area6_checked, bittt_node_rmpppmmmmmpmmStage0Area7_checked, bittt_node_rmpppmmmmmpmmStage0Area8_checked, bittt_node_rmpppmmmmmpmmStage0Area9_checked, bittt_node_rmpppmmmmmpmmStage0Area10_checked, bittt_node_rmpppmmmmmpmmStage0Area11_checked, bittt_node_rmpppmmmmmpmmStage0Area12_checked, bittt_node_rmpppmmmmmpmmStage0Area13_checked, bittt_node_rmpppmmmmmpmmStage0Area14_checked, bittt_node_rmpppmmmmmpmmStage0Area15_checked, bittt_node_rmpppmmmmmpmmStage0Area16_checked, bittt_node_rmpppmmmmmpmmStage0Area17_checked, bittt_node_rmpppmmmmmpmmStage0Area18_checked, bittt_node_rmpppmmmmmpmmStage0Area19_checked, bittt_node_rmpppmmmmmpmmStage0Area20_checked, bittt_node_rmpppmmmmmpmmStage0Area21_checked, bittt_node_rmpppmmmmmpmmStage0Area22_checked, bittt_node_rmpppmmmmmpmmStage0Area23_checked, bittt_node_rmpppmmmmmpmmStage0Area24_checked, bittt_node_rmpppmmmmmpmmStage0Area25_checked, bittt_node_rmpppmmmmmpmmStage0Area26_checked, bittt_node_rmpppmmmmmpmmStage0Area27_checked, bittt_node_rmpppmmmmmpmmStage0Area28_checked, bittt_node_rmpppmmmmmpmmStage0Area29_checked, bittt_node_rmpppmmmmmpmmStage0Area30_checked, bittt_node_rmpppmmmmmpmmStage0Area31_checked, bittt_node_rmpppmmmmmpmmStage0Area32_checked, bittt_node_rmpppmmmmmpmmStage0Area33_checked, bittt_node_rmpppmmmmmpmmStage0Area34_checked, bittt_node_rmpppmmmmmpmmStage0Area35_checked, bittt_node_rmpppmmmmmpmmStage0Area36_checked, bittt_node_rmpppmmmmmpmmStage0Area37_checked, bittt_node_rmpppmmmmmpmmStage0Area38_checked, bittt_node_rmpppmmmmmpmmStage0Area39_checked, bittt_node_rmpppmmmmmpmmStage0Area40_checked, bittt_node_rmpppmmmmmpmmStage0Area41_checked, bittt_node_rmpppmmmmmpmmStage0Area42_checked, bittt_node_rmpppmmmmmpmmStage0Area43_checked, bittt_node_rmpppmmmmmpmmStage0Area44_checked, bittt_node_rmpppmmmmmpmmStage0Area45_checked, bittt_node_rmpppmmmmmpmmStage0Area46_checked, bittt_node_rmpppmmmmmpmmStage0Area47_checked, bittt_node_rmpppmmmmmpmmStage0Area48_checked, bittt_node_rmpppmmmmmpmmStage0Area49_checked, bittt_node_rmpppmmmmmpmmStage0Area50_checked, bittt_node_rmpppmmmmmpmmStage0Area51_checked, bittt_node_rmpppmmmmmpmmStage0Area52_checked, bittt_node_rmpppmmmmmpmmStage0Area53_checked, bittt_node_rmpppmmmmmpmmStage0Area54_checked, bittt_node_rmpppmmmmmpmmStage0Area55_checked]

theorem bittt_node_rmpppmmmmmpmmStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmmmmpmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Factors1_checked :
    (listSlice bittt_node_rmpppmmmmmpmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Factors2_checked :
    (listSlice bittt_node_rmpppmmmmmpmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Factors3_checked :
    (listSlice bittt_node_rmpppmmmmmpmmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Factors4_checked :
    (listSlice bittt_node_rmpppmmmmmpmmStage0.coordinate.factors (32,3)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Factors_checked : bittt_node_rmpppmmmmmpmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmpmmStage0Factors0_checked, bittt_node_rmpppmmmmmpmmStage0Factors1_checked, bittt_node_rmpppmmmmmpmmStage0Factors2_checked, bittt_node_rmpppmmmmmpmmStage0Factors3_checked, bittt_node_rmpppmmmmmpmmStage0Factors4_checked]

def bittt_node_rmpppmmmmmpmmStage0CutData1 : List Cut := (bittt_node_rmpppmmmmmpmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmmpmmStage0CutBox1 : Box := [((mkRat (820471) 1000000), 1), ((mkRat (233203) 500000), (mkRat (481463) 500000)), ((mkRat (4829) 50000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (200027) 500000)), ((mkRat (25739) 200000), (mkRat (474353) 1000000)), ((mkRat (95957) 250000), (mkRat (29) 40)), ((mkRat (12783) 40000), (mkRat (322491) 500000)), ((mkRat (115671) 500000), (mkRat (611523) 1000000)), ((mkRat (423841) 500000), 1), ((mkRat (228859) 500000), (mkRat (882071) 1000000)), ((mkRat (61097) 125000), (mkRat (176321) 200000)), ((mkRat (148241) 200000), 1), ((mkRat (144697) 200000), (mkRat (881603) 1000000)), ((mkRat (63409) 200000), (mkRat (391231) 500000))]
theorem bittt_node_rmpppmmmmmpmmStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0CutData1 = some bittt_node_rmpppmmmmmpmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmmStage0CutData2 : List Cut := (bittt_node_rmpppmmmmmpmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmmpmmStage0CutBox2 : Box := [((mkRat (820471) 1000000), 1), ((mkRat (233203) 500000), (mkRat (840039) 1000000)), ((mkRat (4829) 50000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (200027) 500000)), ((mkRat (16501) 125000), (mkRat (474353) 1000000)), ((mkRat (95957) 250000), (mkRat (29) 40)), ((mkRat (12783) 40000), (mkRat (322491) 500000)), ((mkRat (115671) 500000), (mkRat (611523) 1000000)), ((mkRat (423841) 500000), 1), ((mkRat (251837) 500000), (mkRat (882071) 1000000)), ((mkRat (515853) 1000000), (mkRat (176321) 200000)), ((mkRat (148241) 200000), 1), ((mkRat (144697) 200000), (mkRat (881603) 1000000)), ((mkRat (63409) 200000), (mkRat (391231) 500000))]
theorem bittt_node_rmpppmmmmmpmmStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmmStage0CutBox1 bittt_node_rmpppmmmmmpmmStage0CutData2 = some bittt_node_rmpppmmmmmpmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmmStage0CutData3 : List Cut := (bittt_node_rmpppmmmmmpmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmmpmmStage0CutBox3 : Box := [((mkRat (820471) 1000000), 1), ((mkRat (233203) 500000), (mkRat (840039) 1000000)), ((mkRat (4829) 50000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (200027) 500000)), ((mkRat (16501) 125000), (mkRat (189853) 500000)), ((mkRat (101797) 250000), (mkRat (29) 40)), ((mkRat (70903) 200000), (mkRat (644809) 1000000)), ((mkRat (115671) 500000), (mkRat (611523) 1000000)), ((mkRat (423841) 500000), 1), ((mkRat (506617) 1000000), (mkRat (882071) 1000000)), ((mkRat (515853) 1000000), (mkRat (176321) 200000)), ((mkRat (148241) 200000), 1), ((mkRat (144697) 200000), (mkRat (881603) 1000000)), ((mkRat (63409) 200000), (mkRat (391231) 500000))]
theorem bittt_node_rmpppmmmmmpmmStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmmStage0CutBox2 bittt_node_rmpppmmmmmpmmStage0CutData3 = some bittt_node_rmpppmmmmmpmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmmStage0CutData4 : List Cut := (bittt_node_rmpppmmmmmpmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmmpmmStage0CutBox4 : Box := [((mkRat (820471) 1000000), 1), ((mkRat (233203) 500000), (mkRat (840039) 1000000)), ((mkRat (4829) 50000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (200027) 500000)), ((mkRat (16501) 125000), (mkRat (189853) 500000)), ((mkRat (225763) 500000), (mkRat (29) 40)), ((mkRat (70903) 200000), (mkRat (644809) 1000000)), ((mkRat (250509) 1000000), (mkRat (600593) 1000000)), ((mkRat (423841) 500000), 1), ((mkRat (506617) 1000000), (mkRat (882071) 1000000)), ((mkRat (515853) 1000000), (mkRat (176321) 200000)), ((mkRat (148241) 200000), 1), ((mkRat (144697) 200000), (mkRat (881603) 1000000)), ((mkRat (63409) 200000), (mkRat (716001) 1000000))]
theorem bittt_node_rmpppmmmmmpmmStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmmStage0CutBox3 bittt_node_rmpppmmmmmpmmStage0CutData4 = some bittt_node_rmpppmmmmmpmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmmStage0CutData5 : List Cut := (bittt_node_rmpppmmmmmpmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmmpmmStage0CutBox5 : Box := [((mkRat (820471) 1000000), 1), ((mkRat (233203) 500000), (mkRat (840039) 1000000)), ((mkRat (4829) 50000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (200027) 500000)), ((mkRat (134991) 1000000), (mkRat (189853) 500000)), ((mkRat (227617) 500000), (mkRat (724357) 1000000)), ((mkRat (70903) 200000), (mkRat (155609) 250000)), ((mkRat (272603) 1000000), (mkRat (600593) 1000000)), ((mkRat (423841) 500000), 1), ((mkRat (506617) 1000000), (mkRat (882071) 1000000)), ((mkRat (515853) 1000000), (mkRat (176321) 200000)), ((mkRat (148241) 200000), 1), ((mkRat (144697) 200000), (mkRat (881603) 1000000)), ((mkRat (63409) 200000), (mkRat (716001) 1000000))]
theorem bittt_node_rmpppmmmmmpmmStage0Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmmStage0CutBox4 bittt_node_rmpppmmmmmpmmStage0CutData5 = some bittt_node_rmpppmmmmmpmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmmStage0CutData6 : List Cut := (bittt_node_rmpppmmmmmpmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmmpmmStage0CutBox6 : Box := [((mkRat (820471) 1000000), 1), ((mkRat (233203) 500000), (mkRat (840039) 1000000)), ((mkRat (110709) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (9617) 25000)), ((mkRat (134991) 1000000), (mkRat (189853) 500000)), ((mkRat (227617) 500000), (mkRat (693897) 1000000)), ((mkRat (70903) 200000), (mkRat (155609) 250000)), ((mkRat (272603) 1000000), (mkRat (536503) 1000000)), ((mkRat (423841) 500000), 1), ((mkRat (506617) 1000000), (mkRat (882071) 1000000)), ((mkRat (515853) 1000000), (mkRat (176321) 200000)), ((mkRat (751109) 1000000), 1), ((mkRat (144697) 200000), (mkRat (881603) 1000000)), ((mkRat (63409) 200000), (mkRat (716001) 1000000))]
theorem bittt_node_rmpppmmmmmpmmStage0Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmmStage0CutBox5 bittt_node_rmpppmmmmmpmmStage0CutData6 = some bittt_node_rmpppmmmmmpmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmmStage0CutData7 : List Cut := (bittt_node_rmpppmmmmmpmmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmmpmmStage0CutBox7 : Box := [((mkRat (820471) 1000000), 1), ((mkRat (233203) 500000), (mkRat (840039) 1000000)), ((mkRat (110709) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (9617) 25000)), ((mkRat (134991) 1000000), (mkRat (189853) 500000)), ((mkRat (227617) 500000), (mkRat (693897) 1000000)), ((mkRat (70903) 200000), (mkRat (155609) 250000)), ((mkRat (272603) 1000000), (mkRat (536503) 1000000)), ((mkRat (85223) 100000), 1), ((mkRat (517803) 1000000), (mkRat (176349) 200000)), ((mkRat (522571) 1000000), (mkRat (175887) 200000)), ((mkRat (751109) 1000000), 1), ((mkRat (144697) 200000), (mkRat (881603) 1000000)), ((mkRat (63409) 200000), (mkRat (716001) 1000000))]
theorem bittt_node_rmpppmmmmmpmmStage0Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmmStage0CutBox6 bittt_node_rmpppmmmmmpmmStage0CutData7 = some bittt_node_rmpppmmmmmpmmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmmStage0CutData8 : List Cut := (bittt_node_rmpppmmmmmpmmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmmpmmStage0CutBox8 : Box := [((mkRat (820471) 1000000), 1), ((mkRat (233203) 500000), (mkRat (840039) 1000000)), ((mkRat (110709) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (9617) 25000)), ((mkRat (134991) 1000000), (mkRat (2917) 8000)), ((mkRat (227617) 500000), (mkRat (693897) 1000000)), ((mkRat (70903) 200000), (mkRat (155609) 250000)), ((mkRat (272603) 1000000), (mkRat (536503) 1000000)), ((mkRat (85223) 100000), 1), ((mkRat (271471) 500000), (mkRat (176349) 200000)), ((mkRat (522571) 1000000), (mkRat (175887) 200000)), ((mkRat (751109) 1000000), 1), ((mkRat (144697) 200000), (mkRat (109923) 125000)), ((mkRat (66301) 200000), (mkRat (357887) 500000))]
theorem bittt_node_rmpppmmmmmpmmStage0Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmmStage0CutBox7 bittt_node_rmpppmmmmmpmmStage0CutData8 = some bittt_node_rmpppmmmmmpmmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmmStage0CutData9 : List Cut := (bittt_node_rmpppmmmmmpmmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmpppmmmmmpmmStage0CutBox9 : Box := [((mkRat (820471) 1000000), 1), ((mkRat (233203) 500000), (mkRat (840039) 1000000)), ((mkRat (110709) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (9617) 25000)), ((mkRat (16917) 125000), (mkRat (2917) 8000)), ((mkRat (18413) 40000), (mkRat (693897) 1000000)), ((mkRat (70903) 200000), (mkRat (616177) 1000000)), ((mkRat (285481) 1000000), (mkRat (536503) 1000000)), ((mkRat (85223) 100000), 1), ((mkRat (271471) 500000), (mkRat (176349) 200000)), ((mkRat (522571) 1000000), (mkRat (175887) 200000)), ((mkRat (751109) 1000000), 1), ((mkRat (724829) 1000000), (mkRat (109923) 125000)), ((mkRat (66301) 200000), (mkRat (357887) 500000))]
theorem bittt_node_rmpppmmmmmpmmStage0Cut9_checked : fastRefineBox (bittt_node_rmpppmmmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmmStage0CutBox8 bittt_node_rmpppmmmmmpmmStage0CutData9 = some bittt_node_rmpppmmmmmpmmStage0CutBox9 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmmStage0CutData10 : List Cut := (bittt_node_rmpppmmmmmpmmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmpppmmmmmpmmStage0CutBox10 : Box := [((mkRat (820471) 1000000), 1), ((mkRat (233203) 500000), (mkRat (840039) 1000000)), ((mkRat (110709) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (358943) 1000000)), ((mkRat (16917) 125000), (mkRat (2917) 8000)), ((mkRat (18413) 40000), (mkRat (693691) 1000000)), ((mkRat (70903) 200000), (mkRat (616177) 1000000)), ((mkRat (285481) 1000000), (mkRat (536409) 1000000)), ((mkRat (106951) 125000), 1), ((mkRat (271471) 500000), (mkRat (176349) 200000)), ((mkRat (522571) 1000000), (mkRat (175887) 200000)), ((mkRat (751853) 1000000), 1), ((mkRat (724829) 1000000), (mkRat (109923) 125000)), ((mkRat (66301) 200000), (mkRat (357887) 500000))]
theorem bittt_node_rmpppmmmmmpmmStage0Cut10_checked : fastRefineBox (bittt_node_rmpppmmmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmmStage0CutBox9 bittt_node_rmpppmmmmmpmmStage0CutData10 = some bittt_node_rmpppmmmmmpmmStage0CutBox10 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmmStage0CutData11 : List Cut := (bittt_node_rmpppmmmmmpmmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmpppmmmmmpmmStage0CutBox11 : Box := [((mkRat (820471) 1000000), (mkRat (19849) 20000)), ((mkRat (233203) 500000), (mkRat (840039) 1000000)), ((mkRat (110709) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (358943) 1000000)), ((mkRat (16917) 125000), (mkRat (356699) 1000000)), ((mkRat (18413) 40000), (mkRat (693691) 1000000)), ((mkRat (357211) 1000000), (mkRat (616177) 1000000)), ((mkRat (285481) 1000000), (mkRat (536409) 1000000)), ((mkRat (106951) 125000), 1), ((mkRat (271471) 500000), (mkRat (176349) 200000)), ((mkRat (522571) 1000000), (mkRat (109923) 125000)), ((mkRat (751853) 1000000), 1), ((mkRat (724829) 1000000), (mkRat (109923) 125000)), ((mkRat (66301) 200000), (mkRat (715599) 1000000))]
theorem bittt_node_rmpppmmmmmpmmStage0Cut11_checked : fastRefineBox (bittt_node_rmpppmmmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmmStage0CutBox10 bittt_node_rmpppmmmmmpmmStage0CutData11 = some bittt_node_rmpppmmmmmpmmStage0CutBox11 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmmStage0CutData12 : List Cut := (bittt_node_rmpppmmmmmpmmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmpppmmmmmpmmStage0CutBox12 : Box := [((mkRat (820471) 1000000), (mkRat (19849) 20000)), ((mkRat (233203) 500000), (mkRat (840039) 1000000)), ((mkRat (110709) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (358943) 1000000)), ((mkRat (13581) 100000), (mkRat (356699) 1000000)), ((mkRat (230291) 500000), (mkRat (693691) 1000000)), ((mkRat (357211) 1000000), (mkRat (615969) 1000000)), ((mkRat (8967) 31250), (mkRat (268029) 500000)), ((mkRat (106951) 125000), 1), ((mkRat (271471) 500000), (mkRat (176349) 200000)), ((mkRat (522571) 1000000), (mkRat (109923) 125000)), ((mkRat (751853) 1000000), 1), ((mkRat (724829) 1000000), (mkRat (109923) 125000)), ((mkRat (66301) 200000), (mkRat (715599) 1000000))]
theorem bittt_node_rmpppmmmmmpmmStage0Cut12_checked : fastRefineBox (bittt_node_rmpppmmmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmmStage0CutBox11 bittt_node_rmpppmmmmmpmmStage0CutData12 = some bittt_node_rmpppmmmmmpmmStage0CutBox12 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmmStage0CutData13 : List Cut := (bittt_node_rmpppmmmmmpmmStage0.coordinate.updates.drop 60).take 1
def bittt_node_rmpppmmmmmpmmStage0CutBox13 : Box := [((mkRat (820471) 1000000), (mkRat (19849) 20000)), ((mkRat (233203) 500000), (mkRat (840039) 1000000)), ((mkRat (110709) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (358943) 1000000)), ((mkRat (13581) 100000), (mkRat (356699) 1000000)), ((mkRat (230291) 500000), (mkRat (686883) 1000000)), ((mkRat (357211) 1000000), (mkRat (615969) 1000000)), ((mkRat (8967) 31250), (mkRat (268029) 500000)), ((mkRat (106951) 125000), 1), ((mkRat (271471) 500000), (mkRat (176349) 200000)), ((mkRat (522571) 1000000), (mkRat (109923) 125000)), ((mkRat (751853) 1000000), 1), ((mkRat (724829) 1000000), (mkRat (109923) 125000)), ((mkRat (66301) 200000), (mkRat (715599) 1000000))]
theorem bittt_node_rmpppmmmmmpmmStage0Cut13_checked : fastRefineBox (bittt_node_rmpppmmmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmmStage0CutBox12 bittt_node_rmpppmmmmmpmmStage0CutData13 = some bittt_node_rmpppmmmmmpmmStage0CutBox13 := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0.coordinate.updates = some bittt_node_rmpppmmmmmpmmStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmmpmmStage0CutData1 ++ (bittt_node_rmpppmmmmmpmmStage0CutData2 ++ (bittt_node_rmpppmmmmmpmmStage0CutData3 ++ (bittt_node_rmpppmmmmmpmmStage0CutData4 ++ (bittt_node_rmpppmmmmmpmmStage0CutData5 ++ (bittt_node_rmpppmmmmmpmmStage0CutData6 ++ (bittt_node_rmpppmmmmmpmmStage0CutData7 ++ (bittt_node_rmpppmmmmmpmmStage0CutData8 ++ (bittt_node_rmpppmmmmmpmmStage0CutData9 ++ (bittt_node_rmpppmmmmmpmmStage0CutData10 ++ (bittt_node_rmpppmmmmmpmmStage0CutData11 ++ (bittt_node_rmpppmmmmmpmmStage0CutData12 ++ (bittt_node_rmpppmmmmmpmmStage0CutData13))))))))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmmpmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmmpmmStage0CutBox13 = bittt_node_rmpppmmmmmpmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmmStage0Input updates = some bittt_node_rmpppmmmmmpmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmmpmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmmpmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmmpmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpmmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpmmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpmmStage0Cut8_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpmmStage0Cut9_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpmmStage0Cut10_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpmmStage0Cut11_checked (fastRefineBox_compose bittt_node_rmpppmmmmmpmmStage0Cut12_checked (bittt_node_rmpppmmmmmpmmStage0Cut13_checked))))))))))))))

theorem bittt_node_rmpppmmmmmpmmStage0Coordinate_checked :
    bittt_node_rmpppmmmmmpmmStage0.coordinate.check .bittt bittt_node_rmpppmmmmmpmmStage0Input bittt_node_rmpppmmmmmpmmStage0Facts6 bittt_node_rmpppmmmmmpmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmmpmmStage0Factors_checked bittt_node_rmpppmmmmmpmmStage0Cuts_checked

theorem bittt_node_rmpppmmmmmpmmStage0_checked : bittt_node_rmpppmmmmmpmmStage0.check .bittt bittt_node_rmpppmmmmmpmmStage0Input (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmmpmmStage0Signs_checked bittt_node_rmpppmmmmmpmmStage0Area_checked (bittt_node_rmpppmmmmmpmmStage0Records_eq ▸ bittt_node_rmpppmmmmmpmmStage0Coordinate_checked)

def bittt_node_rmpppmmmmmpmmEndInput : Box := [((mkRat (820471) 1000000), (mkRat (19849) 20000)), ((mkRat (233203) 500000), (mkRat (840039) 1000000)), ((mkRat (110709) 1000000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (358943) 1000000)), ((mkRat (13581) 100000), (mkRat (356699) 1000000)), ((mkRat (230291) 500000), (mkRat (686883) 1000000)), ((mkRat (357211) 1000000), (mkRat (615969) 1000000)), ((mkRat (8967) 31250), (mkRat (268029) 500000)), ((mkRat (106951) 125000), 1), ((mkRat (271471) 500000), (mkRat (176349) 200000)), ((mkRat (522571) 1000000), (mkRat (109923) 125000)), ((mkRat (751853) 1000000), 1), ((mkRat (724829) 1000000), (mkRat (109923) 125000)), ((mkRat (66301) 200000), (mkRat (715599) 1000000))]

def bittt_node_rmpppmmmmmpmmEndFacts0 : List SFact := (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmpppmmmmmpmmEndSignData1 : List SignStep := (bittt_node_rmpppmmmmmpmmEnd.signs.drop 0).take 8
def bittt_node_rmpppmmmmmpmmEndFacts1 : List SFact := bittt_node_rmpppmmmmmpmmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpmmEndFacts0
theorem bittt_node_rmpppmmmmmpmmEndSigns1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts0 bittt_node_rmpppmmmmmpmmEndSignData1 = some bittt_node_rmpppmmmmmpmmEndFacts1 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmmEndSignData2 : List SignStep := (bittt_node_rmpppmmmmmpmmEnd.signs.drop 8).take 8
def bittt_node_rmpppmmmmmpmmEndFacts2 : List SFact := bittt_node_rmpppmmmmmpmmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpmmEndFacts1
theorem bittt_node_rmpppmmmmmpmmEndSigns2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts1 bittt_node_rmpppmmmmmpmmEndSignData2 = some bittt_node_rmpppmmmmmpmmEndFacts2 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmmEndSignData3 : List SignStep := (bittt_node_rmpppmmmmmpmmEnd.signs.drop 16).take 8
def bittt_node_rmpppmmmmmpmmEndFacts3 : List SFact := bittt_node_rmpppmmmmmpmmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpmmEndFacts2
theorem bittt_node_rmpppmmmmmpmmEndSigns3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts2 bittt_node_rmpppmmmmmpmmEndSignData3 = some bittt_node_rmpppmmmmmpmmEndFacts3 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmmEndSignData4 : List SignStep := (bittt_node_rmpppmmmmmpmmEnd.signs.drop 24).take 8
def bittt_node_rmpppmmmmmpmmEndFacts4 : List SFact := bittt_node_rmpppmmmmmpmmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpmmEndFacts3
theorem bittt_node_rmpppmmmmmpmmEndSigns4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts3 bittt_node_rmpppmmmmmpmmEndSignData4 = some bittt_node_rmpppmmmmmpmmEndFacts4 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmmEndSignData5 : List SignStep := (bittt_node_rmpppmmmmmpmmEnd.signs.drop 32).take 8
def bittt_node_rmpppmmmmmpmmEndFacts5 : List SFact := bittt_node_rmpppmmmmmpmmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpmmEndFacts4
theorem bittt_node_rmpppmmmmmpmmEndSigns5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts4 bittt_node_rmpppmmmmmpmmEndSignData5 = some bittt_node_rmpppmmmmmpmmEndFacts5 := by
  decide +kernel

def bittt_node_rmpppmmmmmpmmEndSignData6 : List SignStep := (bittt_node_rmpppmmmmmpmmEnd.signs.drop 40).take 2
def bittt_node_rmpppmmmmmpmmEndFacts6 : List SFact := bittt_node_rmpppmmmmmpmmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmmpmmEndFacts5
theorem bittt_node_rmpppmmmmmpmmEndSigns6_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts5 bittt_node_rmpppmmmmmpmmEndSignData6 = some bittt_node_rmpppmmmmmpmmEndFacts6 := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndSigns_checked :
    replaySigns .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts0 bittt_node_rmpppmmmmmpmmEnd.signs = some bittt_node_rmpppmmmmmpmmEndFacts6 := by
  let chunks := bittt_node_rmpppmmmmmpmmEndSignData1 ++ (bittt_node_rmpppmmmmmpmmEndSignData2 ++ (bittt_node_rmpppmmmmmpmmEndSignData3 ++ (bittt_node_rmpppmmmmmpmmEndSignData4 ++ (bittt_node_rmpppmmmmmpmmEndSignData5 ++ (bittt_node_rmpppmmmmmpmmEndSignData6)))))
  have hSteps : chunks = bittt_node_rmpppmmmmmpmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts0 steps = some bittt_node_rmpppmmmmmpmmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmmpmmEndSigns1_checked (replaySigns_compose bittt_node_rmpppmmmmmpmmEndSigns2_checked (replaySigns_compose bittt_node_rmpppmmmmmpmmEndSigns3_checked (replaySigns_compose bittt_node_rmpppmmmmmpmmEndSigns4_checked (replaySigns_compose bittt_node_rmpppmmmmmpmmEndSigns5_checked (bittt_node_rmpppmmmmmpmmEndSigns6_checked))))))

theorem bittt_node_rmpppmmmmmpmmEndSeeds0_checked :
    (listSlice bittt_node_rmpppmmmmmpmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndSeeds1_checked :
    (listSlice bittt_node_rmpppmmmmmpmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndSeeds2_checked :
    (listSlice bittt_node_rmpppmmmmmpmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndSeeds3_checked :
    (listSlice bittt_node_rmpppmmmmmpmmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndSeeds4_checked :
    (listSlice bittt_node_rmpppmmmmmpmmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndSeeds5_checked :
    (listSlice bittt_node_rmpppmmmmmpmmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndSeeds6_checked :
    (listSlice bittt_node_rmpppmmmmmpmmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndSeeds7_checked :
    (listSlice bittt_node_rmpppmmmmmpmmEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndSeeds8_checked :
    (listSlice bittt_node_rmpppmmmmmpmmEnd.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndSeeds9_checked :
    (listSlice bittt_node_rmpppmmmmmpmmEnd.area.seeds (72,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndSeeds10_checked :
    (listSlice bittt_node_rmpppmmmmmpmmEnd.area.seeds (80,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndSeeds_checked : bittt_node_rmpppmmmmmpmmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 8), (80, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmpmmEndSeeds0_checked, bittt_node_rmpppmmmmmpmmEndSeeds1_checked, bittt_node_rmpppmmmmmpmmEndSeeds2_checked, bittt_node_rmpppmmmmmpmmEndSeeds3_checked, bittt_node_rmpppmmmmmpmmEndSeeds4_checked, bittt_node_rmpppmmmmmpmmEndSeeds5_checked, bittt_node_rmpppmmmmmpmmEndSeeds6_checked, bittt_node_rmpppmmmmmpmmEndSeeds7_checked, bittt_node_rmpppmmmmmpmmEndSeeds8_checked, bittt_node_rmpppmmmmmpmmEndSeeds9_checked, bittt_node_rmpppmmmmmpmmEndSeeds10_checked]

def bittt_node_rmpppmmmmmpmmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (820471) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (11142816651) 100000000000))⟩,
    ⟨17, true, ((mkRat (87750193921) 125000000000))⟩,
    ⟨18, true, ((mkRat (428754350941) 1000000000000))⟩,
    ⟨19, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (233203) 500000))⟩,
    ⟨25, true, ((mkRat (53704552073) 250000000000))⟩,
    ⟨27, true, ((mkRat (63307851613) 250000000000))⟩,
    ⟨34, true, ((mkRat (193996810193) 226750000000))⟩,
    ⟨35, true, ((mkRat (71888541449) 226750000000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (279) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (468866367737) 1000000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (26652832133) 125000000000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨358, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (19849) 20000))⟩,
    ⟨16, false, ((mkRat (12226368681) 20000000000))⟩,
    ⟨17, false, ((mkRat (19849) 20000))⟩,
    ⟨18, false, ((mkRat (2181861627) 2500000000))⟩,
    ⟨19, false, ((mkRat (2181861627) 2500000000))⟩,
    ⟨34, false, ((mkRat (989704063) 1000000000))⟩,
    ⟨35, false, ((mkRat (67184761071) 100000000000))⟩,
    ⟨38, false, ((mkRat (942146687161) 1000000000000))⟩,
    ⟨46, false, ((mkRat (73660401) 125000000))⟩,
    ⟨47, false, ((mkRat (474753197) 500000000))⟩,
    ⟨48, false, ((mkRat (809461671) 1000000000))⟩,
    ⟨49, false, ((mkRat (169710807) 200000000))⟩,
    ⟨57, false, ((mkRat (30657302349) 50000000000))⟩,
    ⟨59, false, ((mkRat (279506113011) 500000000000))⟩,
    ⟨123, false, ((mkRat (6505521107031) 9070000000000))⟩,
    ⟨124, false, ((mkRat (55664210473) 125000000000))⟩,
    ⟨127, false, ((mkRat (94081652377) 100000000000))⟩,
    ⟨138, false, ((mkRat (50230146663) 62500000000))⟩,
    ⟨157, false, ((mkRat (10336663079) 20000000000))⟩,
    ⟨235, false, ((mkRat (226548408450157) 453500000000000))⟩,
    ⟨347, false, ((mkRat (174832413) 250000000))⟩,
    ⟨348, false, ((mkRat (43707763359) 62500000000))⟩,
    ⟨367, false, ((mkRat (123903364851) 250000000000))⟩,
    ⟨458, false, ((mkRat (13255927641) 31250000000))⟩,
    ⟨478, false, ((mkRat (11231971821) 31250000000))⟩,
    ⟨12, true, ((mkRat (209623) 500000))⟩,
    ⟨16, true, ((mkRat (74357) 250000))⟩,
    ⟨39, false, ((mkRat (570147) 1000000))⟩,
    ⟨36, true, ((mkRat (82889) 500000))⟩,
    ⟨69, true, ((mkRat (95301) 1000000))⟩,
    ⟨134, true, ((mkRat (2929) 25000))⟩,
    ⟨135, true, ((mkRat (14177) 100000))⟩,
    ⟨124, true, ((mkRat (101103) 1000000))⟩,
    ⟨138, true, ((mkRat (313447) 1000000))⟩,
    ⟨136, true, ((mkRat (74277) 500000))⟩,
    ⟨39, true, ((mkRat (51517) 250000))⟩,
    ⟨134, true, ((mkRat (2607) 20000))⟩,
    ⟨178, true, ((mkRat (24021) 250000))⟩,
    ⟨139, true, ((mkRat (19729) 200000))⟩,
    ⟨489, true, ((mkRat (158711) 1000000))⟩,
    ⟨135, true, ((mkRat (21643) 125000))⟩,
    ⟨236, true, ((mkRat (30761) 250000))⟩,
    ⟨345, true, ((mkRat (201311) 1000000))⟩,
    ⟨136, true, ((mkRat (179257) 1000000))⟩,
    ⟨346, true, ((mkRat (184059) 1000000))⟩,
    ⟨56, true, ((mkRat (58481) 500000))⟩,
    ⟨36, true, ((mkRat (89743) 500000))⟩,
    ⟨567, true, ((mkRat (16643) 125000))⟩,
    ⟨157, true, ((mkRat (1119) 6250))⟩,
    ⟨159, true, ((mkRat (75623) 500000))⟩,
    ⟨345, true, ((mkRat (205657) 1000000))⟩,
    ⟨169, true, ((mkRat (17301) 100000))⟩,
    ⟨167, true, ((mkRat (48931) 200000))⟩,
    ⟨467, true, ((mkRat (48079) 200000))⟩,
    ⟨678, true, ((mkRat (115861) 1000000))⟩,
    ⟨179, true, ((mkRat (8437) 50000))⟩,
    ⟨479, true, ((mkRat (3291) 20000))⟩,
    ⟨458, true, ((mkRat (27427) 250000))⟩,
    ⟨456, true, ((mkRat (13031) 125000))⟩,
    ⟨568, true, ((mkRat (2843) 20000))⟩,
    ⟨569, true, ((mkRat (97909) 1000000))⟩,
    ⟨267, true, ((mkRat (87053) 500000))⟩,
    ⟨689, true, ((mkRat (98041) 1000000))⟩,
    ⟨189, true, ((mkRat (177057) 1000000))⟩,
    ⟨16, true, ((mkRat (32139) 100000))⟩,
    ⟨16, false, ((mkRat (302217) 500000))⟩,
    ⟨35, true, ((mkRat (48681) 125000))⟩,
    ⟨37, true, ((mkRat (98017) 250000))⟩,
    ⟨46, true, ((mkRat (31421) 100000))⟩,
    ⟨48, true, ((mkRat (73927) 250000))⟩,
    ⟨57, true, ((mkRat (171553) 500000))⟩,
    ⟨78, true, ((mkRat (301861) 1000000))⟩,
    ⟨89, true, ((mkRat (143171) 500000))⟩,
    ⟨123, true, ((mkRat (395301) 1000000))⟩,
    ⟨137, true, ((mkRat (72077) 200000))⟩,
    ⟨235, true, ((mkRat (77261) 250000))⟩,
    ⟨347, true, ((mkRat (7011) 20000))⟩,
    ⟨348, true, ((mkRat (344711) 1000000))⟩,
    ⟨368, true, ((mkRat (284041) 1000000))⟩,
    ⟨457, true, ((mkRat (226767) 1000000))⟩,
    ⟨458, true, ((mkRat (1253) 8000))⟩,
    ⟨468, true, ((mkRat (105563) 500000))⟩,
    ⟨469, true, ((mkRat (201553) 1000000))⟩,
    ⟨345, true, ((mkRat (251833) 1000000))⟩,
    ⟨459, true, ((mkRat (205483) 1000000))⟩,
    ⟨579, true, ((mkRat (13457) 125000))⟩,
    ⟨36, true, ((mkRat (203849) 1000000))⟩,
    ⟨46, false, ((mkRat (23101) 40000))⟩,
    ⟨15, true, ((mkRat (113693) 1000000))⟩,
    ⟨35, false, ((mkRat (80609) 125000))⟩,
    ⟨57, false, ((mkRat (290919) 500000))⟩,
    ⟨59, false, ((mkRat (533537) 1000000))⟩,
    ⟨578, true, ((mkRat (29229) 200000))⟩,
    ⟨167, true, ((mkRat (287349) 1000000))⟩,
    ⟨169, true, ((mkRat (201131) 1000000))⟩,
    ⟨467, true, ((mkRat (316599) 1000000))⟩,
    ⟨469, true, ((mkRat (215229) 1000000))⟩,
    ⟨149, true, ((mkRat (104351) 1000000))⟩,
    ⟨358, true, ((mkRat (370329) 1000000))⟩,
    ⟨359, true, ((mkRat (113409) 1000000))⟩,
    ⟨157, false, ((mkRat (100603) 200000))⟩,
    ⟨36, true, ((mkRat (10677) 50000))⟩,
    ⟨69, true, ((mkRat (98749) 1000000))⟩,
    ⟨678, true, ((mkRat (5839) 40000))⟩,
    ⟨236, true, ((mkRat (66493) 500000))⟩,
    ⟨19, false, ((mkRat (431457) 500000))⟩,
    ⟨36, false, ((mkRat (387453) 1000000))⟩,
    ⟨146, true, ((mkRat (101461) 1000000))⟩,
    ⟨49, false, ((mkRat (834119) 1000000))⟩,
    ⟨569, true, ((mkRat (12629) 125000))⟩,
    ⟨489, true, ((mkRat (81199) 500000))⟩,
    ⟨589, true, ((mkRat (46429) 250000))⟩,
    ⟨234, true, ((mkRat (258893) 1000000))⟩,
    ⟨12, true, ((mkRat (421511) 1000000))⟩,
    ⟨16, true, ((mkRat (64731) 200000))⟩,
    ⟨17, true, ((mkRat (176001) 250000))⟩,
    ⟨16, false, ((mkRat (281517) 500000))⟩,
    ⟨35, true, ((mkRat (211751) 500000))⟩,
    ⟨47, true, ((mkRat (723809) 1000000))⟩,
    ⟨48, true, ((mkRat (2741) 8000))⟩,
    ⟨46, false, ((mkRat (520141) 1000000))⟩,
    ⟨78, true, ((mkRat (13279) 40000))⟩,
    ⟨127, true, ((mkRat (110891) 200000))⟩,
    ⟨235, true, ((mkRat (159493) 500000))⟩,
    ⟨348, true, ((mkRat (174199) 500000))⟩,
    ⟨357, true, ((mkRat (62813) 200000))⟩,
    ⟨358, true, ((mkRat (3137) 8000))⟩,
    ⟨15, true, ((mkRat (116893) 1000000))⟩,
    ⟨124, true, ((mkRat (14963) 125000))⟩,
    ⟨138, true, ((mkRat (95057) 250000))⟩,
    ⟨139, true, ((mkRat (104237) 1000000))⟩,
    ⟨134, true, ((mkRat (138323) 1000000))⟩,
    ⟨147, true, ((mkRat (23461) 250000))⟩,
    ⟨135, true, ((mkRat (201649) 1000000))⟩,
    ⟨159, true, ((mkRat (178111) 1000000))⟩,
    ⟨489, true, ((mkRat (186537) 1000000))⟩,
    ⟨136, true, ((mkRat (8297) 40000))⟩,
    ⟨236, true, ((mkRat (154129) 1000000))⟩,
    ⟨346, true, ((mkRat (226191) 1000000))⟩,
    ⟨56, true, ((mkRat (34313) 250000))⟩,
    ⟨157, true, ((mkRat (113341) 500000))⟩,
    ⟨167, true, ((mkRat (9579) 31250))⟩,
    ⟨678, true, ((mkRat (74859) 500000))⟩,
    ⟨179, true, ((mkRat (17553) 100000))⟩,
    ⟨479, true, ((mkRat (174343) 1000000))⟩,
    ⟨456, true, ((mkRat (6751) 62500))⟩,
    ⟨568, true, ((mkRat (78897) 500000))⟩,
    ⟨567, true, ((mkRat (79709) 500000))⟩,
    ⟨267, true, ((mkRat (92779) 500000))⟩,
    ⟨689, true, ((mkRat (1481) 12500))⟩,
    ⟨16, true, ((mkRat (69429) 200000))⟩,
    ⟨17, true, ((mkRat (746673) 1000000))⟩,
    ⟨35, true, ((mkRat (27737) 62500))⟩,
    ⟨46, true, ((mkRat (84567) 250000))⟩,
    ⟨47, true, ((mkRat (747867) 1000000))⟩,
    ⟨467, false, ((mkRat (518239) 1000000))⟩,
    ⟨57, true, ((mkRat (38967) 100000))⟩,
    ⟨78, true, ((mkRat (167859) 500000))⟩,
    ⟨89, true, ((mkRat (310229) 1000000))⟩,
    ⟨137, true, ((mkRat (372767) 1000000))⟩,
    ⟨235, true, ((mkRat (340129) 1000000))⟩,
    ⟨347, true, ((mkRat (360343) 1000000))⟩,
    ⟨348, true, ((mkRat (372537) 1000000))⟩,
    ⟨368, true, ((mkRat (1903) 6250))⟩,
    ⟨457, true, ((mkRat (258119) 1000000))⟩,
    ⟨469, true, ((mkRat (221053) 1000000))⟩,
    ⟨345, true, ((mkRat (55007) 200000))⟩,
    ⟨459, true, ((mkRat (9039) 40000))⟩,
    ⟨36, true, ((mkRat (26753) 125000))⟩,
    ⟨15, true, ((mkRat (118799) 1000000))⟩,
    ⟨25, true, ((mkRat (217879) 1000000))⟩,
    ⟨35, false, ((mkRat (62167) 100000))⟩,
    ⟨57, false, ((mkRat (279789) 500000))⟩,
    ⟨567, false, ((mkRat (34183) 125000))⟩,
    ⟨578, true, ((mkRat (3209) 20000))⟩,
    ⟨167, true, ((mkRat (336723) 1000000))⟩,
    ⟨169, true, ((mkRat (27237) 125000))⟩,
    ⟨467, true, ((mkRat (11061) 31250))⟩,
    ⟨469, true, ((mkRat (228687) 1000000))⟩,
    ⟨149, true, ((mkRat (107923) 1000000))⟩,
    ⟨357, true, ((mkRat (40493) 125000))⟩,
    ⟨358, true, ((mkRat (6302) 15625))⟩,
    ⟨359, true, ((mkRat (364) 3125))⟩,
    ⟨157, false, ((mkRat (224719) 500000))⟩,
    ⟨345, false, ((mkRat (451307) 1000000))⟩,
    ⟨36, true, ((mkRat (111737) 500000))⟩,
    ⟨46, false, ((mkRat (100511) 200000))⟩,
    ⟨69, true, ((mkRat (50553) 500000))⟩,
    ⟨678, true, ((mkRat (31909) 200000))⟩,
    ⟨36, false, ((mkRat (37289) 100000))⟩,
    ⟨146, true, ((mkRat (13301) 125000))⟩,
    ⟨569, true, ((mkRat (103829) 1000000))⟩,
    ⟨589, true, ((mkRat (40873) 200000))⟩,
    ⟨12, true, ((mkRat (214839) 500000))⟩,
    ⟨16, true, ((mkRat (349051) 1000000))⟩,
    ⟨17, true, ((mkRat (389387) 500000))⟩,
    ⟨35, true, ((mkRat (226863) 500000))⟩,
    ⟨47, true, ((mkRat (39261) 50000))⟩,
    ⟨78, true, ((mkRat (69109) 200000))⟩,
    ⟨127, true, ((mkRat (615281) 1000000))⟩,
    ⟨358, true, ((mkRat (82769) 200000))⟩,
    ⟨27, true, ((mkRat (5171) 20000))⟩,
    ⟨124, true, ((mkRat (29347) 200000))⟩,
    ⟨138, true, ((mkRat (40583) 100000))⟩,
    ⟨147, true, ((mkRat (100899) 1000000))⟩,
    ⟨134, true, ((mkRat (70987) 500000))⟩,
    ⟨15, true, ((mkRat (135051) 1000000))⟩,
    ⟨69, true, ((mkRat (50871) 500000))⟩,
    ⟨136, true, ((mkRat (41879) 200000))⟩,
    ⟨135, true, ((mkRat (214283) 1000000))⟩,
    ⟨159, true, ((mkRat (46991) 250000))⟩,
    ⟨489, true, ((mkRat (41841) 200000))⟩,
    ⟨136, true, ((mkRat (230203) 1000000))⟩,
    ⟨236, true, ((mkRat (82329) 500000))⟩,
    ⟨346, true, ((mkRat (62973) 250000))⟩,
    ⟨56, true, ((mkRat (71759) 500000))⟩,
    ⟨157, true, ((mkRat (128011) 500000))⟩,
    ⟨167, true, ((mkRat (8797) 25000))⟩,
    ⟨678, true, ((mkRat (162063) 1000000))⟩,
    ⟨179, true, ((mkRat (92719) 500000))⟩,
    ⟨479, true, ((mkRat (45697) 250000))⟩,
    ⟨139, true, ((mkRat (26821) 250000))⟩,
    ⟨456, true, ((mkRat (109417) 1000000))⟩,
    ⟨567, true, ((mkRat (21173) 125000))⟩,
    ⟨16, false, ((mkRat (538773) 1000000))⟩,
    ⟨16, true, ((mkRat (371569) 1000000))⟩,
    ⟨17, true, ((mkRat (816449) 1000000))⟩,
    ⟨35, true, ((mkRat (57499) 125000))⟩,
    ⟨46, true, ((mkRat (69187) 200000))⟩,
    ⟨47, true, ((mkRat (792887) 1000000))⟩,
    ⟨467, false, ((mkRat (127643) 250000))⟩,
    ⟨57, true, ((mkRat (202951) 500000))⟩,
    ⟨78, true, ((mkRat (348063) 1000000))⟩,
    ⟨137, true, ((mkRat (192861) 500000))⟩,
    ⟨347, true, ((mkRat (92197) 250000))⟩,
    ⟨348, true, ((mkRat (79041) 200000))⟩,
    ⟨457, true, ((mkRat (143381) 500000))⟩,
    ⟨469, true, ((mkRat (58941) 250000))⟩,
    ⟨345, true, ((mkRat (2927) 10000))⟩,
    ⟨459, true, ((mkRat (241133) 1000000))⟩,
    ⟨36, true, ((mkRat (27959) 125000))⟩,
    ⟨35, false, ((mkRat (120801) 200000))⟩,
    ⟨57, false, ((mkRat (542631) 1000000))⟩,
    ⟨135, false, ((mkRat (185969) 500000))⟩,
    ⟨567, false, ((mkRat (2063) 8000))⟩,
    ⟨167, true, ((mkRat (37313) 100000))⟩,
    ⟨169, true, ((mkRat (113749) 500000))⟩,
    ⟨467, true, ((mkRat (384181) 1000000))⟩,
    ⟨469, true, ((mkRat (240393) 1000000))⟩,
    ⟨345, false, ((mkRat (10839) 25000))⟩,
    ⟨458, false, ((mkRat (104837) 250000))⟩,
    ⟨36, true, ((mkRat (2833) 12500))⟩,
    ⟨46, false, ((mkRat (236163) 500000))⟩,
    ⟨69, true, ((mkRat (101857) 1000000))⟩,
    ⟨167, false, ((mkRat (523781) 1000000))⟩,
    ⟨678, true, ((mkRat (166509) 1000000))⟩,
    ⟨146, true, ((mkRat (2803) 25000))⟩,
    ⟨17, true, ((mkRat (837699) 1000000))⟩,
    ⟨19, true, ((mkRat (175231) 250000))⟩,
    ⟨35, true, ((mkRat (231579) 500000))⟩,
    ⟨47, true, ((mkRat (205779) 250000))⟩,
    ⟨78, true, ((mkRat (352509) 1000000))⟩,
    ⟨147, true, ((mkRat (105253) 1000000))⟩,
    ⟨134, true, ((mkRat (76279) 500000))⟩,
    ⟨15, true, ((mkRat (145313) 1000000))⟩,
    ⟨56, true, ((mkRat (152143) 1000000))⟩,
    ⟨36, true, ((mkRat (47759) 200000))⟩,
    ⟨136, true, ((mkRat (14699) 62500))⟩,
    ⟨135, true, ((mkRat (9323) 40000))⟩,
    ⟨138, true, ((mkRat (443707) 1000000))⟩,
    ⟨136, true, ((mkRat (31339) 125000))⟩,
    ⟨346, true, ((mkRat (270293) 1000000))⟩,
    ⟨157, true, ((mkRat (8901) 31250))⟩,
    ⟨167, true, ((mkRat (391383) 1000000))⟩,
    ⟨179, true, ((mkRat (195677) 1000000))⟩,
    ⟨479, true, ((mkRat (94383) 500000))⟩,
    ⟨139, true, ((mkRat (57) 500))⟩,
    ⟨456, true, ((mkRat (112273) 1000000))⟩,
    ⟨567, true, ((mkRat (89257) 500000))⟩,
    ⟨16, false, ((mkRat (502943) 1000000))⟩,
    ⟨16, true, ((mkRat (48807) 125000))⟩,
    ⟨17, true, ((mkRat (874839) 1000000))⟩,
    ⟨35, true, ((mkRat (241969) 500000))⟩,
    ⟨46, true, ((mkRat (44677) 125000))⟩,
    ⟨47, true, ((mkRat (834597) 1000000))⟩,
    ⟨467, false, ((mkRat (499091) 1000000))⟩,
    ⟨57, true, ((mkRat (423657) 1000000))⟩,
    ⟨137, true, ((mkRat (402677) 1000000))⟩,
    ⟨347, true, ((mkRat (187383) 500000))⟩,
    ⟨467, true, ((mkRat (98883) 250000))⟩,
    ⟨345, true, ((mkRat (158283) 500000))⟩,
    ⟨457, true, ((mkRat (161993) 500000))⟩,
    ⟨35, false, ((mkRat (580139) 1000000))⟩,
    ⟨57, false, ((mkRat (259867) 500000))⟩,
    ⟨135, false, ((mkRat (67863) 200000))⟩,
    ⟨345, false, ((mkRat (412767) 1000000))⟩,
    ⟨567, false, ((mkRat (23659) 100000))⟩,
    ⟨167, true, ((mkRat (410319) 1000000))⟩,
    ⟨467, true, ((mkRat (419157) 1000000))⟩,
    ⟨157, false, ((mkRat (50683) 125000))⟩,
    ⟨46, false, ((mkRat (8747) 20000))⟩,
    ⟨13, true, ((mkRat (879963) 1000000))⟩,
    ⟨17, true, ((mkRat (35751) 40000))⟩,
    ⟨16, false, ((mkRat (489131) 1000000))⟩,
    ⟨34, true, ((mkRat (13961) 15625))⟩,
    ⟨135, true, ((mkRat (3778) 15625))⟩,
    ⟨15, true, ((mkRat (163513) 1000000))⟩,
    ⟨56, true, ((mkRat (88727) 500000))⟩,
    ⟨136, true, ((mkRat (270961) 1000000))⟩,
    ⟨135, true, ((mkRat (4178) 15625))⟩,
    ⟨136, true, ((mkRat (69483) 250000))⟩,
    ⟨36, true, ((mkRat (263771) 1000000))⟩,
    ⟨16, false, ((mkRat (450747) 1000000))⟩,
    ⟨35, true, ((mkRat (21369) 40000))⟩,
    ⟨156, false, ((mkRat (4403) 50000))⟩]
theorem bittt_node_rmpppmmmmmpmmEndRecords_eq : bittt_node_rmpppmmmmmpmmEndRecords = bittt_node_rmpppmmmmmpmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmmpmmEndArea0_checked :
    bittt_node_rmpppmmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 bittt_node_rmpppmmmmmpmmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndArea1_checked :
    bittt_node_rmpppmmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 bittt_node_rmpppmmmmmpmmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndArea2_checked :
    bittt_node_rmpppmmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 bittt_node_rmpppmmmmmpmmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndArea3_checked :
    bittt_node_rmpppmmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 bittt_node_rmpppmmmmmpmmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndArea4_checked :
    bittt_node_rmpppmmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 bittt_node_rmpppmmmmmpmmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndArea5_checked :
    bittt_node_rmpppmmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 bittt_node_rmpppmmmmmpmmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndArea6_checked :
    bittt_node_rmpppmmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 bittt_node_rmpppmmmmmpmmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndArea7_checked :
    bittt_node_rmpppmmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 bittt_node_rmpppmmmmmpmmEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndArea8_checked :
    bittt_node_rmpppmmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 bittt_node_rmpppmmmmmpmmEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndArea9_checked :
    bittt_node_rmpppmmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 bittt_node_rmpppmmmmmpmmEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndArea10_checked :
    bittt_node_rmpppmmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 bittt_node_rmpppmmmmmpmmEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndArea11_checked :
    bittt_node_rmpppmmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 bittt_node_rmpppmmmmmpmmEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndArea12_checked :
    bittt_node_rmpppmmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 bittt_node_rmpppmmmmmpmmEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndArea13_checked :
    bittt_node_rmpppmmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 bittt_node_rmpppmmmmmpmmEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndArea14_checked :
    bittt_node_rmpppmmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 bittt_node_rmpppmmmmmpmmEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndArea15_checked :
    bittt_node_rmpppmmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 bittt_node_rmpppmmmmmpmmEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndArea16_checked :
    bittt_node_rmpppmmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 bittt_node_rmpppmmmmmpmmEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndArea17_checked :
    bittt_node_rmpppmmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 bittt_node_rmpppmmmmmpmmEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndArea18_checked :
    bittt_node_rmpppmmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 bittt_node_rmpppmmmmmpmmEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndArea19_checked :
    bittt_node_rmpppmmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 bittt_node_rmpppmmmmmpmmEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndArea20_checked :
    bittt_node_rmpppmmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 bittt_node_rmpppmmmmmpmmEndRecords (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndArea21_checked :
    bittt_node_rmpppmmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 bittt_node_rmpppmmmmmpmmEndRecords (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndArea22_checked :
    bittt_node_rmpppmmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 bittt_node_rmpppmmmmmpmmEndRecords (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndArea23_checked :
    bittt_node_rmpppmmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 bittt_node_rmpppmmmmmpmmEndRecords (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndArea24_checked :
    bittt_node_rmpppmmmmmpmmEnd.area.checkSlice .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 bittt_node_rmpppmmmmmpmmEndRecords (288,2) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmmpmmEndArea_checked :
    bittt_node_rmpppmmmmmpmmEnd.area.check .bittt bittt_node_rmpppmmmmmpmmEndInput bittt_node_rmpppmmmmmpmmEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmmpmmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 2)] bittt_node_rmpppmmmmmpmmEndRecords_eq (by decide +kernel) bittt_node_rmpppmmmmmpmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmmpmmEndArea0_checked, bittt_node_rmpppmmmmmpmmEndArea1_checked, bittt_node_rmpppmmmmmpmmEndArea2_checked, bittt_node_rmpppmmmmmpmmEndArea3_checked, bittt_node_rmpppmmmmmpmmEndArea4_checked, bittt_node_rmpppmmmmmpmmEndArea5_checked, bittt_node_rmpppmmmmmpmmEndArea6_checked, bittt_node_rmpppmmmmmpmmEndArea7_checked, bittt_node_rmpppmmmmmpmmEndArea8_checked, bittt_node_rmpppmmmmmpmmEndArea9_checked, bittt_node_rmpppmmmmmpmmEndArea10_checked, bittt_node_rmpppmmmmmpmmEndArea11_checked, bittt_node_rmpppmmmmmpmmEndArea12_checked, bittt_node_rmpppmmmmmpmmEndArea13_checked, bittt_node_rmpppmmmmmpmmEndArea14_checked, bittt_node_rmpppmmmmmpmmEndArea15_checked, bittt_node_rmpppmmmmmpmmEndArea16_checked, bittt_node_rmpppmmmmmpmmEndArea17_checked, bittt_node_rmpppmmmmmpmmEndArea18_checked, bittt_node_rmpppmmmmmpmmEndArea19_checked, bittt_node_rmpppmmmmmpmmEndArea20_checked, bittt_node_rmpppmmmmmpmmEndArea21_checked, bittt_node_rmpppmmmmmpmmEndArea22_checked, bittt_node_rmpppmmmmmpmmEndArea23_checked, bittt_node_rmpppmmmmmpmmEndArea24_checked]

theorem bittt_node_rmpppmmmmmpmmEnd_checked : bittt_node_rmpppmmmmmpmmEnd.check .bittt bittt_node_rmpppmmmmmpmmEndInput (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmpppmmmmmpmmEndSigns_checked bittt_node_rmpppmmmmmpmmEndArea_checked
  rw [← bittt_node_rmpppmmmmmpmmEndRecords_eq]
  decide +kernel

def bittt_node_rmpppmmmmmpmm : Branch :=
  .refine bittt_node_rmpppmmmmmpmmStage0 (.area bittt_node_rmpppmmmmmpmmEnd)

theorem bittt_node_rmpppmmmmmpmm_checked : bittt_node_rmpppmmmmmpmm.check .bittt [((mkRat (393601) 500000), 1), ((mkRat (46171) 125000), (mkRat (481463) 500000)), ((mkRat (4829) 50000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (200027) 500000)), ((mkRat (25739) 200000), (mkRat (474353) 1000000)), ((mkRat (95957) 250000), (mkRat (29) 40)), ((mkRat (12783) 40000), (mkRat (322491) 500000)), ((mkRat (115671) 500000), (mkRat (611523) 1000000)), ((mkRat (148281) 200000), 1), ((mkRat (108227) 250000), (mkRat (882071) 1000000)), ((mkRat (61097) 125000), (mkRat (176321) 200000)), ((mkRat (148241) 200000), 1), ((mkRat (144697) 200000), (mkRat (881603) 1000000)), ((mkRat (63409) 200000), (mkRat (391231) 500000))] (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  change bittt_node_rmpppmmmmmpmmStage0.check .bittt bittt_node_rmpppmmmmmpmmStage0Input (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) && (bittt_node_rmpppmmmmmpmmEnd.check .bittt bittt_node_rmpppmmmmmpmmEndInput (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true
  rw [bittt_node_rmpppmmmmmpmmStage0_checked, bittt_node_rmpppmmmmmpmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
