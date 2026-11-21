module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppppppmmmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppppppmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-113104865893) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-7320000689) 31250000000)),
    .box (0, 4, 9) false ((mkRat (-3868953613) 15625000000)),
    .box (0, 5, 7) false ((mkRat (-115513899453) 500000000000)),
    .box (0, 5, 8) false ((mkRat (-22048088931) 200000000000)),
    .box (0, 5, 9) false ((mkRat (-113355578577) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-57634103381) 500000000000)),
    .box (1, 5, 7) true ((mkRat (8496576101) 125000000000)),
    .box (1, 5, 8) true ((mkRat (8834790933) 500000000000)),
    .box (1, 5, 9) true ((mkRat (39225186093) 500000000000)),
    .box (1, 6, 7) true ((mkRat (16968933) 1600000000)),
    .box (1, 6, 8) true ((mkRat (-125882693161) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (31055377629) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-21998355213) 200000000000)),
    .box (2, 4, 9) false ((mkRat (6785572713) 125000000000)),
    .box (2, 5, 7) false ((mkRat (-152346143169) 500000000000)),
    .box (2, 5, 8) false ((mkRat (-52624263999) 200000000000)),
    .box (2, 5, 9) false ((mkRat (-16821812639) 200000000000)),
    .box (3, 4, 5) true ((mkRat (-60996064787) 250000000000)),
    .box (3, 5, 8) false ((mkRat (-59187475157) 250000000000)),
    .box (3, 5, 9) false ((mkRat (18354835689) 250000000000)),
    .box (3, 6, 8) false ((mkRat (48169119531) 1000000000000)),
    .box (4, 5, 6) true ((mkRat (-39505104329) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-68501701587) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-80725024063) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (16922419443) 1000000000000)),
    .box (5, 6, 7) true ((mkRat (1108317127) 500000000000)),
    .box (5, 6, 8) true ((mkRat (-6091642001) 100000000000)),
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(4, 5, 6), [], 2, ((2, 5, 6), false)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨5, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true)],
   ⟨[(.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 9) false, ((mkRat (200774251111) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (94569) 250000))),
    (.floor (0, 2, 5) true, ((mkRat (9194092749) 50000000000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (28299611937) 31250000000))),
    (.floor (0, 3, 5) true, ((mkRat (54756057333) 125000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (28271004567) 100000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [6, 9], ((mkRat (347) 500))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (60996064787) 250000000000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (38558238873) 50000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (494571) 500000))),
    (.cap (0, 1, 4) false .box, ((mkRat (5944248849) 15625000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (494571) 500000))),
    (.cap (0, 2, 4) true .box, ((mkRat (77963) 100000))),
    (.cap (0, 3, 5) true .box, ((mkRat (7393566449) 10000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (857014511689) 1000000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (32690180553) 50000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (233399082609) 250000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (90381) 125000))),
    (.cap (2, 3, 4) true .box, ((mkRat (129088152071) 200000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (134106267767) 250000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (140620620869) 200000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (589737) 1000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (103881582813) 200000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [17, 6, 1], ⟨areaIndex (0, 1, 2), true, ((mkRat (369881) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [42, 35, 15], ⟨areaIndex (0, 4, 9), false, ((mkRat (134203) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [23, 18, 25, 16, 48], ⟨areaIndex (1, 2, 6), true, ((mkRat (12919) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [26, 11, 30, 9, 41], ⟨areaIndex (3, 4, 6), true, ((mkRat (72299) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [29, 12, 33, 9, 50], ⟨areaIndex (0, 3, 9), true, ((mkRat (143203) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [28, 0, 20, 9, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (247873) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [24, 20, 34, 16, 49], ⟨areaIndex (1, 4, 7), true, ((mkRat (19253) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 2, 4⟩), [24, 2, 57, 8, 44], ⟨areaIndex (0, 4, 7), true, ((mkRat (280961) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [16, 10, 19, 4, 17, 9, 37], ⟨areaIndex (2, 4, 5), true, ((mkRat (13693) 62500))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [10, 23, 30, 5, 11, 59, 46], ⟨areaIndex (0, 5, 6), true, ((mkRat (14919) 100000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [0, 32, 57, 55, 2, 29, 42], ⟨areaIndex (1, 3, 9), true, ((mkRat (157059) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [29, 9, 52], ⟨areaIndex (0, 3, 9), true, ((mkRat (81893) 250000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [22, 23, 54], ⟨areaIndex (2, 3, 4), true, ((mkRat (165299) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 0, 3, true⟩, [36, 17, 6, 1, 37, 4], ⟨areaIndex (0, 3, 5), false, ((mkRat (92419) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [36, 17, 6, 1, 9, 56, 63], ⟨areaIndex (3, 4, 5), true, ((mkRat (337167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 7, true⟩, [36, 17, 6, 1, 58, 57, 24], ⟨areaIndex (4, 5, 7), true, ((mkRat (134167) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 2, 6, false⟩, [38, 19, 13, 1, 7, 53, 23], ⟨areaIndex (2, 5, 6), true, ((mkRat (50923) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [39, 21, 15, 3, 0, 42], ⟨areaIndex (0, 4, 9), false, ((mkRat (669629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [64, 30, 60, 11, 9, 65], ⟨areaIndex (3, 4, 6), true, ((mkRat (977) 6250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [45, 32, 21, 61, 20, 28, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (116923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 7, true⟩, [47, 30, 67, 22, 24, 27, 66], ⟨areaIndex (4, 6, 7), true, ((mkRat (86039) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [48, 71, 25, 23, 51, 0, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (47297) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [22, 23, 69], ⟨areaIndex (2, 3, 4), true, ((mkRat (4279) 12500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 33, 70], ⟨areaIndex (3, 4, 8), true, ((mkRat (302923) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [24, 0, 57, 5, 42], ⟨areaIndex (1, 2, 4), true, ((mkRat (58783) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [74, 0, 20, 9, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (129041) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [24, 20, 34, 75, 49], ⟨areaIndex (1, 4, 7), true, ((mkRat (155791) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 2, 4⟩), [24, 2, 77, 8, 44], ⟨areaIndex (0, 4, 7), true, ((mkRat (11249) 20000))⟩⟩,
    ⟨.relation (.six 0 6 1 2 4 7), [75, 14, 24, 72, 77, 7, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (326067) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 19, 73, 1, 9, 17, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (159953) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [0, 32, 77, 62, 2, 29, 42], ⟨areaIndex (1, 3, 9), true, ((mkRat (165133) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [80, 37, 1], ⟨areaIndex (0, 3, 5), false, ((mkRat (736189) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [29, 9, 68], ⟨areaIndex (0, 3, 9), true, ((mkRat (164479) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [36, 17, 6, 1, 9, 76, 73], ⟨areaIndex (3, 4, 5), true, ((mkRat (346327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 7, true⟩, [36, 17, 6, 1, 78, 77, 24], ⟨areaIndex (4, 5, 7), true, ((mkRat (269739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [38, 19, 13, 1, 72, 79], ⟨areaIndex (0, 5, 6), true, ((mkRat (172207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [82, 30, 86, 11, 9, 84], ⟨areaIndex (3, 4, 6), true, ((mkRat (158149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [45, 32, 21, 81, 20, 74, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (3) 25))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 7, true⟩, [47, 30, 67, 22, 24, 27, 85], ⟨areaIndex (4, 6, 7), true, ((mkRat (345051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [48, 89, 25, 23, 51, 0, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (94623) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 1, 2, false⟩, [48, 89, 25, 23, 75, 18], ⟨areaIndex (1, 2, 6), true, ((mkRat (8167) 62500))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [22, 23, 87], ⟨areaIndex (2, 3, 4), true, ((mkRat (344149) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 33, 88], ⟨areaIndex (3, 4, 8), true, ((mkRat (153) 500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [24, 0, 77, 5, 42], ⟨areaIndex (1, 2, 4), true, ((mkRat (58939) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [93, 0, 20, 9, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (51879) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [24, 20, 34, 94, 49], ⟨areaIndex (1, 4, 7), true, ((mkRat (77957) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 2, 4⟩), [24, 2, 96, 8, 44], ⟨areaIndex (0, 4, 7), true, ((mkRat (562487) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 2 4 7), [94, 14, 24, 90, 96, 7, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (326243) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 19, 92, 1, 9, 17, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (160171) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [0, 32, 96, 83, 2, 29, 42], ⟨areaIndex (1, 3, 9), true, ((mkRat (20679) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [99, 37, 1], ⟨areaIndex (0, 3, 5), false, ((mkRat (735971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [36, 17, 6, 1, 9, 95, 92], ⟨areaIndex (3, 4, 5), true, ((mkRat (43443) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 7, true⟩, [36, 17, 6, 1, 97, 96, 24], ⟨areaIndex (4, 5, 7), true, ((mkRat (67459) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [38, 19, 13, 1, 90, 98], ⟨areaIndex (0, 5, 6), true, ((mkRat (86139) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 2, 6, false⟩, [38, 19, 13, 1, 7, 91, 23], ⟨areaIndex (2, 5, 6), true, ((mkRat (102209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [101, 30, 104, 11, 9, 102], ⟨areaIndex (3, 4, 6), true, ((mkRat (3167) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [45, 32, 21, 100, 20, 93, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (30099) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 5), 6, 4, 7, true⟩, [47, 30, 105, 22, 24, 27, 103], ⟨areaIndex (4, 6, 7), true, ((mkRat (345119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 7, 4), 6, 0, 1, true⟩, [48, 108, 25, 23, 51, 0, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (378501) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [22, 23, 106], ⟨areaIndex (2, 3, 4), true, ((mkRat (6887) 20000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 33, 107], ⟨areaIndex (3, 4, 8), true, ((mkRat (76599) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [24, 0, 96, 5, 42], ⟨areaIndex (1, 2, 4), true, ((mkRat (294749) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [111, 0, 20, 9, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (64891) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [24, 20, 34, 112, 49], ⟨areaIndex (1, 4, 7), true, ((mkRat (155923) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 2 4 7), [112, 14, 24, 109, 114, 7, 44], ⟨areaIndex (0, 4, 6), true, ((mkRat (20391) 62500))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 19, 110, 1, 9, 17, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (32039) 200000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 7), [0, 32, 114, 83, 2, 29, 42], ⟨areaIndex (1, 3, 9), true, ((mkRat (41359) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [116, 37, 1], ⟨areaIndex (0, 3, 5), false, ((mkRat (735947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [36, 17, 6, 1, 9, 113, 110], ⟨areaIndex (3, 4, 5), true, ((mkRat (347697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [38, 19, 13, 1, 109, 115], ⟨areaIndex (0, 5, 6), true, ((mkRat (43071) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [118, 30, 120, 11, 9, 119], ⟨areaIndex (3, 4, 6), true, ((mkRat (79187) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [45, 32, 21, 117, 20, 111, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (120447) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [22, 23, 121], ⟨areaIndex (2, 3, 4), true, ((mkRat (172187) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 33, 122], ⟨areaIndex (3, 4, 8), true, ((mkRat (306447) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [24, 0, 114, 5, 42], ⟨areaIndex (1, 2, 4), true, ((mkRat (294753) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [124, 0, 20, 9, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (129793) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [4, 19, 123, 1, 9, 17, 40], ⟨areaIndex (1, 3, 5), true, ((mkRat (80099) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [127, 37, 1], ⟨areaIndex (0, 3, 5), false, ((mkRat (91993) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [36, 17, 6, 1, 9, 126, 123], ⟨areaIndex (3, 4, 5), true, ((mkRat (86929) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [128, 30, 120, 11, 9, 129], ⟨areaIndex (3, 4, 6), true, ((mkRat (158377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [45, 32, 21, 117, 20, 124, 34], ⟨areaIndex (4, 8, 9), true, ((mkRat (60227) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [22, 23, 130], ⟨areaIndex (2, 3, 4), true, ((mkRat (344377) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [29, 33, 131], ⟨areaIndex (3, 4, 8), true, ((mkRat (153227) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [133, 0, 20, 9, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (259589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [36, 17, 6, 1, 9, 134, 132], ⟨areaIndex (3, 4, 5), true, ((mkRat (347719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [128, 30, 120, 11, 9, 135], ⟨areaIndex (3, 4, 6), true, ((mkRat (79189) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [22, 23, 136], ⟨areaIndex (2, 3, 4), true, ((mkRat (172189) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 137 (2, 3, 4) true, [((mkRat (327811) 500000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 24 (2, 4, 7) false, [((mkRat (-347) 500), []), (-1, [1]), (1, [1, 9]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 125 (1, 2, 4) true, [((mkRat (-294753) 1000000), []), (-1, [0, 1]), (1, [0, 3]), (1, [1])]⟩,
    ⟨.endpoint 31 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 133 (3, 4, 8) false, [((mkRat (-653227) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 34 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 114 (1, 4, 7) false, [((mkRat (-155923) 1000000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 20 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 17 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩],
    [⟨0, 1, true, ((mkRat (189427) 500000))⟩,
    ⟨0, 2, true, ((mkRat (119287) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (725413) 1000000))⟩,
    ⟨1, 3, true, ((mkRat (141031) 500000))⟩,
    ⟨2, 1, false, ((mkRat (777157) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (21693) 50000))⟩,
    ⟨3, 3, false, ((mkRat (292361) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (39653) 40000))⟩,
    ⟨3, 9, true, ((mkRat (376343) 500000))⟩,
    ⟨4, 0, false, ((mkRat (122887) 125000))⟩,
    ⟨5, 10, false, ((mkRat (871373) 1000000))⟩,
    ⟨6, 10, true, ((mkRat (630023) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (842189) 1000000))⟩,
    ⟨7, 10, true, ((mkRat (329051) 500000))⟩,
    ⟨7, 11, true, ((mkRat (462817) 500000))⟩,
    ⟨8, 0, false, ((mkRat (220459) 250000))⟩,
    ⟨9, 0, false, ((mkRat (877783) 1000000))⟩,
    ⟨10, 4, true, ((mkRat (26487) 250000))⟩],
    [((mkRat (725413) 1000000), (mkRat (877783) 1000000)), ((mkRat (189427) 500000), (mkRat (21693) 50000)), ((mkRat (119287) 1000000), (mkRat (245477) 1000000)), ((mkRat (141031) 500000), (mkRat (292361) 1000000)), ((mkRat (26487) 250000), (mkRat (24471) 125000)), ((mkRat (97221) 200000), (mkRat (750569) 1000000)), ((mkRat (211843) 500000), (mkRat (862021) 1000000)), ((mkRat (71733) 500000), (mkRat (492569) 1000000)), ((mkRat (39653) 40000), 1), ((mkRat (376343) 500000), (mkRat (842189) 1000000)), ((mkRat (329051) 500000), (mkRat (871373) 1000000)), ((mkRat (462817) 500000), 1), ((mkRat (553721) 1000000), (mkRat (424191) 500000)), ((mkRat (108617) 250000), (mkRat (99487) 125000))]⟩⟩

def bittt_node_rmpppppppmmmmEnd : CoordinateLeaf := ⟨bittt_node_rmpppppppmmmmStage0, 11⟩

def bittt_node_rmpppppppmmmmStage0Input : Box := [((mkRat (362591) 500000), (mkRat (494571) 500000)), ((mkRat (94569) 250000), (mkRat (77963) 100000)), ((mkRat (23851) 200000), (mkRat (245477) 1000000)), ((mkRat (281661) 1000000), (mkRat (12019) 31250)), ((mkRat (4701) 50000), (mkRat (24471) 125000)), ((mkRat (97221) 200000), (mkRat (750569) 1000000)), ((mkRat (211843) 500000), (mkRat (862021) 1000000)), ((mkRat (71733) 500000), (mkRat (492569) 1000000)), ((mkRat (407241) 500000), 1), ((mkRat (507651) 1000000), (mkRat (842303) 1000000)), ((mkRat (629511) 1000000), (mkRat (435699) 500000)), ((mkRat (38627) 50000), 1), ((mkRat (553721) 1000000), (mkRat (424191) 500000)), ((mkRat (108617) 250000), (mkRat (99487) 125000))]

def bittt_node_rmpppppppmmmmStage0Facts0 : List SFact := (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmpppppppmmmmStage0SignData1 : List SignStep := (bittt_node_rmpppppppmmmmStage0.signs.drop 0).take 8
def bittt_node_rmpppppppmmmmStage0Facts1 : List SFact := bittt_node_rmpppppppmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmmmStage0Facts0
theorem bittt_node_rmpppppppmmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0Facts0 bittt_node_rmpppppppmmmmStage0SignData1 = some bittt_node_rmpppppppmmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppppppmmmmStage0SignData2 : List SignStep := (bittt_node_rmpppppppmmmmStage0.signs.drop 8).take 8
def bittt_node_rmpppppppmmmmStage0Facts2 : List SFact := bittt_node_rmpppppppmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmmmStage0Facts1
theorem bittt_node_rmpppppppmmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0Facts1 bittt_node_rmpppppppmmmmStage0SignData2 = some bittt_node_rmpppppppmmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppppppmmmmStage0SignData3 : List SignStep := (bittt_node_rmpppppppmmmmStage0.signs.drop 16).take 8
def bittt_node_rmpppppppmmmmStage0Facts3 : List SFact := bittt_node_rmpppppppmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmmmStage0Facts2
theorem bittt_node_rmpppppppmmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0Facts2 bittt_node_rmpppppppmmmmStage0SignData3 = some bittt_node_rmpppppppmmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppppppmmmmStage0SignData4 : List SignStep := (bittt_node_rmpppppppmmmmStage0.signs.drop 24).take 8
def bittt_node_rmpppppppmmmmStage0Facts4 : List SFact := bittt_node_rmpppppppmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmmmStage0Facts3
theorem bittt_node_rmpppppppmmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0Facts3 bittt_node_rmpppppppmmmmStage0SignData4 = some bittt_node_rmpppppppmmmmStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppppppmmmmStage0SignData5 : List SignStep := (bittt_node_rmpppppppmmmmStage0.signs.drop 32).take 8
def bittt_node_rmpppppppmmmmStage0Facts5 : List SFact := bittt_node_rmpppppppmmmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmmmStage0Facts4
theorem bittt_node_rmpppppppmmmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0Facts4 bittt_node_rmpppppppmmmmStage0SignData5 = some bittt_node_rmpppppppmmmmStage0Facts5 := by
  decide +kernel

def bittt_node_rmpppppppmmmmStage0SignData6 : List SignStep := (bittt_node_rmpppppppmmmmStage0.signs.drop 40).take 1
def bittt_node_rmpppppppmmmmStage0Facts6 : List SFact := bittt_node_rmpppppppmmmmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmmmStage0Facts5
theorem bittt_node_rmpppppppmmmmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0Facts5 bittt_node_rmpppppppmmmmStage0SignData6 = some bittt_node_rmpppppppmmmmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmpppppppmmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0Facts0 bittt_node_rmpppppppmmmmStage0.signs = some bittt_node_rmpppppppmmmmStage0Facts6 := by
  let chunks := bittt_node_rmpppppppmmmmStage0SignData1 ++ (bittt_node_rmpppppppmmmmStage0SignData2 ++ (bittt_node_rmpppppppmmmmStage0SignData3 ++ (bittt_node_rmpppppppmmmmStage0SignData4 ++ (bittt_node_rmpppppppmmmmStage0SignData5 ++ (bittt_node_rmpppppppmmmmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmpppppppmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0Facts0 steps = some bittt_node_rmpppppppmmmmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmpppppppmmmmStage0Signs1_checked (replaySigns_compose bittt_node_rmpppppppmmmmStage0Signs2_checked (replaySigns_compose bittt_node_rmpppppppmmmmStage0Signs3_checked (replaySigns_compose bittt_node_rmpppppppmmmmStage0Signs4_checked (replaySigns_compose bittt_node_rmpppppppmmmmStage0Signs5_checked (bittt_node_rmpppppppmmmmStage0Signs6_checked))))))

theorem bittt_node_rmpppppppmmmmStage0Seeds0_checked :
    (listSlice bittt_node_rmpppppppmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmmStage0Seeds1_checked :
    (listSlice bittt_node_rmpppppppmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmmStage0Seeds2_checked :
    (listSlice bittt_node_rmpppppppmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmmStage0Seeds3_checked :
    (listSlice bittt_node_rmpppppppmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmmStage0Seeds4_checked :
    (listSlice bittt_node_rmpppppppmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmmStage0Seeds5_checked :
    (listSlice bittt_node_rmpppppppmmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmmStage0Seeds6_checked :
    (listSlice bittt_node_rmpppppppmmmmStage0.area.seeds (48,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmmStage0Seeds_checked : bittt_node_rmpppppppmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmmmmStage0Seeds0_checked, bittt_node_rmpppppppmmmmStage0Seeds1_checked, bittt_node_rmpppppppmmmmStage0Seeds2_checked, bittt_node_rmpppppppmmmmStage0Seeds3_checked, bittt_node_rmpppppppmmmmStage0Seeds4_checked, bittt_node_rmpppppppmmmmStage0Seeds5_checked, bittt_node_rmpppppppmmmmStage0Seeds6_checked]

def bittt_node_rmpppppppmmmmStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (200774251111) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (94569) 250000))⟩,
    ⟨25, true, ((mkRat (9194092749) 50000000000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (279) 1000))⟩,
    ⟨34, true, ((mkRat (28299611937) 31250000000))⟩,
    ⟨35, true, ((mkRat (54756057333) 125000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (28271004567) 100000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (347) 500))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (60996064787) 250000000000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (38558238873) 50000000000))⟩,
    ⟨13, false, ((mkRat (494571) 500000))⟩,
    ⟨14, false, ((mkRat (5944248849) 15625000000))⟩,
    ⟨17, false, ((mkRat (494571) 500000))⟩,
    ⟨24, false, ((mkRat (77963) 100000))⟩,
    ⟨35, false, ((mkRat (7393566449) 10000000000))⟩,
    ⟨47, false, ((mkRat (857014511689) 1000000000000))⟩,
    ⟨48, false, ((mkRat (32690180553) 50000000000))⟩,
    ⟨127, false, ((mkRat (233399082609) 250000000000))⟩,
    ⟨137, false, ((mkRat (90381) 125000))⟩,
    ⟨234, false, ((mkRat (129088152071) 200000000000))⟩,
    ⟨235, false, ((mkRat (134106267767) 250000000000))⟩,
    ⟨247, false, ((mkRat (140620620869) 200000000000))⟩,
    ⟨248, false, ((mkRat (589737) 1000000))⟩,
    ⟨348, false, ((mkRat (103881582813) 200000000000))⟩,
    ⟨12, true, ((mkRat (369881) 1000000))⟩,
    ⟨49, false, ((mkRat (134203) 200000))⟩,
    ⟨126, true, ((mkRat (12919) 100000))⟩,
    ⟨346, true, ((mkRat (72299) 500000))⟩,
    ⟨39, true, ((mkRat (143203) 500000))⟩,
    ⟨134, true, ((mkRat (247873) 1000000))⟩,
    ⟨147, true, ((mkRat (19253) 125000))⟩,
    ⟨47, true, ((mkRat (280961) 500000))⟩,
    ⟨245, true, ((mkRat (13693) 62500))⟩,
    ⟨56, true, ((mkRat (14919) 100000))⟩,
    ⟨139, true, ((mkRat (157059) 1000000))⟩,
    ⟨39, true, ((mkRat (81893) 250000))⟩,
    ⟨234, true, ((mkRat (165299) 500000))⟩,
    ⟨35, false, ((mkRat (92419) 125000))⟩,
    ⟨345, true, ((mkRat (337167) 1000000))⟩,
    ⟨457, true, ((mkRat (134167) 500000))⟩,
    ⟨256, true, ((mkRat (50923) 500000))⟩,
    ⟨49, false, ((mkRat (669629) 1000000))⟩,
    ⟨346, true, ((mkRat (977) 6250))⟩,
    ⟨489, true, ((mkRat (116923) 1000000))⟩,
    ⟨467, true, ((mkRat (86039) 250000))⟩,
    ⟨16, true, ((mkRat (47297) 125000))⟩,
    ⟨234, true, ((mkRat (4279) 12500))⟩,
    ⟨348, true, ((mkRat (302923) 1000000))⟩,
    ⟨124, true, ((mkRat (58783) 200000))⟩,
    ⟨134, true, ((mkRat (129041) 500000))⟩,
    ⟨147, true, ((mkRat (155791) 1000000))⟩,
    ⟨47, true, ((mkRat (11249) 20000))⟩,
    ⟨46, true, ((mkRat (326067) 1000000))⟩,
    ⟨135, true, ((mkRat (159953) 1000000))⟩,
    ⟨139, true, ((mkRat (165133) 1000000))⟩,
    ⟨35, false, ((mkRat (736189) 1000000))⟩,
    ⟨39, true, ((mkRat (164479) 500000))⟩,
    ⟨345, true, ((mkRat (346327) 1000000))⟩,
    ⟨457, true, ((mkRat (269739) 1000000))⟩,
    ⟨56, true, ((mkRat (172207) 1000000))⟩,
    ⟨346, true, ((mkRat (158149) 1000000))⟩,
    ⟨489, true, ((mkRat (3) 25))⟩,
    ⟨467, true, ((mkRat (345051) 1000000))⟩,
    ⟨16, true, ((mkRat (94623) 250000))⟩,
    ⟨126, true, ((mkRat (8167) 62500))⟩,
    ⟨234, true, ((mkRat (344149) 1000000))⟩,
    ⟨348, true, ((mkRat (153) 500))⟩,
    ⟨124, true, ((mkRat (58939) 200000))⟩,
    ⟨134, true, ((mkRat (51879) 200000))⟩,
    ⟨147, true, ((mkRat (77957) 500000))⟩,
    ⟨47, true, ((mkRat (562487) 1000000))⟩,
    ⟨46, true, ((mkRat (326243) 1000000))⟩,
    ⟨135, true, ((mkRat (160171) 1000000))⟩,
    ⟨139, true, ((mkRat (20679) 125000))⟩,
    ⟨35, false, ((mkRat (735971) 1000000))⟩,
    ⟨345, true, ((mkRat (43443) 125000))⟩,
    ⟨457, true, ((mkRat (67459) 250000))⟩,
    ⟨56, true, ((mkRat (86139) 500000))⟩,
    ⟨256, true, ((mkRat (102209) 1000000))⟩,
    ⟨346, true, ((mkRat (3167) 20000))⟩,
    ⟨489, true, ((mkRat (30099) 250000))⟩,
    ⟨467, true, ((mkRat (345119) 1000000))⟩,
    ⟨16, true, ((mkRat (378501) 1000000))⟩,
    ⟨234, true, ((mkRat (6887) 20000))⟩,
    ⟨348, true, ((mkRat (76599) 250000))⟩,
    ⟨124, true, ((mkRat (294749) 1000000))⟩,
    ⟨134, true, ((mkRat (64891) 250000))⟩,
    ⟨147, true, ((mkRat (155923) 1000000))⟩,
    ⟨46, true, ((mkRat (20391) 62500))⟩,
    ⟨135, true, ((mkRat (32039) 200000))⟩,
    ⟨139, true, ((mkRat (41359) 250000))⟩,
    ⟨35, false, ((mkRat (735947) 1000000))⟩,
    ⟨345, true, ((mkRat (347697) 1000000))⟩,
    ⟨56, true, ((mkRat (43071) 250000))⟩,
    ⟨346, true, ((mkRat (79187) 500000))⟩,
    ⟨489, true, ((mkRat (120447) 1000000))⟩,
    ⟨234, true, ((mkRat (172187) 500000))⟩,
    ⟨348, true, ((mkRat (306447) 1000000))⟩,
    ⟨124, true, ((mkRat (294753) 1000000))⟩,
    ⟨134, true, ((mkRat (129793) 500000))⟩,
    ⟨135, true, ((mkRat (80099) 500000))⟩,
    ⟨35, false, ((mkRat (91993) 125000))⟩,
    ⟨345, true, ((mkRat (86929) 250000))⟩,
    ⟨346, true, ((mkRat (158377) 1000000))⟩,
    ⟨489, true, ((mkRat (60227) 500000))⟩,
    ⟨234, true, ((mkRat (344377) 1000000))⟩,
    ⟨348, true, ((mkRat (153227) 500000))⟩,
    ⟨134, true, ((mkRat (259589) 1000000))⟩,
    ⟨345, true, ((mkRat (347719) 1000000))⟩,
    ⟨346, true, ((mkRat (79189) 500000))⟩,
    ⟨234, true, ((mkRat (172189) 500000))⟩]
theorem bittt_node_rmpppppppmmmmStage0Records_eq : bittt_node_rmpppppppmmmmStage0Records = bittt_node_rmpppppppmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppppppmmmmStage0Area0_checked :
    bittt_node_rmpppppppmmmmStage0.area.checkSlice .bittt bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0Facts6 bittt_node_rmpppppppmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmmStage0Area1_checked :
    bittt_node_rmpppppppmmmmStage0.area.checkSlice .bittt bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0Facts6 bittt_node_rmpppppppmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmmStage0Area2_checked :
    bittt_node_rmpppppppmmmmStage0.area.checkSlice .bittt bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0Facts6 bittt_node_rmpppppppmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmmStage0Area3_checked :
    bittt_node_rmpppppppmmmmStage0.area.checkSlice .bittt bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0Facts6 bittt_node_rmpppppppmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmmStage0Area4_checked :
    bittt_node_rmpppppppmmmmStage0.area.checkSlice .bittt bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0Facts6 bittt_node_rmpppppppmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmmStage0Area5_checked :
    bittt_node_rmpppppppmmmmStage0.area.checkSlice .bittt bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0Facts6 bittt_node_rmpppppppmmmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmmStage0Area6_checked :
    bittt_node_rmpppppppmmmmStage0.area.checkSlice .bittt bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0Facts6 bittt_node_rmpppppppmmmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmmStage0Area7_checked :
    bittt_node_rmpppppppmmmmStage0.area.checkSlice .bittt bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0Facts6 bittt_node_rmpppppppmmmmStage0Records (84,3) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmmStage0Area_checked :
    bittt_node_rmpppppppmmmmStage0.area.check .bittt bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppppppmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 3)] bittt_node_rmpppppppmmmmStage0Records_eq (by decide +kernel) bittt_node_rmpppppppmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmmmmStage0Area0_checked, bittt_node_rmpppppppmmmmStage0Area1_checked, bittt_node_rmpppppppmmmmStage0Area2_checked, bittt_node_rmpppppppmmmmStage0Area3_checked, bittt_node_rmpppppppmmmmStage0Area4_checked, bittt_node_rmpppppppmmmmStage0Area5_checked, bittt_node_rmpppppppmmmmStage0Area6_checked, bittt_node_rmpppppppmmmmStage0Area7_checked]

theorem bittt_node_rmpppppppmmmmStage0Factors0_checked :
    (listSlice bittt_node_rmpppppppmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0Facts6 bittt_node_rmpppppppmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmmStage0Factors1_checked :
    (listSlice bittt_node_rmpppppppmmmmStage0.coordinate.factors (8,4)).all (CoordinateFactor.check .bittt bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0Facts6 bittt_node_rmpppppppmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmmStage0Factors_checked : bittt_node_rmpppppppmmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0Facts6 bittt_node_rmpppppppmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmmmmStage0Factors0_checked, bittt_node_rmpppppppmmmmStage0Factors1_checked]

def bittt_node_rmpppppppmmmmStage0CutData1 : List Cut := (bittt_node_rmpppppppmmmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppppppmmmmStage0CutBox1 : Box := [((mkRat (725413) 1000000), (mkRat (494571) 500000)), ((mkRat (189427) 500000), (mkRat (777157) 1000000)), ((mkRat (119287) 1000000), (mkRat (245477) 1000000)), ((mkRat (141031) 500000), (mkRat (12019) 31250)), ((mkRat (4701) 50000), (mkRat (24471) 125000)), ((mkRat (97221) 200000), (mkRat (750569) 1000000)), ((mkRat (211843) 500000), (mkRat (862021) 1000000)), ((mkRat (71733) 500000), (mkRat (492569) 1000000)), ((mkRat (407241) 500000), 1), ((mkRat (507651) 1000000), (mkRat (842303) 1000000)), ((mkRat (629511) 1000000), (mkRat (435699) 500000)), ((mkRat (38627) 50000), 1), ((mkRat (553721) 1000000), (mkRat (424191) 500000)), ((mkRat (108617) 250000), (mkRat (99487) 125000))]
theorem bittt_node_rmpppppppmmmmStage0Cut1_checked : fastRefineBox (bittt_node_rmpppppppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0CutData1 = some bittt_node_rmpppppppmmmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppppppmmmmStage0CutData2 : List Cut := (bittt_node_rmpppppppmmmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppppppmmmmStage0CutBox2 : Box := [((mkRat (725413) 1000000), (mkRat (122887) 125000)), ((mkRat (189427) 500000), (mkRat (21693) 50000)), ((mkRat (119287) 1000000), (mkRat (245477) 1000000)), ((mkRat (141031) 500000), (mkRat (292361) 1000000)), ((mkRat (4701) 50000), (mkRat (24471) 125000)), ((mkRat (97221) 200000), (mkRat (750569) 1000000)), ((mkRat (211843) 500000), (mkRat (862021) 1000000)), ((mkRat (71733) 500000), (mkRat (492569) 1000000)), ((mkRat (39653) 40000), 1), ((mkRat (376343) 500000), (mkRat (842303) 1000000)), ((mkRat (629511) 1000000), (mkRat (435699) 500000)), ((mkRat (38627) 50000), 1), ((mkRat (553721) 1000000), (mkRat (424191) 500000)), ((mkRat (108617) 250000), (mkRat (99487) 125000))]
theorem bittt_node_rmpppppppmmmmStage0Cut2_checked : fastRefineBox (bittt_node_rmpppppppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmmStage0CutBox1 bittt_node_rmpppppppmmmmStage0CutData2 = some bittt_node_rmpppppppmmmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppppppmmmmStage0CutData3 : List Cut := (bittt_node_rmpppppppmmmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppppppmmmmStage0CutBox3 : Box := [((mkRat (725413) 1000000), (mkRat (122887) 125000)), ((mkRat (189427) 500000), (mkRat (21693) 50000)), ((mkRat (119287) 1000000), (mkRat (245477) 1000000)), ((mkRat (141031) 500000), (mkRat (292361) 1000000)), ((mkRat (4701) 50000), (mkRat (24471) 125000)), ((mkRat (97221) 200000), (mkRat (750569) 1000000)), ((mkRat (211843) 500000), (mkRat (862021) 1000000)), ((mkRat (71733) 500000), (mkRat (492569) 1000000)), ((mkRat (39653) 40000), 1), ((mkRat (376343) 500000), (mkRat (842189) 1000000)), ((mkRat (329051) 500000), (mkRat (871373) 1000000)), ((mkRat (462817) 500000), 1), ((mkRat (553721) 1000000), (mkRat (424191) 500000)), ((mkRat (108617) 250000), (mkRat (99487) 125000))]
theorem bittt_node_rmpppppppmmmmStage0Cut3_checked : fastRefineBox (bittt_node_rmpppppppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmmStage0CutBox2 bittt_node_rmpppppppmmmmStage0CutData3 = some bittt_node_rmpppppppmmmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppppppmmmmStage0CutData4 : List Cut := (bittt_node_rmpppppppmmmmStage0.coordinate.updates.drop 15).take 3
def bittt_node_rmpppppppmmmmStage0CutBox4 : Box := [((mkRat (725413) 1000000), (mkRat (877783) 1000000)), ((mkRat (189427) 500000), (mkRat (21693) 50000)), ((mkRat (119287) 1000000), (mkRat (245477) 1000000)), ((mkRat (141031) 500000), (mkRat (292361) 1000000)), ((mkRat (26487) 250000), (mkRat (24471) 125000)), ((mkRat (97221) 200000), (mkRat (750569) 1000000)), ((mkRat (211843) 500000), (mkRat (862021) 1000000)), ((mkRat (71733) 500000), (mkRat (492569) 1000000)), ((mkRat (39653) 40000), 1), ((mkRat (376343) 500000), (mkRat (842189) 1000000)), ((mkRat (329051) 500000), (mkRat (871373) 1000000)), ((mkRat (462817) 500000), 1), ((mkRat (553721) 1000000), (mkRat (424191) 500000)), ((mkRat (108617) 250000), (mkRat (99487) 125000))]
theorem bittt_node_rmpppppppmmmmStage0Cut4_checked : fastRefineBox (bittt_node_rmpppppppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmmStage0CutBox3 bittt_node_rmpppppppmmmmStage0CutData4 = some bittt_node_rmpppppppmmmmStage0CutBox4 := by
  decide +kernel

theorem bittt_node_rmpppppppmmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppppppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0.coordinate.updates = some bittt_node_rmpppppppmmmmStage0.coordinate.final := by
  let chunks := bittt_node_rmpppppppmmmmStage0CutData1 ++ (bittt_node_rmpppppppmmmmStage0CutData2 ++ (bittt_node_rmpppppppmmmmStage0CutData3 ++ (bittt_node_rmpppppppmmmmStage0CutData4)))
  have hUpdates : chunks = bittt_node_rmpppppppmmmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppppppmmmmStage0CutBox4 = bittt_node_rmpppppppmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppppppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmmStage0Input updates = some bittt_node_rmpppppppmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppppppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppppppmmmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppppppmmmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppppppmmmmStage0Cut3_checked (bittt_node_rmpppppppmmmmStage0Cut4_checked)))))

theorem bittt_node_rmpppppppmmmmStage0Coordinate_checked :
    bittt_node_rmpppppppmmmmStage0.coordinate.check .bittt bittt_node_rmpppppppmmmmStage0Input bittt_node_rmpppppppmmmmStage0Facts6 bittt_node_rmpppppppmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppppppmmmmStage0Factors_checked bittt_node_rmpppppppmmmmStage0Cuts_checked

theorem bittt_node_rmpppppppmmmmStage0_checked : bittt_node_rmpppppppmmmmStage0.check .bittt bittt_node_rmpppppppmmmmStage0Input (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppppppmmmmStage0Signs_checked bittt_node_rmpppppppmmmmStage0Area_checked (bittt_node_rmpppppppmmmmStage0Records_eq ▸ bittt_node_rmpppppppmmmmStage0Coordinate_checked)

theorem bittt_node_rmpppppppmmmmEnd_checked : bittt_node_rmpppppppmmmmEnd.check .bittt [((mkRat (362591) 500000), (mkRat (494571) 500000)), ((mkRat (94569) 250000), (mkRat (77963) 100000)), ((mkRat (23851) 200000), (mkRat (245477) 1000000)), ((mkRat (281661) 1000000), (mkRat (12019) 31250)), ((mkRat (4701) 50000), (mkRat (24471) 125000)), ((mkRat (97221) 200000), (mkRat (750569) 1000000)), ((mkRat (211843) 500000), (mkRat (862021) 1000000)), ((mkRat (71733) 500000), (mkRat (492569) 1000000)), ((mkRat (407241) 500000), 1), ((mkRat (507651) 1000000), (mkRat (842303) 1000000)), ((mkRat (629511) 1000000), (mkRat (435699) 500000)), ((mkRat (38627) 50000), 1), ((mkRat (553721) 1000000), (mkRat (424191) 500000)), ((mkRat (108617) 250000), (mkRat (99487) 125000))] (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  apply CoordinateLeaf.check_of_parts bittt_node_rmpppppppmmmmStage0_checked
  decide +kernel

def bittt_node_rmpppppppmmmm : Branch :=
  .coordinateEnd bittt_node_rmpppppppmmmmEnd

theorem bittt_node_rmpppppppmmmm_checked : bittt_node_rmpppppppmmmm.check .bittt [((mkRat (362591) 500000), (mkRat (494571) 500000)), ((mkRat (94569) 250000), (mkRat (77963) 100000)), ((mkRat (23851) 200000), (mkRat (245477) 1000000)), ((mkRat (281661) 1000000), (mkRat (12019) 31250)), ((mkRat (4701) 50000), (mkRat (24471) 125000)), ((mkRat (97221) 200000), (mkRat (750569) 1000000)), ((mkRat (211843) 500000), (mkRat (862021) 1000000)), ((mkRat (71733) 500000), (mkRat (492569) 1000000)), ((mkRat (407241) 500000), 1), ((mkRat (507651) 1000000), (mkRat (842303) 1000000)), ((mkRat (629511) 1000000), (mkRat (435699) 500000)), ((mkRat (38627) 50000), 1), ((mkRat (553721) 1000000), (mkRat (424191) 500000)), ((mkRat (108617) 250000), (mkRat (99487) 125000))] (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  change bittt_node_rmpppppppmmmmEnd.check .bittt [((mkRat (362591) 500000), (mkRat (494571) 500000)), ((mkRat (94569) 250000), (mkRat (77963) 100000)), ((mkRat (23851) 200000), (mkRat (245477) 1000000)), ((mkRat (281661) 1000000), (mkRat (12019) 31250)), ((mkRat (4701) 50000), (mkRat (24471) 125000)), ((mkRat (97221) 200000), (mkRat (750569) 1000000)), ((mkRat (211843) 500000), (mkRat (862021) 1000000)), ((mkRat (71733) 500000), (mkRat (492569) 1000000)), ((mkRat (407241) 500000), 1), ((mkRat (507651) 1000000), (mkRat (842303) 1000000)), ((mkRat (629511) 1000000), (mkRat (435699) 500000)), ((mkRat (38627) 50000), 1), ((mkRat (553721) 1000000), (mkRat (424191) 500000)), ((mkRat (108617) 250000), (mkRat (99487) 125000))] (Bracket.fact (2, 6, 7) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true
  rw [bittt_node_rmpppppppmmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
