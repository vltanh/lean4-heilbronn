module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmpppmmmmm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpppmmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-91728070093) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-12984523797) 100000000000)),
    .box (0, 4, 5) false ((mkRat (-920270883) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-85694036339) 500000000000)),
    .box (1, 2, 9) true ((mkRat (2957299209) 50000000000)),
    .box (1, 5, 7) true ((mkRat (899126291) 12500000000)),
    .box (1, 5, 8) true ((mkRat (527059559) 20000000000)),
    .box (1, 8, 9) false ((mkRat (45996450811) 500000000000)),
    .box (2, 6, 7) false ((mkRat (40661672157) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-7375358029) 250000000000)),
    .box (3, 6, 8) false ((mkRat (2888395701) 31250000000)),
    .box (4, 5, 7) true ((mkRat (-9093144843) 125000000000)),
    .box (4, 6, 7) true ((mkRat (4870893291) 100000000000)),
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 4, ((0, 4, 6), false)⟩ 8 4 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(3, 6, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (85813466851) 125000000000)),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 7, 8, 9⟩ ((6, 8, 9), false)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (18789811837) 200000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
    (.floor (0, 2, 8) true, ((mkRat (73925883889) 200000000000))),
    (.floor (0, 3, 4) true, ((mkRat (896263545979) 1000000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (362551194549) 1000000000000))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (82695631257) 500000000000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (8108822401) 10000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (90049) 100000))),
    (.cap (0, 1, 8) false .box, ((mkRat (7927283617) 10000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (23612378633) 100000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247336511119) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (20173939531) 25000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (47404222127) 50000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (394386320339) 500000000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (7973914993) 12500000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (174908011943) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (348448681619) 500000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (43556253349) 62500000000)))], #[⟨.relation (.fan (0, 1, 3) 5), [53, 26, 8], ⟨areaIndex (0, 1, 5), false, ((mkRat (52849) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [33, 2, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (279949) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [57, 43, 20], ⟨areaIndex (0, 3, 9), false, ((mkRat (310479) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [8, 65, 0, 17, 66], ⟨areaIndex (0, 1, 5), true, ((mkRat (72933) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 17, 8, 15, 66], ⟨areaIndex (0, 4, 5), true, ((mkRat (176017) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [10, 17, 8, 20, 66], ⟨areaIndex (0, 5, 7), true, ((mkRat (117867) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [11, 17, 8, 21, 66], ⟨areaIndex (0, 5, 8), true, ((mkRat (117867) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [25, 8, 26, 7, 53], ⟨areaIndex (3, 4, 5), true, ((mkRat (294771) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [25, 9, 27, 7, 53], ⟨areaIndex (3, 4, 6), true, ((mkRat (71903) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [38, 0, 25, 11, 56], ⟨areaIndex (1, 3, 8), true, ((mkRat (19483) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [39, 0, 25, 12, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (55939) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [38, 10, 42, 7, 58], ⟨areaIndex (3, 4, 7), true, ((mkRat (58429) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [42, 12, 44, 10, 58], ⟨areaIndex (3, 7, 9), true, ((mkRat (23861) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [72, 68, 45, 7, 61], ⟨areaIndex (0, 4, 6), true, ((mkRat (155317) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 9⟩), [26, 17, 32, 8, 64], ⟨areaIndex (3, 5, 9), true, ((mkRat (6137) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [42, 13, 48, 10, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (28199) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [22, 18, 27, 6, 24, 11, 54], ⟨areaIndex (2, 3, 6), true, ((mkRat (19689) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [71, 18, 45, 11, 72, 70, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (138069) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 8), [45, 73, 49, 25, 46, 27, 60], ⟨areaIndex (4, 6, 8), true, ((mkRat (110233) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 5), [7, 31, 68, 27, 8, 28, 61], ⟨areaIndex (0, 1, 6), true, ((mkRat (154897) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [75, 83, 13, 27, 10, 28, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (145057) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [38, 83, 14, 27, 11, 28, 56], ⟨areaIndex (1, 6, 8), true, ((mkRat (27029) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [79, 39, 51, 7, 20, 38, 62], ⟨areaIndex (0, 8, 9), true, ((mkRat (43913) 250000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [76, 14, 20, 38, 12, 48, 57], ⟨areaIndex (4, 8, 9), true, ((mkRat (97307) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 45, 25, 16, 1, 81, 56], ⟨areaIndex (1, 5, 6), true, ((mkRat (46881) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 7 8), [10, 49, 42, 16, 79, 81, 58], ⟨areaIndex (5, 6, 7), true, ((mkRat (97731) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 51, 38, 20, 14, 76, 58], ⟨areaIndex (4, 7, 9), true, ((mkRat (143371) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [85, 83, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (191521) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [33, 83, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (340897) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [75, 7, 57], ⟨areaIndex (0, 4, 7), true, ((mkRat (7629) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [39, 7, 66], ⟨areaIndex (0, 4, 9), true, ((mkRat (73661) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [81, 8, 16], ⟨areaIndex (0, 3, 6), true, ((mkRat (324069) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [78, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (8881) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [76, 57, 20], ⟨areaIndex (0, 3, 9), false, ((mkRat (309257) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [82, 77, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (7171) 20000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [80, 24, 27], ⟨areaIndex (1, 2, 3), true, ((mkRat (42939) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [81, 27, 88], ⟨areaIndex (1, 3, 5), true, ((mkRat (324831) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 7)), [88, 84, 89], ⟨areaIndex (1, 5, 7), true, ((mkRat (6731) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [72, 81, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (2999) 8000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 76, 90], ⟨areaIndex (3, 4, 7), true, ((mkRat (66363) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [39, 44, 87], ⟨areaIndex (3, 4, 8), true, ((mkRat (283307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 0, 4, false⟩, [53, 100, 8, 67, 1, 56], ⟨areaIndex (0, 4, 5), false, ((mkRat (520681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 7, 8, false⟩, [53, 100, 8, 67, 79, 34, 42], ⟨areaIndex (5, 7, 8), true, ((mkRat (110313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 0, 2, true⟩, [53, 27, 95, 83, 52, 55], ⟨areaIndex (0, 2, 6), false, ((mkRat (628271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [53, 27, 95, 83, 7, 25], ⟨areaIndex (3, 4, 6), true, ((mkRat (38021) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [53, 27, 95, 83, 93, 29, 103], ⟨areaIndex (4, 6, 7), true, ((mkRat (163869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [53, 27, 95, 83, 98, 30, 104], ⟨areaIndex (4, 6, 8), true, ((mkRat (3829) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 7, false⟩, [54, 85, 18, 83, 69, 101, 106], ⟨areaIndex (5, 6, 7), true, ((mkRat (69071) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [107, 37, 16, 4, 96, 36, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (121301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [56, 102, 68, 8, 10, 103], ⟨areaIndex (3, 5, 7), true, ((mkRat (58831) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [56, 108, 77, 95, 79, 42, 48], ⟨areaIndex (6, 7, 8), true, ((mkRat (100377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [57, 113, 69, 8, 58, 42], ⟨areaIndex (3, 5, 8), false, ((mkRat (344811) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [57, 76, 20, 96, 91, 73, 34], ⟨areaIndex (1, 8, 9), true, ((mkRat (152513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [57, 76, 20, 96, 98, 104, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (7317) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [57, 76, 20, 96, 18, 40, 114], ⟨areaIndex (6, 8, 9), true, ((mkRat (58517) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [58, 44, 86, 96, 1, 25, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (106411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [58, 44, 86, 96, 10, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (95953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [97, 112, 17, 8, 0, 92], ⟨areaIndex (0, 1, 5), true, ((mkRat (155607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [97, 112, 17, 8, 7, 94], ⟨areaIndex (0, 4, 5), true, ((mkRat (190141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 3, false⟩, [97, 112, 17, 8, 53, 74], ⟨areaIndex (1, 3, 5), false, ((mkRat (76609) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [97, 112, 17, 8, 56, 39], ⟨areaIndex (3, 4, 5), false, ((mkRat (338923) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [59, 110, 18, 77, 17, 47, 50], ⟨areaIndex (5, 6, 9), true, ((mkRat (11493) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [123, 81, 88, 27, 119, 39, 47], ⟨areaIndex (4, 6, 9), true, ((mkRat (24849) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [124, 45, 81, 108, 0, 1, 121], ⟨areaIndex (0, 1, 6), true, ((mkRat (189503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [124, 45, 81, 108, 7, 122], ⟨areaIndex (0, 4, 6), true, ((mkRat (165627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [124, 45, 81, 108, 63, 115], ⟨areaIndex (3, 6, 8), false, ((mkRat (599653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [62, 90, 120, 39, 27, 28, 84], ⟨areaIndex (1, 6, 9), true, ((mkRat (49973) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [115, 50, 44, 112, 95, 16, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (124161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [129, 118, 44, 41, 25, 28, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (13391) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [53, 27, 127], ⟨areaIndex (0, 3, 6), false, ((mkRat (617987) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [130, 127, 131], ⟨areaIndex (0, 1, 9), true, ((mkRat (41361) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [57, 120, 20], ⟨areaIndex (0, 3, 9), false, ((mkRat (123601) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [112, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (307301) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [110, 128, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (411787) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [126, 128, 131], ⟨areaIndex (0, 4, 9), true, ((mkRat (414033) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [108, 81, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (383153) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [39, 120, 90], ⟨areaIndex (3, 4, 7), true, ((mkRat (83081) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 44, 117], ⟨areaIndex (3, 4, 8), true, ((mkRat (16617) 50000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [44, 41, 118], ⟨areaIndex (3, 6, 8), true, ((mkRat (151517) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [45, 109, 111], ⟨areaIndex (4, 5, 7), true, ((mkRat (395011) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [45, 126, 125], ⟨areaIndex (4, 5, 9), true, ((mkRat (13287) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 17, 8, 138, 135], ⟨areaIndex (0, 4, 5), true, ((mkRat (98589) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [7, 79, 10, 137, 58], ⟨areaIndex (0, 4, 7), true, ((mkRat (434717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [10, 17, 8, 20, 135], ⟨areaIndex (0, 5, 7), true, ((mkRat (118431) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [11, 17, 8, 86, 135], ⟨areaIndex (0, 5, 8), true, ((mkRat (32717) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [10, 18, 95, 79, 58], ⟨areaIndex (0, 6, 7), true, ((mkRat (11627) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [39, 0, 25, 136, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (116609) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [42, 136, 44, 10, 58], ⟨areaIndex (3, 7, 9), true, ((mkRat (4911) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [108, 145, 45, 7, 124], ⟨areaIndex (0, 4, 6), true, ((mkRat (83603) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 9⟩), [139, 17, 144, 8, 105], ⟨areaIndex (3, 5, 9), true, ((mkRat (63883) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [42, 146, 48, 10, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (241) 1600))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [99, 18, 27, 6, 24, 11, 54], ⟨areaIndex (2, 3, 6), true, ((mkRat (4127) 25000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [139, 18, 45, 11, 108, 148, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (76117) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [140, 127, 146, 27, 10, 28, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (33951) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [141, 127, 137, 27, 11, 28, 56], ⟨areaIndex (1, 6, 8), true, ((mkRat (167603) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [142, 4, 18, 35, 11, 37, 133], ⟨areaIndex (2, 5, 8), true, ((mkRat (164037) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [154, 39, 51, 7, 20, 141, 62], ⟨areaIndex (0, 8, 9), true, ((mkRat (23007) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 45, 25, 16, 1, 156, 56], ⟨areaIndex (1, 5, 6), true, ((mkRat (47547) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 51, 141, 20, 137, 151, 58], ⟨areaIndex (4, 7, 9), true, ((mkRat (163177) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [158, 127, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (225053) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [156, 8, 16], ⟨areaIndex (0, 3, 6), true, ((mkRat (169117) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [153, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (156883) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [151, 57, 20], ⟨areaIndex (0, 3, 9), false, ((mkRat (307869) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [109, 152, 149], ⟨areaIndex (0, 4, 7), true, ((mkRat (89469) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [110, 152, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (206683) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [126, 152, 131], ⟨areaIndex (0, 4, 9), true, ((mkRat (103903) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [155, 24, 27], ⟨areaIndex (1, 2, 3), true, ((mkRat (8777) 25000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [44, 150, 116], ⟨areaIndex (1, 3, 8), true, ((mkRat (181061) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [108, 156, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (198659) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 151, 162], ⟨areaIndex (3, 4, 7), true, ((mkRat (354397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [53, 27, 164, 127, 7, 25], ⟨areaIndex (3, 4, 6), true, ((mkRat (77343) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [53, 27, 164, 127, 167, 29, 173], ⟨areaIndex (4, 6, 7), true, ((mkRat (36921) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [53, 27, 164, 127, 168, 30, 141], ⟨areaIndex (4, 6, 8), true, ((mkRat (88227) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [56, 172, 145, 8, 56], ⟨areaIndex (0, 4, 5), false, ((mkRat (499029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [56, 172, 145, 8, 10, 173], ⟨areaIndex (3, 5, 7), true, ((mkRat (312021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 9, false⟩, [56, 172, 145, 8, 165, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (134749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [56, 172, 145, 8, 154, 42, 48], ⟨areaIndex (5, 7, 8), true, ((mkRat (58071) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [56, 174, 152, 164, 154, 42, 48], ⟨areaIndex (6, 7, 8), true, ((mkRat (102009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [57, 178, 147, 8, 58, 42], ⟨areaIndex (3, 5, 8), false, ((mkRat (688959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [57, 151, 20, 165, 163, 171, 34], ⟨areaIndex (1, 8, 9), true, ((mkRat (167481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [57, 151, 20, 165, 168, 141, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (159577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [57, 151, 20, 165, 18, 142, 181], ⟨areaIndex (6, 8, 9), true, ((mkRat (30177) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [58, 44, 160, 165, 10, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (49427) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [166, 179, 17, 8, 0, 134], ⟨areaIndex (0, 1, 5), true, ((mkRat (167291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [166, 179, 17, 8, 7, 169], ⟨areaIndex (0, 4, 5), true, ((mkRat (198143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [166, 179, 17, 8, 10, 20], ⟨areaIndex (0, 5, 7), true, ((mkRat (118867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [166, 179, 17, 8, 11, 160], ⟨areaIndex (0, 5, 8), true, ((mkRat (6631) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 3, false⟩, [166, 179, 17, 8, 53, 150], ⟨areaIndex (1, 3, 5), false, ((mkRat (610861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [166, 179, 17, 8, 56, 39], ⟨areaIndex (3, 4, 5), false, ((mkRat (338221) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [59, 176, 18, 152, 189, 143, 180], ⟨areaIndex (5, 6, 7), true, ((mkRat (149631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [59, 176, 18, 152, 17, 144, 50], ⟨areaIndex (5, 6, 9), true, ((mkRat (121199) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [191, 156, 161, 27, 132, 39, 144], ⟨areaIndex (4, 6, 9), true, ((mkRat (132933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [192, 45, 156, 174, 0, 1, 187], ⟨areaIndex (0, 1, 6), true, ((mkRat (24077) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [192, 45, 156, 174, 7, 188], ⟨areaIndex (0, 4, 6), true, ((mkRat (42133) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [192, 45, 156, 174, 63, 182], ⟨areaIndex (3, 6, 8), false, ((mkRat (74909) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [62, 162, 186, 39, 27, 28, 157], ⟨areaIndex (1, 6, 9), true, ((mkRat (51621) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [182, 50, 44, 179, 164, 16, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (126103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [198, 185, 44, 41, 25, 28, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (107581) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [53, 27, 196], ⟨areaIndex (0, 3, 6), false, ((mkRat (307437) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [199, 196, 200], ⟨areaIndex (0, 1, 9), true, ((mkRat (421961) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [159, 4, 190], ⟨areaIndex (0, 2, 8), true, ((mkRat (389657) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [57, 186, 20], ⟨areaIndex (0, 3, 9), false, ((mkRat (9611) 15625))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [179, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (320749) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [175, 197, 149], ⟨areaIndex (0, 4, 7), true, ((mkRat (469407) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [176, 197, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (218993) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [195, 197, 200], ⟨areaIndex (0, 4, 9), true, ((mkRat (26723) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [174, 156, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (4999) 12500))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [39, 186, 162], ⟨areaIndex (3, 4, 7), true, ((mkRat (355031) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 44, 184], ⟨areaIndex (3, 4, 8), true, ((mkRat (345577) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [44, 41, 185], ⟨areaIndex (3, 6, 8), true, ((mkRat (76677) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [45, 175, 193], ⟨areaIndex (4, 5, 7), true, ((mkRat (106809) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [45, 195, 194], ⟨areaIndex (4, 5, 9), true, ((mkRat (86783) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 17, 8, 209, 205], ⟨areaIndex (0, 4, 5), true, ((mkRat (40031) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [10, 17, 8, 20, 205], ⟨areaIndex (0, 5, 7), true, ((mkRat (118989) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [11, 17, 8, 160, 205], ⟨areaIndex (0, 5, 8), true, ((mkRat (33189) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [10, 18, 164, 154, 58], ⟨areaIndex (0, 6, 7), true, ((mkRat (30453) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [39, 0, 25, 206, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (118857) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [42, 206, 44, 10, 58], ⟨areaIndex (3, 7, 9), true, ((mkRat (99539) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [174, 216, 45, 7, 192], ⟨areaIndex (0, 4, 6), true, ((mkRat (5281) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 9⟩), [210, 17, 215, 8, 177], ⟨areaIndex (3, 5, 9), true, ((mkRat (69611) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [42, 207, 48, 10, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (31051) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [170, 18, 27, 204, 24, 11, 54], ⟨areaIndex (2, 3, 6), true, ((mkRat (84159) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [210, 18, 45, 11, 174, 218, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (155013) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [211, 196, 207, 27, 10, 28, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (178483) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [212, 196, 208, 27, 11, 28, 56], ⟨areaIndex (1, 6, 8), true, ((mkRat (21711) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [213, 4, 18, 35, 11, 37, 202], ⟨areaIndex (2, 5, 8), true, ((mkRat (165423) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [224, 39, 51, 7, 20, 212, 62], ⟨areaIndex (0, 8, 9), true, ((mkRat (4661) 25000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 45, 25, 16, 1, 226, 56], ⟨areaIndex (1, 5, 6), true, ((mkRat (19071) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 51, 212, 20, 208, 221, 58], ⟨areaIndex (4, 7, 9), true, ((mkRat (167799) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [228, 196, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (57413) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [226, 8, 16], ⟨areaIndex (0, 3, 6), true, ((mkRat (341013) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [223, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (162611) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [221, 57, 20], ⟨areaIndex (0, 3, 9), false, ((mkRat (614419) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [175, 222, 219], ⟨areaIndex (0, 4, 7), true, ((mkRat (475409) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [176, 222, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (219223) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [195, 222, 200], ⟨areaIndex (0, 4, 9), true, ((mkRat (107007) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [225, 24, 27], ⟨areaIndex (1, 2, 3), true, ((mkRat (177159) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [44, 220, 183], ⟨areaIndex (1, 3, 8), true, ((mkRat (189669) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [174, 226, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (402699) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 221, 232], ⟨areaIndex (3, 4, 7), true, ((mkRat (180169) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [53, 27, 234, 196, 7, 25], ⟨areaIndex (3, 4, 6), true, ((mkRat (38799) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [53, 27, 234, 196, 237, 29, 243], ⟨areaIndex (4, 6, 7), true, ((mkRat (94839) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [53, 27, 234, 196, 238, 30, 212], ⟨areaIndex (4, 6, 8), true, ((mkRat (182703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [53, 27, 234, 196, 239, 201, 39], ⟨areaIndex (4, 6, 9), true, ((mkRat (66561) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [56, 242, 216, 8, 56], ⟨areaIndex (0, 4, 5), false, ((mkRat (30853) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [56, 242, 216, 8, 10, 243], ⟨areaIndex (3, 5, 7), true, ((mkRat (158177) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 9, false⟩, [56, 242, 216, 8, 235, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (141119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [56, 242, 216, 8, 224, 42, 48], ⟨areaIndex (5, 7, 8), true, ((mkRat (118339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [56, 244, 222, 234, 224, 42, 48], ⟨areaIndex (6, 7, 8), true, ((mkRat (20553) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [57, 249, 217, 8, 58, 42], ⟨areaIndex (3, 5, 8), false, ((mkRat (43019) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [57, 221, 20, 235, 233, 241, 34], ⟨areaIndex (1, 8, 9), true, ((mkRat (171183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [57, 221, 20, 235, 238, 212, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (2059) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [57, 221, 20, 235, 18, 213, 252], ⟨areaIndex (6, 8, 9), true, ((mkRat (30391) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 4, false⟩, [58, 44, 230, 235, 56, 59], ⟨areaIndex (0, 4, 9), false, ((mkRat (102937) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [58, 44, 230, 235, 10, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (49989) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [236, 250, 17, 8, 0, 203], ⟨areaIndex (0, 1, 5), true, ((mkRat (84457) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [236, 250, 17, 8, 7, 239], ⟨areaIndex (0, 4, 5), true, ((mkRat (3132) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [236, 250, 17, 8, 10, 20], ⟨areaIndex (0, 5, 7), true, ((mkRat (59561) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [236, 250, 17, 8, 11, 230], ⟨areaIndex (0, 5, 8), true, ((mkRat (26653) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 3, false⟩, [236, 250, 17, 8, 53, 220], ⟨areaIndex (1, 3, 5), false, ((mkRat (609899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [236, 250, 17, 8, 56, 39], ⟨areaIndex (3, 4, 5), false, ((mkRat (67577) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [59, 246, 18, 222, 261, 214, 251], ⟨areaIndex (5, 6, 7), true, ((mkRat (7747) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [59, 246, 18, 222, 17, 215, 50], ⟨areaIndex (5, 6, 9), true, ((mkRat (122963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [257, 247, 200, 222, 224, 48, 51], ⟨areaIndex (6, 7, 8), true, ((mkRat (103063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [263, 226, 231, 27, 201, 39, 215], ⟨areaIndex (4, 6, 9), true, ((mkRat (135457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [264, 45, 226, 244, 0, 1, 259], ⟨areaIndex (0, 1, 6), true, ((mkRat (24143) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [264, 45, 226, 244, 7, 260], ⟨areaIndex (0, 4, 6), true, ((mkRat (84689) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [264, 45, 226, 244, 63, 253], ⟨areaIndex (3, 6, 8), false, ((mkRat (299509) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [62, 232, 258, 39, 27, 28, 227], ⟨areaIndex (1, 6, 9), true, ((mkRat (104407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [253, 50, 44, 250, 234, 16, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (12651) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [271, 256, 44, 41, 25, 28, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (10769) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [53, 27, 269], ⟨areaIndex (0, 3, 6), false, ((mkRat (307173) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [272, 269, 273], ⟨areaIndex (0, 1, 9), true, ((mkRat (424061) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [229, 4, 262], ⟨areaIndex (0, 2, 8), true, ((mkRat (48961) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [57, 258, 20], ⟨areaIndex (0, 3, 9), false, ((mkRat (30699) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [250, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (327119) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [245, 270, 219], ⟨areaIndex (0, 4, 7), true, ((mkRat (120217) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [246, 270, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (445081) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [268, 270, 273], ⟨areaIndex (0, 4, 9), true, ((mkRat (86269) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [244, 226, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (403209) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [39, 258, 232], ⟨areaIndex (3, 4, 7), true, ((mkRat (360777) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 44, 255], ⟨areaIndex (3, 4, 8), true, ((mkRat (1096) 3125))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [44, 41, 256], ⟨areaIndex (3, 6, 8), true, ((mkRat (76891) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [45, 245, 265], ⟨areaIndex (4, 5, 7), true, ((mkRat (218809) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [45, 268, 266], ⟨areaIndex (4, 5, 9), true, ((mkRat (17571) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 17, 8, 282, 278], ⟨areaIndex (0, 4, 5), true, ((mkRat (201093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [10, 17, 8, 20, 278], ⟨areaIndex (0, 5, 7), true, ((mkRat (119207) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [11, 17, 8, 230, 278], ⟨areaIndex (0, 5, 8), true, ((mkRat (1667) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [10, 18, 234, 224, 58], ⟨areaIndex (0, 6, 7), true, ((mkRat (123919) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [39, 0, 25, 279, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (59961) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [42, 279, 44, 10, 58], ⟨areaIndex (3, 7, 9), true, ((mkRat (25041) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [244, 289, 45, 7, 264], ⟨areaIndex (0, 4, 6), true, ((mkRat (169527) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 9⟩), [283, 17, 288, 8, 248], ⟨areaIndex (3, 5, 9), true, ((mkRat (142167) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [42, 280, 48, 10, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (9799) 62500))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [240, 18, 27, 277, 24, 11, 54], ⟨areaIndex (2, 3, 6), true, ((mkRat (21117) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [283, 18, 45, 11, 244, 291, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (31121) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [284, 269, 280, 27, 10, 28, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (180871) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [285, 269, 281, 27, 11, 28, 56], ⟨areaIndex (1, 6, 8), true, ((mkRat (21943) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [286, 4, 18, 35, 11, 37, 275], ⟨areaIndex (2, 5, 8), true, ((mkRat (33139) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [297, 39, 51, 7, 20, 285, 62], ⟨areaIndex (0, 8, 9), true, ((mkRat (18733) 100000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 45, 25, 16, 1, 299, 56], ⟨areaIndex (1, 5, 6), true, ((mkRat (95411) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 51, 285, 20, 281, 294, 58], ⟨areaIndex (4, 7, 9), true, ((mkRat (84671) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [301, 269, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (57711) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [299, 8, 16], ⟨areaIndex (0, 3, 6), true, ((mkRat (68321) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [296, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (328167) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [294, 57, 20], ⟨areaIndex (0, 3, 9), false, ((mkRat (306897) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [245, 295, 292], ⟨areaIndex (0, 4, 7), true, ((mkRat (120781) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [246, 295, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (44523) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [268, 295, 273], ⟨areaIndex (0, 4, 9), true, ((mkRat (215747) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [298, 24, 27], ⟨areaIndex (1, 2, 3), true, ((mkRat (44367) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [44, 293, 254], ⟨areaIndex (1, 3, 8), true, ((mkRat (76821) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [244, 299, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (403801) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 294, 305], ⟨areaIndex (3, 4, 7), true, ((mkRat (181253) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [53, 27, 307, 269, 7, 25], ⟨areaIndex (3, 4, 6), true, ((mkRat (31061) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [53, 27, 307, 269, 310, 29, 316], ⟨areaIndex (4, 6, 7), true, ((mkRat (23887) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [53, 27, 307, 269, 311, 30, 285], ⟨areaIndex (4, 6, 8), true, ((mkRat (36931) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [56, 315, 289, 8, 10, 316], ⟨areaIndex (3, 5, 7), true, ((mkRat (317331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 9, false⟩, [56, 315, 289, 8, 308, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (142683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [56, 315, 289, 8, 297, 42, 48], ⟨areaIndex (5, 7, 8), true, ((mkRat (119033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [57, 320, 290, 8, 58, 42], ⟨areaIndex (3, 5, 8), false, ((mkRat (43003) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [57, 294, 20, 308, 306, 314, 34], ⟨areaIndex (1, 8, 9), true, ((mkRat (21539) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [57, 294, 20, 308, 311, 285, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (83211) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [57, 294, 20, 308, 18, 286, 267], ⟨areaIndex (6, 8, 9), true, ((mkRat (6091) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 4, false⟩, [58, 44, 303, 308, 56, 59], ⟨areaIndex (0, 4, 9), false, ((mkRat (822873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [58, 44, 303, 308, 10, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (50133) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [309, 321, 17, 8, 0, 276], ⟨areaIndex (0, 1, 5), true, ((mkRat (42351) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [309, 321, 17, 8, 7, 312], ⟨areaIndex (0, 4, 5), true, ((mkRat (201177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [309, 321, 17, 8, 10, 20], ⟨areaIndex (0, 5, 7), true, ((mkRat (119243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [309, 321, 17, 8, 11, 303], ⟨areaIndex (0, 5, 8), true, ((mkRat (4173) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 3, false⟩, [309, 321, 17, 8, 53, 293], ⟨areaIndex (1, 3, 5), false, ((mkRat (304721) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [309, 321, 17, 8, 56, 39], ⟨areaIndex (3, 4, 5), false, ((mkRat (675451) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [59, 319, 18, 295, 331, 287, 322], ⟨areaIndex (5, 6, 7), true, ((mkRat (39161) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [59, 319, 18, 295, 17, 288, 50], ⟨areaIndex (5, 6, 9), true, ((mkRat (30867) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [327, 268, 273, 295, 297, 48, 51], ⟨areaIndex (6, 7, 8), true, ((mkRat (103499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [333, 299, 304, 27, 274, 39, 288], ⟨areaIndex (4, 6, 9), true, ((mkRat (27237) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [334, 45, 299, 317, 0, 1, 329], ⟨areaIndex (0, 1, 6), true, ((mkRat (48329) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [334, 45, 299, 317, 7, 330], ⟨areaIndex (0, 4, 6), true, ((mkRat (84829) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [334, 45, 299, 317, 63, 323], ⟨areaIndex (3, 6, 8), false, ((mkRat (9358) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [62, 305, 328, 39, 27, 28, 300], ⟨areaIndex (1, 6, 9), true, ((mkRat (52363) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [323, 50, 44, 321, 307, 16, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (63301) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [341, 326, 44, 41, 25, 28, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (26931) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [53, 27, 339], ⟨areaIndex (0, 3, 6), false, ((mkRat (307087) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [342, 339, 343], ⟨areaIndex (0, 1, 9), true, ((mkRat (106161) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [302, 4, 332], ⟨areaIndex (0, 2, 8), true, ((mkRat (392231) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [57, 328, 20], ⟨areaIndex (0, 3, 9), false, ((mkRat (153423) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [321, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (328683) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [318, 340, 292], ⟨areaIndex (0, 4, 7), true, ((mkRat (484673) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [319, 340, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (447313) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [338, 340, 343], ⟨areaIndex (0, 4, 9), true, ((mkRat (86489) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [317, 299, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (40391) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [39, 328, 305], ⟨areaIndex (3, 4, 7), true, ((mkRat (22663) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 44, 325], ⟨areaIndex (3, 4, 8), true, ((mkRat (176211) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [44, 41, 326], ⟨areaIndex (3, 6, 8), true, ((mkRat (15391) 50000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [45, 318, 335], ⟨areaIndex (4, 5, 7), true, ((mkRat (22037) 50000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [45, 338, 336], ⟨areaIndex (4, 5, 9), true, ((mkRat (352653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 17, 8, 352, 348], ⟨areaIndex (0, 4, 5), true, ((mkRat (100677) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [10, 17, 8, 20, 348], ⟨areaIndex (0, 5, 7), true, ((mkRat (119263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [11, 17, 8, 303, 348], ⟨areaIndex (0, 5, 8), true, ((mkRat (66779) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [10, 18, 307, 297, 58], ⟨areaIndex (0, 6, 7), true, ((mkRat (124567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [39, 0, 25, 349, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (120183) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [39, 8, 353, 349, 56], ⟨areaIndex (3, 5, 9), true, ((mkRat (14293) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [42, 349, 44, 10, 58], ⟨areaIndex (3, 7, 9), true, ((mkRat (100317) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [317, 359, 45, 7, 334], ⟨areaIndex (0, 4, 6), true, ((mkRat (169699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [42, 350, 48, 10, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (39323) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [313, 18, 27, 347, 24, 11, 54], ⟨areaIndex (2, 3, 6), true, ((mkRat (10567) 62500))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [353, 18, 45, 11, 317, 361, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (31149) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [354, 339, 350, 27, 10, 28, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (181649) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [355, 339, 351, 27, 11, 28, 56], ⟨areaIndex (1, 6, 8), true, ((mkRat (176147) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [356, 4, 18, 35, 11, 37, 345], ⟨areaIndex (2, 5, 8), true, ((mkRat (8289) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [367, 39, 51, 7, 20, 355, 62], ⟨areaIndex (0, 8, 9), true, ((mkRat (1501) 8000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 45, 25, 16, 1, 369, 56], ⟨areaIndex (1, 5, 6), true, ((mkRat (1491) 15625))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 51, 355, 20, 351, 365, 58], ⟨areaIndex (4, 7, 9), true, ((mkRat (21227) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [371, 339, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (462463) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [369, 8, 16], ⟨areaIndex (0, 3, 6), true, ((mkRat (68349) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [364, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (32893) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [365, 57, 20], ⟨areaIndex (0, 3, 9), false, ((mkRat (613641) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [318, 366, 362], ⟨areaIndex (0, 4, 7), true, ((mkRat (242681) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [319, 366, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (223677) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [338, 366, 343], ⟨areaIndex (0, 4, 9), true, ((mkRat (216243) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [368, 24, 27], ⟨areaIndex (1, 2, 3), true, ((mkRat (5548) 15625))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [44, 363, 324], ⟨areaIndex (1, 3, 8), true, ((mkRat (77099) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [317, 369, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (8081) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 365, 375], ⟨areaIndex (3, 4, 7), true, ((mkRat (363133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [53, 27, 377, 339, 7, 25], ⟨areaIndex (3, 4, 6), true, ((mkRat (155331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [53, 27, 377, 339, 380, 29, 386], ⟨areaIndex (4, 6, 7), true, ((mkRat (191513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [53, 27, 377, 339, 381, 30, 355], ⟨areaIndex (4, 6, 8), true, ((mkRat (185289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [56, 385, 359, 8, 10, 386], ⟨areaIndex (3, 5, 7), true, ((mkRat (63513) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 9, false⟩, [56, 385, 359, 8, 378, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (143077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [56, 385, 359, 8, 367, 42, 48], ⟨areaIndex (5, 7, 8), true, ((mkRat (14907) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [57, 390, 360, 8, 58, 42], ⟨areaIndex (3, 5, 8), false, ((mkRat (343991) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [57, 365, 20, 378, 376, 384, 34], ⟨areaIndex (1, 8, 9), true, ((mkRat (172639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [57, 365, 20, 378, 381, 355, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (166949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [57, 365, 20, 378, 18, 356, 337], ⟨areaIndex (6, 8, 9), true, ((mkRat (122037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 4, false⟩, [58, 44, 373, 378, 56, 59], ⟨areaIndex (0, 4, 9), false, ((mkRat (102839) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [58, 44, 373, 378, 10, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (100341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [379, 391, 17, 8, 0, 346], ⟨areaIndex (0, 1, 5), true, ((mkRat (33907) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [379, 391, 17, 8, 7, 382], ⟨areaIndex (0, 4, 5), true, ((mkRat (201377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [379, 391, 17, 8, 10, 20], ⟨areaIndex (0, 5, 7), true, ((mkRat (119273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [379, 391, 17, 8, 11, 373], ⟨areaIndex (0, 5, 8), true, ((mkRat (66807) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 3, false⟩, [379, 391, 17, 8, 53, 363], ⟨areaIndex (1, 3, 5), false, ((mkRat (60933) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [379, 391, 17, 8, 56, 39], ⟨areaIndex (3, 4, 5), false, ((mkRat (168843) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [59, 389, 18, 366, 401, 357, 392], ⟨areaIndex (5, 6, 7), true, ((mkRat (39291) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [59, 389, 18, 366, 17, 358, 50], ⟨areaIndex (5, 6, 9), true, ((mkRat (61807) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [397, 338, 343, 366, 367, 48, 51], ⟨areaIndex (6, 7, 8), true, ((mkRat (51821) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [403, 369, 374, 27, 344, 39, 358], ⟨areaIndex (4, 6, 9), true, ((mkRat (136393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [404, 45, 369, 387, 0, 1, 399], ⟨areaIndex (0, 1, 6), true, ((mkRat (193361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [404, 45, 369, 387, 7, 400], ⟨areaIndex (0, 4, 6), true, ((mkRat (42433) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [404, 45, 369, 387, 63, 393], ⟨areaIndex (3, 6, 8), false, ((mkRat (119777) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [62, 375, 398, 39, 27, 28, 370], ⟨areaIndex (1, 6, 9), true, ((mkRat (10483) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [393, 50, 44, 391, 377, 16, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (3957) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [411, 396, 44, 41, 25, 28, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (107751) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [53, 27, 409], ⟨areaIndex (0, 3, 6), false, ((mkRat (614129) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [412, 409, 413], ⟨areaIndex (0, 1, 9), true, ((mkRat (84963) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [372, 4, 402], ⟨areaIndex (0, 2, 8), true, ((mkRat (196197) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [57, 398, 20], ⟨areaIndex (0, 3, 9), false, ((mkRat (613617) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [391, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (329077) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [388, 410, 362], ⟨areaIndex (0, 4, 7), true, ((mkRat (121453) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [389, 410, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (448021) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [408, 410, 413], ⟨areaIndex (0, 4, 9), true, ((mkRat (432749) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [387, 369, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (101019) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [39, 398, 375], ⟨areaIndex (3, 4, 7), true, ((mkRat (363157) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 44, 395], ⟨areaIndex (3, 4, 8), true, ((mkRat (352949) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [44, 41, 396], ⟨areaIndex (3, 6, 8), true, ((mkRat (308037) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [45, 388, 405], ⟨areaIndex (4, 5, 7), true, ((mkRat (441677) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [45, 408, 406], ⟨areaIndex (4, 5, 9), true, ((mkRat (353007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 17, 8, 422, 418], ⟨areaIndex (0, 4, 5), true, ((mkRat (8057) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [10, 17, 8, 20, 418], ⟨areaIndex (0, 5, 7), true, ((mkRat (119277) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [11, 17, 8, 373, 418], ⟨areaIndex (0, 5, 8), true, ((mkRat (133619) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [10, 18, 377, 367, 58], ⟨areaIndex (0, 6, 7), true, ((mkRat (124773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [39, 0, 25, 419, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (120249) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [39, 8, 423, 419, 56], ⟨areaIndex (3, 5, 9), true, ((mkRat (71573) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [42, 419, 44, 10, 58], ⟨areaIndex (3, 7, 9), true, ((mkRat (25089) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [387, 429, 45, 7, 404], ⟨areaIndex (0, 4, 6), true, ((mkRat (169743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [42, 420, 48, 10, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (39361) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [383, 18, 27, 417, 24, 11, 54], ⟨areaIndex (2, 3, 6), true, ((mkRat (169107) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [423, 18, 45, 11, 387, 431, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (155781) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [424, 409, 420, 27, 10, 28, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (4547) 25000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [425, 409, 421, 27, 11, 28, 56], ⟨areaIndex (1, 6, 8), true, ((mkRat (176333) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [426, 4, 18, 35, 11, 37, 415], ⟨areaIndex (2, 5, 8), true, ((mkRat (6633) 40000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [437, 39, 51, 7, 20, 425, 62], ⟨areaIndex (0, 8, 9), true, ((mkRat (46929) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 45, 25, 16, 1, 439, 56], ⟨areaIndex (1, 5, 6), true, ((mkRat (95427) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 51, 425, 20, 421, 435, 58], ⟨areaIndex (4, 7, 9), true, ((mkRat (84981) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [441, 409, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (231347) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [439, 8, 16], ⟨areaIndex (0, 3, 6), true, ((mkRat (341781) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [434, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (164573) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [435, 57, 20], ⟨areaIndex (0, 3, 9), false, ((mkRat (306801) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [388, 436, 432], ⟨areaIndex (0, 4, 7), true, ((mkRat (486029) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [389, 436, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (14001) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [408, 436, 413], ⟨areaIndex (0, 4, 9), true, ((mkRat (10819) 25000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [438, 24, 27], ⟨areaIndex (1, 2, 3), true, ((mkRat (355107) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [44, 433, 394], ⟨areaIndex (1, 3, 8), true, ((mkRat (12059) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [387, 439, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (25257) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 435, 445], ⟨areaIndex (3, 4, 7), true, ((mkRat (181659) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [53, 27, 447, 409, 7, 25], ⟨areaIndex (3, 4, 6), true, ((mkRat (155337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [53, 27, 447, 409, 450, 29, 456], ⟨areaIndex (4, 6, 7), true, ((mkRat (38327) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [53, 27, 447, 409, 451, 30, 425], ⟨areaIndex (4, 6, 8), true, ((mkRat (37097) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [56, 455, 429, 8, 10, 456], ⟨areaIndex (3, 5, 7), true, ((mkRat (158813) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 9, false⟩, [56, 455, 429, 8, 448, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (71593) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [56, 455, 429, 8, 437, 42, 48], ⟨areaIndex (5, 7, 8), true, ((mkRat (119323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [57, 460, 430, 8, 58, 42], ⟨areaIndex (3, 5, 8), false, ((mkRat (137593) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [57, 435, 20, 448, 446, 454, 34], ⟨areaIndex (1, 8, 9), true, ((mkRat (172731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [57, 435, 20, 448, 451, 425, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (167111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [57, 435, 20, 448, 18, 426, 407], ⟨areaIndex (6, 8, 9), true, ((mkRat (122123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 4, false⟩, [58, 44, 443, 448, 56, 59], ⟨areaIndex (0, 4, 9), false, ((mkRat (411333) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [58, 44, 443, 448, 10, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (50181) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [449, 461, 17, 8, 0, 416], ⟨areaIndex (0, 1, 5), true, ((mkRat (42393) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [449, 461, 17, 8, 7, 452], ⟨areaIndex (0, 4, 5), true, ((mkRat (25179) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [449, 461, 17, 8, 10, 20], ⟨areaIndex (0, 5, 7), true, ((mkRat (1491) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [449, 461, 17, 8, 11, 443], ⟨areaIndex (0, 5, 8), true, ((mkRat (33409) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 3, false⟩, [449, 461, 17, 8, 53, 433], ⟨areaIndex (1, 3, 5), false, ((mkRat (609301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [449, 461, 17, 8, 56, 39], ⟨areaIndex (3, 4, 5), false, ((mkRat (675353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [59, 459, 18, 436, 471, 427, 462], ⟨areaIndex (5, 6, 7), true, ((mkRat (157301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [59, 459, 18, 436, 17, 428, 50], ⟨areaIndex (5, 6, 9), true, ((mkRat (15457) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [467, 408, 413, 436, 437, 48, 51], ⟨areaIndex (6, 7, 8), true, ((mkRat (25921) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [473, 439, 444, 27, 414, 39, 428], ⟨areaIndex (4, 6, 9), true, ((mkRat (136457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [474, 45, 439, 457, 0, 1, 469], ⟨areaIndex (0, 1, 6), true, ((mkRat (193373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [474, 45, 439, 457, 7, 470], ⟨areaIndex (0, 4, 6), true, ((mkRat (169751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [474, 45, 439, 457, 63, 463], ⟨areaIndex (3, 6, 8), false, ((mkRat (299439) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [62, 445, 468, 39, 27, 28, 440], ⟨areaIndex (1, 6, 9), true, ((mkRat (5243) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [463, 50, 44, 461, 447, 16, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (12663) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [481, 466, 44, 41, 25, 28, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (53881) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [53, 27, 479], ⟨areaIndex (0, 3, 6), false, ((mkRat (614117) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [482, 479, 483], ⟨areaIndex (0, 1, 9), true, ((mkRat (424863) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [442, 4, 472], ⟨areaIndex (0, 2, 8), true, ((mkRat (392461) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [57, 468, 20], ⟨areaIndex (0, 3, 9), false, ((mkRat (153399) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [461, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (164593) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [458, 480, 432], ⟨areaIndex (0, 4, 7), true, ((mkRat (486159) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [459, 480, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (112059) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [478, 480, 483], ⟨areaIndex (0, 4, 9), true, ((mkRat (216419) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [457, 439, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (202059) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [39, 468, 445], ⟨areaIndex (3, 4, 7), true, ((mkRat (90831) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 44, 465], ⟨areaIndex (3, 4, 8), true, ((mkRat (353111) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [44, 41, 466], ⟨areaIndex (3, 6, 8), true, ((mkRat (308123) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [45, 458, 475], ⟨areaIndex (4, 5, 7), true, ((mkRat (27621) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [45, 478, 476], ⟨areaIndex (4, 5, 9), true, ((mkRat (353113) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 17, 8, 492, 488], ⟨areaIndex (0, 4, 5), true, ((mkRat (40289) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [10, 17, 8, 20, 488], ⟨areaIndex (0, 5, 7), true, ((mkRat (59641) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [11, 17, 8, 443, 488], ⟨areaIndex (0, 5, 8), true, ((mkRat (133637) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [10, 18, 447, 437, 58], ⟨areaIndex (0, 6, 7), true, ((mkRat (62417) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [39, 0, 25, 489, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (120267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [39, 8, 493, 489, 56], ⟨areaIndex (3, 5, 9), true, ((mkRat (35801) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [42, 489, 44, 10, 58], ⟨areaIndex (3, 7, 9), true, ((mkRat (50183) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [457, 499, 45, 7, 474], ⟨areaIndex (0, 4, 6), true, ((mkRat (84877) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [42, 490, 48, 10, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (15749) 100000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [453, 18, 27, 487, 24, 11, 54], ⟨areaIndex (2, 3, 6), true, ((mkRat (169119) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [493, 18, 45, 11, 457, 501, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (155791) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [494, 479, 490, 27, 10, 28, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (3639) 20000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [495, 479, 491, 27, 11, 28, 56], ⟨areaIndex (1, 6, 8), true, ((mkRat (176389) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [496, 4, 18, 35, 11, 37, 485], ⟨areaIndex (2, 5, 8), true, ((mkRat (82921) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [507, 39, 51, 7, 20, 495, 62], ⟨areaIndex (0, 8, 9), true, ((mkRat (5867) 31250))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 45, 25, 16, 1, 509, 56], ⟨areaIndex (1, 5, 6), true, ((mkRat (23857) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 51, 495, 20, 491, 505, 58], ⟨areaIndex (4, 7, 9), true, ((mkRat (34001) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [511, 479, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (231381) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [509, 8, 16], ⟨areaIndex (0, 3, 6), true, ((mkRat (341791) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [504, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (82301) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [505, 57, 20], ⟨areaIndex (0, 3, 9), false, ((mkRat (76699) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [458, 506, 502], ⟨areaIndex (0, 4, 7), true, ((mkRat (486223) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [459, 506, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (448239) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [478, 506, 483], ⟨areaIndex (0, 4, 9), true, ((mkRat (432841) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [508, 24, 27], ⟨areaIndex (1, 2, 3), true, ((mkRat (355119) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [44, 503, 464], ⟨areaIndex (1, 3, 8), true, ((mkRat (192999) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [457, 509, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (12629) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 505, 515], ⟨areaIndex (3, 4, 7), true, ((mkRat (363371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [53, 27, 517, 479, 7, 25], ⟨areaIndex (3, 4, 6), true, ((mkRat (155339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [53, 27, 517, 479, 520, 29, 526], ⟨areaIndex (4, 6, 7), true, ((mkRat (19167) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [53, 27, 517, 479, 521, 30, 495], ⟨areaIndex (4, 6, 8), true, ((mkRat (23193) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [56, 525, 499, 8, 10, 526], ⟨areaIndex (3, 5, 7), true, ((mkRat (158821) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 9, false⟩, [56, 525, 499, 8, 518, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (28643) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [56, 525, 499, 8, 507, 42, 48], ⟨areaIndex (5, 7, 8), true, ((mkRat (59671) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [57, 530, 500, 8, 58, 42], ⟨areaIndex (3, 5, 8), false, ((mkRat (687959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [57, 505, 20, 518, 516, 524, 34], ⟨areaIndex (1, 8, 9), true, ((mkRat (43189) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [57, 505, 20, 518, 521, 495, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (4179) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [57, 505, 20, 518, 18, 496, 477], ⟨areaIndex (6, 8, 9), true, ((mkRat (122151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 4, false⟩, [58, 44, 513, 518, 56, 59], ⟨areaIndex (0, 4, 9), false, ((mkRat (411327) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [58, 44, 513, 518, 10, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (6273) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [519, 531, 17, 8, 0, 486], ⟨areaIndex (0, 1, 5), true, ((mkRat (84791) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [519, 531, 17, 8, 7, 522], ⟨areaIndex (0, 4, 5), true, ((mkRat (201447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [519, 531, 17, 8, 11, 513], ⟨areaIndex (0, 5, 8), true, ((mkRat (66821) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 3, false⟩, [519, 531, 17, 8, 53, 503], ⟨areaIndex (1, 3, 5), false, ((mkRat (304647) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [519, 531, 17, 8, 56, 39], ⟨areaIndex (3, 4, 5), false, ((mkRat (675347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [59, 529, 18, 506, 500, 497, 532], ⟨areaIndex (5, 6, 7), true, ((mkRat (157337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [59, 529, 18, 506, 17, 498, 50], ⟨areaIndex (5, 6, 9), true, ((mkRat (30917) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [537, 478, 483, 506, 507, 48, 51], ⟨areaIndex (6, 7, 8), true, ((mkRat (103697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [542, 509, 514, 27, 484, 39, 498], ⟨areaIndex (4, 6, 9), true, ((mkRat (136477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [543, 45, 509, 527, 0, 1, 539], ⟨areaIndex (0, 1, 6), true, ((mkRat (6043) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [543, 45, 509, 527, 7, 540], ⟨areaIndex (0, 4, 6), true, ((mkRat (169757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [543, 45, 509, 527, 63, 533], ⟨areaIndex (3, 6, 8), false, ((mkRat (149719) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [62, 515, 538, 39, 27, 28, 510], ⟨areaIndex (1, 6, 9), true, ((mkRat (10487) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [533, 50, 44, 531, 517, 16, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (15829) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [550, 536, 44, 41, 25, 28, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (21553) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [53, 27, 548], ⟨areaIndex (0, 3, 6), false, ((mkRat (307057) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [551, 548, 552], ⟨areaIndex (0, 1, 9), true, ((mkRat (212439) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [512, 4, 541], ⟨areaIndex (0, 2, 8), true, ((mkRat (98121) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [57, 538, 20], ⟨areaIndex (0, 3, 9), false, ((mkRat (61359) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [531, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (65843) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [528, 549, 502], ⟨areaIndex (0, 4, 7), true, ((mkRat (486261) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [529, 549, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (448301) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [547, 549, 552], ⟨areaIndex (0, 4, 9), true, ((mkRat (216433) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [527, 509, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (40413) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 44, 535], ⟨areaIndex (3, 4, 8), true, ((mkRat (8829) 25000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [44, 41, 536], ⟨areaIndex (3, 6, 8), true, ((mkRat (308151) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [45, 528, 544], ⟨areaIndex (4, 5, 7), true, ((mkRat (442007) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [45, 547, 545], ⟨areaIndex (4, 5, 9), true, ((mkRat (70629) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 17, 8, 561, 557], ⟨areaIndex (0, 4, 5), true, ((mkRat (50363) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [10, 17, 8, 20, 557], ⟨areaIndex (0, 5, 7), true, ((mkRat (119283) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [11, 17, 8, 513, 557], ⟨areaIndex (0, 5, 8), true, ((mkRat (133643) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [10, 18, 517, 507, 58], ⟨areaIndex (0, 6, 7), true, ((mkRat (31213) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [39, 0, 25, 558, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (7517) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [39, 8, 562, 558, 56], ⟨areaIndex (3, 5, 9), true, ((mkRat (7161) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [42, 558, 44, 10, 58], ⟨areaIndex (3, 7, 9), true, ((mkRat (100369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [527, 567, 45, 7, 543], ⟨areaIndex (0, 4, 6), true, ((mkRat (84879) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [42, 559, 48, 10, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (2461) 15625))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [523, 18, 27, 556, 24, 11, 54], ⟨areaIndex (2, 3, 6), true, ((mkRat (169123) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [562, 18, 45, 11, 527, 569, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (77897) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [563, 548, 560, 27, 11, 28, 56], ⟨areaIndex (1, 6, 8), true, ((mkRat (88203) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [564, 4, 18, 35, 11, 37, 554], ⟨areaIndex (2, 5, 8), true, ((mkRat (165847) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [575, 39, 51, 7, 20, 563, 62], ⟨areaIndex (0, 8, 9), true, ((mkRat (23469) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 51, 563, 20, 560, 573, 58], ⟨areaIndex (4, 7, 9), true, ((mkRat (85009) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [578, 548, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (231391) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [577, 8, 16], ⟨areaIndex (0, 3, 6), true, ((mkRat (170897) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [572, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (16461) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [573, 57, 20], ⟨areaIndex (0, 3, 9), false, ((mkRat (613589) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [528, 574, 570], ⟨areaIndex (0, 4, 7), true, ((mkRat (12157) 25000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [529, 574, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (224151) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [576, 24, 27], ⟨areaIndex (1, 2, 3), true, ((mkRat (355123) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [44, 571, 534], ⟨areaIndex (1, 3, 8), true, ((mkRat (96507) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [527, 577, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (404133) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 573, 581], ⟨areaIndex (3, 4, 7), true, ((mkRat (363387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [53, 27, 583, 548, 7, 25], ⟨areaIndex (3, 4, 6), true, ((mkRat (7767) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [53, 27, 583, 548, 586, 29, 591], ⟨areaIndex (4, 6, 7), true, ((mkRat (191681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [53, 27, 583, 548, 587, 30, 563], ⟨areaIndex (4, 6, 8), true, ((mkRat (92781) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 9, false⟩, [56, 590, 567, 8, 584, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (143223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [56, 590, 567, 8, 575, 42, 48], ⟨areaIndex (5, 7, 8), true, ((mkRat (29837) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [57, 573, 20, 584, 582, 589, 34], ⟨areaIndex (1, 8, 9), true, ((mkRat (43191) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [57, 573, 20, 584, 587, 563, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (6687) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [57, 573, 20, 584, 18, 564, 546], ⟨areaIndex (6, 8, 9), true, ((mkRat (122159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 4, false⟩, [58, 44, 580, 584, 56, 59], ⟨areaIndex (0, 4, 9), false, ((mkRat (16453) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [58, 44, 580, 584, 10, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (10037) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [585, 595, 17, 8, 0, 555], ⟨areaIndex (0, 1, 5), true, ((mkRat (33917) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [585, 595, 17, 8, 11, 580], ⟨areaIndex (0, 5, 8), true, ((mkRat (33411) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 3, false⟩, [585, 595, 17, 8, 53, 571], ⟨areaIndex (1, 3, 5), false, ((mkRat (152323) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [585, 595, 17, 8, 56, 39], ⟨areaIndex (3, 4, 5), false, ((mkRat (337673) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [59, 594, 18, 574, 568, 565, 596], ⟨areaIndex (5, 6, 7), true, ((mkRat (157347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [59, 594, 18, 574, 17, 566, 50], ⟨areaIndex (5, 6, 9), true, ((mkRat (15459) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [59, 594, 18, 574, 20, 581, 51], ⟨areaIndex (6, 7, 9), true, ((mkRat (319) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [600, 547, 552, 574, 575, 48, 51], ⟨areaIndex (6, 7, 8), true, ((mkRat (103701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [604, 577, 514, 27, 553, 39, 566], ⟨areaIndex (4, 6, 9), true, ((mkRat (68241) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [605, 45, 577, 592, 0, 1, 602], ⟨areaIndex (0, 1, 6), true, ((mkRat (193377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [605, 45, 577, 592, 7, 567], ⟨areaIndex (0, 4, 6), true, ((mkRat (169759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [550, 599, 44, 41, 25, 28, 30], ⟨areaIndex (1, 4, 9), true, ((mkRat (53883) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [53, 27, 611], ⟨areaIndex (0, 3, 6), false, ((mkRat (614113) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [579, 4, 603], ⟨areaIndex (0, 2, 8), true, ((mkRat (392491) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [57, 601, 20], ⟨areaIndex (0, 3, 9), false, ((mkRat (153397) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [595, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (329223) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [593, 612, 570], ⟨areaIndex (0, 4, 7), true, ((mkRat (121573) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [594, 612, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (448321) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [610, 612, 552], ⟨areaIndex (0, 4, 9), true, ((mkRat (432873) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [592, 577, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (202067) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 44, 598], ⟨areaIndex (3, 4, 8), true, ((mkRat (14127) 40000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [601, 41, 608], ⟨areaIndex (3, 6, 7), true, ((mkRat (5909) 20000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [44, 41, 599], ⟨areaIndex (3, 6, 8), true, ((mkRat (308159) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [45, 593, 606], ⟨areaIndex (4, 5, 7), true, ((mkRat (110507) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [45, 610, 607], ⟨areaIndex (4, 5, 9), true, ((mkRat (176577) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 17, 8, 620, 616], ⟨areaIndex (0, 4, 5), true, ((mkRat (201453) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [10, 18, 583, 575, 58], ⟨areaIndex (0, 6, 7), true, ((mkRat (124857) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [39, 0, 25, 617, 56], ⟨areaIndex (1, 3, 9), true, ((mkRat (60137) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [39, 8, 621, 617, 56], ⟨areaIndex (3, 5, 9), true, ((mkRat (5729) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [42, 618, 48, 10, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (39377) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [588, 18, 27, 615, 24, 11, 54], ⟨areaIndex (2, 3, 6), true, ((mkRat (42281) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [622, 611, 619, 27, 11, 28, 56], ⟨areaIndex (1, 6, 8), true, ((mkRat (176411) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 7), [623, 4, 628, 35, 10, 37, 614], ⟨areaIndex (2, 5, 7), true, ((mkRat (42187) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [624, 4, 18, 35, 11, 37, 614], ⟨areaIndex (2, 5, 8), true, ((mkRat (20731) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [631, 39, 51, 7, 20, 622, 62], ⟨areaIndex (0, 8, 9), true, ((mkRat (37551) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 51, 622, 20, 619, 601, 58], ⟨areaIndex (4, 7, 9), true, ((mkRat (85011) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [633, 611, 18], ⟨areaIndex (0, 1, 8), true, ((mkRat (115697) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [634, 4, 568], ⟨areaIndex (0, 2, 7), true, ((mkRat (381031) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [630, 8, 17], ⟨areaIndex (0, 3, 9), true, ((mkRat (13169) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [593, 612, 628], ⟨areaIndex (0, 4, 7), true, ((mkRat (486297) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [632, 24, 27], ⟨areaIndex (1, 2, 3), true, ((mkRat (88781) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [44, 629, 597], ⟨areaIndex (1, 3, 8), true, ((mkRat (193019) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 601, 637], ⟨areaIndex (3, 4, 7), true, ((mkRat (5678) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [53, 27, 583, 611, 641, 29, 644], ⟨areaIndex (4, 6, 7), true, ((mkRat (47921) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [53, 27, 583, 611, 619, 30, 622], ⟨areaIndex (4, 6, 8), true, ((mkRat (5799) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [56, 621, 627, 8, 631, 42, 48], ⟨areaIndex (5, 7, 8), true, ((mkRat (2387) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [57, 601, 20, 640, 638, 643, 34], ⟨areaIndex (1, 8, 9), true, ((mkRat (86383) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [57, 601, 20, 640, 619, 622, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (167179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [57, 601, 20, 640, 18, 624, 609], ⟨areaIndex (6, 8, 9), true, ((mkRat (61081) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [616, 630, 17, 8, 11, 636], ⟨areaIndex (0, 5, 8), true, ((mkRat (26729) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 3, false⟩, [616, 630, 17, 8, 53, 629], ⟨areaIndex (1, 3, 5), false, ((mkRat (609291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [616, 630, 17, 8, 18, 624, 650], ⟨areaIndex (5, 6, 8), true, ((mkRat (130031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [59, 646, 18, 612, 568, 625, 647], ⟨areaIndex (5, 6, 7), true, ((mkRat (3147) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [59, 646, 18, 612, 17, 626, 50], ⟨areaIndex (5, 6, 9), true, ((mkRat (123673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [59, 646, 18, 612, 20, 637, 51], ⟨areaIndex (6, 7, 9), true, ((mkRat (102081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [652, 577, 514, 27, 613, 39, 626], ⟨areaIndex (4, 6, 9), true, ((mkRat (34121) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [635, 4, 651], ⟨areaIndex (0, 2, 8), true, ((mkRat (392493) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [645, 612, 628], ⟨areaIndex (0, 4, 7), true, ((mkRat (4863) 10000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [646, 612, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (448327) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [657, 612, 552], ⟨areaIndex (0, 4, 9), true, ((mkRat (3463) 8000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [44, 629, 648], ⟨areaIndex (1, 3, 8), true, ((mkRat (9651) 25000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 44, 649], ⟨areaIndex (3, 4, 8), true, ((mkRat (353179) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [601, 41, 656], ⟨areaIndex (3, 6, 7), true, ((mkRat (295451) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [45, 646, 653], ⟨areaIndex (4, 5, 8), true, ((mkRat (408599) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [45, 657, 655], ⟨areaIndex (4, 5, 9), true, ((mkRat (353157) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 17, 8, 661, 616], ⟨areaIndex (0, 4, 5), true, ((mkRat (100727) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [642, 18, 27, 658, 24, 11, 54], ⟨areaIndex (2, 3, 6), true, ((mkRat (1353) 8000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [621, 18, 45, 11, 592, 651, 59], ⟨areaIndex (3, 5, 6), true, ((mkRat (31159) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [644, 611, 659, 27, 10, 28, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (90989) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 45, 25, 16, 1, 669, 56], ⟨areaIndex (1, 5, 6), true, ((mkRat (95429) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 51, 662, 20, 638, 601, 58], ⟨areaIndex (1, 7, 9), true, ((mkRat (154937) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [7, 51, 663, 20, 660, 601, 58], ⟨areaIndex (4, 7, 9), true, ((mkRat (170023) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [669, 8, 16], ⟨areaIndex (0, 3, 6), true, ((mkRat (68359) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [668, 24, 27], ⟨areaIndex (1, 2, 3), true, ((mkRat (2841) 8000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [669, 27, 671], ⟨areaIndex (1, 3, 5), true, ((mkRat (10757) 31250))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 7)), [671, 670, 654], ⟨areaIndex (1, 5, 7), true, ((mkRat (434757) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [592, 669, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (80827) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [39, 601, 673], ⟨areaIndex (3, 4, 7), true, ((mkRat (363393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [53, 27, 674, 611, 660, 30, 663], ⟨areaIndex (4, 6, 8), true, ((mkRat (185569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [56, 678, 667, 8, 10, 679], ⟨areaIndex (3, 5, 7), true, ((mkRat (317649) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 639 (0, 2, 7) true, [((mkRat (-381031) 1000000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 10 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 0 (0, 1, 3) false, [((mkRat (-347) 500), []), (1, [0])]⟩,
    ⟨.endpoint 660 (0, 4, 8) false, [((mkRat (-448327) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 675 (1, 2, 3) true, [((mkRat (-2841) 8000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 42 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 48 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 30 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 23 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 681 (3, 5, 7) false, [((mkRat (-317649) 1000000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 665 (4, 5, 8) true, [((mkRat (-408599) 1000000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 664 (3, 6, 7) false, [((mkRat (-295451) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 680 (4, 6, 8) true, [((mkRat (-185569) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 673 (4, 7, 9) false, [((mkRat (-170023) 1000000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 44 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 45 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 8 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 568 (0, 5, 7) true, [((mkRat (-119283) 1000000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 18 (0, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 27 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 674 (0, 3, 6) true, [((mkRat (-68359) 200000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 640 (0, 3, 9) true, [((mkRat (-13169) 40000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 677 (1, 5, 7) true, [((mkRat (-434757) 1000000), []), (-1, [0, 4]), (1, [0, 8]), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 672 (1, 7, 9) false, [((mkRat (-154937) 1000000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 676 (1, 3, 5) false, [((mkRat (-10757) 31250), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 666 (4, 5, 9) true, [((mkRat (-353157) 1000000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.top .deficits, [((mkRat (-2029) 250), []), (2, [2]), (3, [2, 3]), (-5, [2, 8]), (2, [3]), (-5, [3, 11]), (5, [8]), (5, [11])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.endpoint 5 (0, 2, 6) true, [((mkRat (-279) 1000), []), (1, [1, 7])]⟩],
    [⟨0, 2, true, ((mkRat (103277) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (108207) 250000))⟩,
    ⟨2, 2, false, ((mkRat (26213) 100000))⟩,
    ⟨2, 9, true, ((mkRat (767411) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (347) 500))⟩,
    ⟨4, 10, true, ((mkRat (134971) 250000))⟩,
    ⟨5, 3, true, ((mkRat (103277) 1000000))⟩,
    ⟨6, 1, false, ((mkRat (854323) 1000000))⟩,
    ⟨7, 10, false, ((mkRat (880317) 1000000))⟩,
    ⟨8, 9, false, ((mkRat (220079) 250000))⟩,
    ⟨9, 0, false, ((mkRat (900337) 1000000))⟩,
    ⟨10, 4, false, ((mkRat (640397) 1000000))⟩,
    ⟨10, 5, false, ((mkRat (13761) 25000))⟩,
    ⟨11, 4, false, ((mkRat (295603) 500000))⟩,
    ⟨12, 5, false, ((mkRat (5927) 12500))⟩,
    ⟨12, 10, true, ((mkRat (282901) 500000))⟩,
    ⟨13, 6, false, ((mkRat (309887) 500000))⟩,
    ⟨14, 7, false, ((mkRat (152237) 200000))⟩,
    ⟨15, 13, false, ((mkRat (380139) 500000))⟩,
    ⟨16, 12, false, ((mkRat (172511) 200000))⟩,
    ⟨17, 6, true, ((mkRat (121231) 500000))⟩,
    ⟨18, 5, true, ((mkRat (116621) 1000000))⟩,
    ⟨19, 4, true, ((mkRat (229667) 1000000))⟩,
    ⟨20, 7, true, ((mkRat (174977) 500000))⟩,
    ⟨21, 7, false, ((mkRat (652597) 1000000))⟩,
    ⟨22, 7, true, ((mkRat (73367) 200000))⟩,
    ⟨23, 13, true, ((mkRat (378671) 1000000))⟩,
    ⟨24, 5, false, ((mkRat (230491) 500000))⟩,
    ⟨25, 13, false, ((mkRat (147163) 200000))⟩,
    ⟨26, 5, false, ((mkRat (204769) 500000))⟩,
    ⟨27, 12, true, ((mkRat (108171) 200000))⟩,
    ⟨28, 3, false, ((mkRat (395573) 1000000))⟩,
    ⟨29, 11, true, ((mkRat (177419) 200000))⟩,
    ⟨30, 8, true, ((mkRat (88859) 125000))⟩,
    ⟨0, 2, true, ((mkRat (54429) 500000))⟩,
    ⟨2, 2, false, ((mkRat (16381) 62500))⟩,
    ⟨2, 9, true, ((mkRat (96423) 125000))⟩,
    ⟨5, 3, true, ((mkRat (51647) 500000))⟩,
    ⟨6, 1, false, ((mkRat (427121) 500000))⟩,
    ⟨7, 10, false, ((mkRat (17589) 20000))⟩,
    ⟨8, 9, false, ((mkRat (880179) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (112513) 125000))⟩,
    ⟨11, 4, false, ((mkRat (36761) 62500))⟩,
    ⟨12, 10, true, ((mkRat (282917) 500000))⟩,
    ⟨13, 6, false, ((mkRat (123391) 200000))⟩,
    ⟨16, 12, false, ((mkRat (859141) 1000000))⟩,
    ⟨17, 6, true, ((mkRat (258269) 1000000))⟩,
    ⟨18, 5, true, ((mkRat (118001) 1000000))⟩,
    ⟨19, 4, true, ((mkRat (28853) 125000))⟩,
    ⟨20, 6, false, ((mkRat (542137) 1000000))⟩,
    ⟨21, 7, false, ((mkRat (642327) 1000000))⟩,
    ⟨22, 7, true, ((mkRat (369909) 1000000))⟩,
    ⟨23, 13, true, ((mkRat (388101) 1000000))⟩,
    ⟨25, 13, false, ((mkRat (734391) 1000000))⟩,
    ⟨26, 5, false, ((mkRat (408613) 1000000))⟩,
    ⟨27, 12, true, ((mkRat (67763) 125000))⟩,
    ⟨28, 3, false, ((mkRat (97947) 250000))⟩,
    ⟨31, 10, false, ((mkRat (219857) 250000))⟩,
    ⟨29, 11, true, ((mkRat (111401) 125000))⟩,
    ⟨30, 8, true, ((mkRat (712441) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (27217) 250000))⟩,
    ⟨1, 1, true, ((mkRat (432901) 1000000))⟩,
    ⟨2, 2, false, ((mkRat (130663) 500000))⟩,
    ⟨2, 9, true, ((mkRat (385781) 500000))⟩,
    ⟨5, 3, true, ((mkRat (103321) 1000000))⟩,
    ⟨6, 1, false, ((mkRat (853159) 1000000))⟩,
    ⟨9, 0, false, ((mkRat (448347) 500000))⟩,
    ⟨12, 10, true, ((mkRat (113317) 200000))⟩,
    ⟨32, 1, true, ((mkRat (217179) 500000))⟩,
    ⟨16, 12, false, ((mkRat (428929) 500000))⟩,
    ⟨17, 6, true, ((mkRat (260469) 1000000))⟩,
    ⟨18, 5, true, ((mkRat (118129) 1000000))⟩,
    ⟨19, 4, true, ((mkRat (115569) 500000))⟩,
    ⟨20, 6, false, ((mkRat (132371) 250000))⟩,
    ⟨21, 7, false, ((mkRat (638201) 1000000))⟩,
    ⟨22, 7, true, ((mkRat (370151) 1000000))⟩,
    ⟨23, 13, true, ((mkRat (194121) 500000))⟩,
    ⟨25, 13, false, ((mkRat (146561) 200000))⟩,
    ⟨26, 5, false, ((mkRat (405613) 1000000))⟩,
    ⟨27, 12, true, ((mkRat (542511) 1000000))⟩,
    ⟨29, 11, true, ((mkRat (89139) 100000))⟩,
    ⟨30, 8, true, ((mkRat (35623) 50000))⟩],
    [((mkRat (347) 500), (mkRat (448347) 500000)), ((mkRat (217179) 500000), (mkRat (853159) 1000000)), ((mkRat (27217) 250000), (mkRat (130663) 500000)), ((mkRat (103321) 1000000), (mkRat (97947) 250000)), ((mkRat (115569) 500000), (mkRat (36761) 62500)), ((mkRat (118129) 1000000), (mkRat (405613) 1000000)), ((mkRat (260469) 1000000), (mkRat (132371) 250000)), ((mkRat (370151) 1000000), (mkRat (638201) 1000000)), ((mkRat (35623) 50000), 1), ((mkRat (385781) 500000), (mkRat (880179) 1000000)), ((mkRat (113317) 200000), (mkRat (219857) 250000)), ((mkRat (89139) 100000), 1), ((mkRat (542511) 1000000), (mkRat (428929) 500000)), ((mkRat (194121) 500000), (mkRat (146561) 200000))]⟩⟩

def bittt_node_rpmpmmpppmmmmmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-28972883027) 125000000000)),
    .box (0, 3, 9) true ((mkRat (-41015350073) 250000000000)),
    .box (0, 4, 5) false ((mkRat (-18055923489) 250000000000)),
    .box (0, 4, 6) false ((mkRat (-2607376653) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-12770339733) 50000000000)),
    .box (1, 2, 9) true ((mkRat (-26337979383) 500000000000)),
    .box (1, 3, 5) false ((mkRat (108932811) 1953125000)),
    .box (1, 5, 7) true ((mkRat (-27923965947) 125000000000)),
    .box (1, 5, 8) true ((mkRat (-41804015643) 200000000000)),
    .box (1, 5, 9) true ((mkRat (32642419161) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (-29978526059) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-3321154093) 40000000000)),
    .box (1, 7, 9) false ((mkRat (-1636619091) 500000000000)),
    .box (1, 8, 9) false ((mkRat (-291840171) 4000000000)),
    .box (2, 6, 7) false ((mkRat (-2401478231) 125000000000)),
    .box (2, 6, 8) false ((mkRat (46182043723) 1000000000000)),
    .box (2, 6, 9) false ((mkRat (36295817449) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-100904534913) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-193647605953) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (20704655129) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-133111914899) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-3643519653) 25000000000)),
    .box (4, 5, 9) true ((mkRat (111140933) 3125000000)),
    .box (4, 6, 7) true ((mkRat (-528523813) 6250000000)),
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (684426256197) 1000000000000)),
    .capacity ⟨(7, 8, 9), [], 6, ((6, 8, 9), false)⟩ true ((mkRat (135322254991) 500000000000))],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (40102443) 250000000))),
    (.floor (0, 1, 6) false, ((mkRat (90382743) 500000000))),
    (.floor (0, 1, 7) false, ((mkRat (12361181) 25000000))),
    (.floor (0, 1, 9) false, ((mkRat (188251317) 500000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 8) true, ((mkRat (19359118881) 50000000000))),
    (.floor (0, 3, 4) true, ((mkRat (112201951139) 125000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (91904107487) 250000000000))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (132034228799) 250000000000))),
    (.cost (1, 2, 9) true [6], ((mkRat (279) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (21119107141) 125000000000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 8) true, ((mkRat (8867149457) 25000000000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (382511278173) 500000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (448347) 500000))),
    (.cap (0, 1, 8) false .box, ((mkRat (98572226379) 125000000000))),
    (.cap (0, 2, 6) true .box, ((mkRat (544486926959) 1000000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247187912343) 250000000000))),
    (.cap (0, 3, 6) true .box, ((mkRat (152461065227) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (10032686309) 12500000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (46915851211) 50000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (78732869381) 100000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (408872224159) 500000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (438357127343) 500000000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (39481706951) 62500000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (771311) 1000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (696340111751) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (691618376169) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (172903445781) 250000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [24, 7, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (346409) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [62, 45, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (123323) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [10, 5, 0, 19, 73], ⟨areaIndex (0, 1, 5), true, ((mkRat (10091) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 19, 10, 17, 73], ⟨areaIndex (0, 4, 5), true, ((mkRat (177461) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [12, 19, 10, 21, 73], ⟨areaIndex (0, 5, 7), true, ((mkRat (59349) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [13, 19, 10, 22, 73], ⟨areaIndex (0, 5, 8), true, ((mkRat (59349) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [28, 10, 29, 9, 57], ⟨areaIndex (3, 4, 5), true, ((mkRat (296809) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [28, 11, 30, 9, 57], ⟨areaIndex (3, 4, 6), true, ((mkRat (2276) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [41, 0, 28, 14, 60], ⟨areaIndex (1, 3, 9), true, ((mkRat (2259) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [40, 12, 44, 9, 63], ⟨areaIndex (3, 4, 7), true, ((mkRat (7383) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [44, 14, 46, 12, 63], ⟨areaIndex (3, 7, 9), true, ((mkRat (96437) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [79, 75, 47, 9, 69], ⟨areaIndex (0, 4, 6), true, ((mkRat (157003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [44, 4, 36, 12, 68], ⟨areaIndex (0, 7, 8), true, ((mkRat (28659) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [23, 20, 30, 8, 25, 13, 58], ⟨areaIndex (2, 3, 6), true, ((mkRat (160411) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [78, 20, 47, 13, 79, 77, 64], ⟨areaIndex (3, 5, 6), true, ((mkRat (27799) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 9), [10, 27, 19, 23, 14, 24, 56], ⟨areaIndex (3, 5, 9), true, ((mkRat (101749) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 7 8), [54, 72, 84, 25, 20, 26, 66], ⟨areaIndex (0, 6, 7), true, ((mkRat (10797) 100000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 8), [47, 31, 51, 28, 48, 30, 67], ⟨areaIndex (4, 6, 8), true, ((mkRat (29541) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [81, 3, 15, 30, 12, 32, 60], ⟨areaIndex (1, 6, 7), true, ((mkRat (38461) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [40, 3, 16, 30, 13, 32, 60], ⟨areaIndex (1, 6, 8), true, ((mkRat (5701) 40000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [42, 7, 20, 37, 13, 39, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (81281) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [84, 41, 55, 9, 21, 40, 70], ⟨areaIndex (0, 8, 9), true, ((mkRat (44371) 250000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 3 6), [30, 15, 11, 33, 3, 81, 57], ⟨areaIndex (4, 6, 7), true, ((mkRat (126597) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [82, 16, 21, 40, 14, 50, 62], ⟨areaIndex (4, 8, 9), true, ((mkRat (49089) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 47, 28, 18, 1, 86, 60], ⟨areaIndex (1, 5, 6), true, ((mkRat (94241) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 3 7 8), [12, 51, 44, 18, 84, 86, 63], ⟨areaIndex (5, 6, 7), true, ((mkRat (99229) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 55, 40, 21, 16, 82, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (145293) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [91, 3, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (41629) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [41, 9, 73], ⟨areaIndex (0, 4, 9), true, ((mkRat (187) 500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [86, 10, 18], ⟨areaIndex (0, 3, 6), true, ((mkRat (64999) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [87, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (287749) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [82, 62, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (306589) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [94, 83, 88], ⟨areaIndex (0, 4, 7), true, ((mkRat (39157) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [89, 83, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (368167) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [85, 25, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (346411) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [86, 30, 96], ⟨areaIndex (1, 3, 5), true, ((mkRat (81559) 250000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 7)), [96, 90, 97], ⟨areaIndex (1, 5, 7), true, ((mkRat (173657) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [96, 35, 52], ⟨areaIndex (1, 5, 9), true, ((mkRat (280241) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [79, 86, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (377659) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 82, 98], ⟨areaIndex (3, 4, 7), true, ((mkRat (33473) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 46, 95], ⟨areaIndex (3, 4, 8), true, ((mkRat (142089) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 7, 8, false⟩, [57, 107, 10, 74, 84, 36, 44], ⟨areaIndex (5, 7, 8), true, ((mkRat (55649) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [57, 30, 101, 3, 9, 28], ⟨areaIndex (3, 4, 6), true, ((mkRat (15433) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [57, 30, 101, 3, 104, 33, 111], ⟨areaIndex (4, 6, 7), true, ((mkRat (21587) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [57, 30, 101, 3, 105, 34, 112], ⟨areaIndex (4, 6, 8), true, ((mkRat (80039) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 7, false⟩, [58, 91, 20, 3, 76, 108, 113], ⟨areaIndex (5, 6, 7), true, ((mkRat (140469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 9, false⟩, [58, 91, 20, 3, 19, 109, 53], ⟨areaIndex (5, 6, 9), true, ((mkRat (57541) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [59, 39, 18, 7, 102, 38, 43], ⟨areaIndex (3, 5, 9), true, ((mkRat (126263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [60, 110, 75, 10, 12, 111], ⟨areaIndex (3, 5, 7), true, ((mkRat (296561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [60, 114, 83, 101, 84, 44, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (2017) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [62, 120, 76, 10, 63, 44], ⟨areaIndex (3, 5, 8), false, ((mkRat (680051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [62, 82, 21, 102, 99, 31, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (81083) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [62, 82, 21, 102, 105, 112, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (74107) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [62, 82, 21, 102, 20, 42, 121], ⟨areaIndex (6, 8, 9), true, ((mkRat (58683) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [63, 46, 93, 102, 1, 28, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (53683) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [63, 46, 93, 102, 12, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (12163) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [103, 119, 19, 10, 0, 5], ⟨areaIndex (0, 1, 5), true, ((mkRat (162361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [103, 119, 19, 10, 9, 100], ⟨areaIndex (0, 4, 5), true, ((mkRat (6027) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [103, 119, 19, 10, 13, 93], ⟨areaIndex (0, 5, 8), true, ((mkRat (8261) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 3, false⟩, [103, 119, 19, 10, 57, 80], ⟨areaIndex (1, 3, 5), false, ((mkRat (303781) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [103, 119, 19, 10, 60, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (674721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [131, 86, 96, 30, 126, 41, 49], ⟨areaIndex (4, 6, 9), true, ((mkRat (124757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [132, 47, 86, 114, 0, 1, 128], ⟨areaIndex (0, 1, 6), true, ((mkRat (191703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [132, 47, 86, 114, 9, 129], ⟨areaIndex (0, 4, 6), true, ((mkRat (41959) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [70, 98, 127, 41, 30, 32, 90], ⟨areaIndex (1, 6, 9), true, ((mkRat (101181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [122, 53, 46, 119, 101, 18, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (62363) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [136, 134, 137], ⟨areaIndex (0, 1, 9), true, ((mkRat (41761) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [92, 7, 130], ⟨areaIndex (0, 2, 8), true, ((mkRat (193869) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [62, 127, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (612311) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [119, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (312263) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [115, 135, 88], ⟨areaIndex (0, 4, 7), true, ((mkRat (224251) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [116, 135, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (210457) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [133, 135, 137], ⟨areaIndex (0, 4, 9), true, ((mkRat (417319) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [114, 86, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (15453) 40000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 46, 124], ⟨areaIndex (3, 4, 8), true, ((mkRat (167107) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [46, 43, 125], ⟨areaIndex (3, 6, 8), true, ((mkRat (151683) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [47, 115, 117], ⟨areaIndex (4, 5, 7), true, ((mkRat (81233) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [47, 133, 118], ⟨areaIndex (4, 5, 9), true, ((mkRat (332839) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 19, 10, 144, 140], ⟨areaIndex (0, 4, 5), true, ((mkRat (199717) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [12, 19, 10, 21, 140], ⟨areaIndex (0, 5, 7), true, ((mkRat (29883) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [13, 19, 10, 93, 140], ⟨areaIndex (0, 5, 8), true, ((mkRat (33091) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [12, 20, 101, 84, 63], ⟨areaIndex (0, 6, 7), true, ((mkRat (7401) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [41, 0, 28, 141, 60], ⟨areaIndex (1, 3, 9), true, ((mkRat (59317) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [41, 10, 145, 141, 60], ⟨areaIndex (3, 5, 9), true, ((mkRat (65377) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [146, 12, 44, 9, 63], ⟨areaIndex (3, 4, 7), true, ((mkRat (336157) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [44, 141, 46, 12, 63], ⟨areaIndex (3, 7, 9), true, ((mkRat (49867) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [114, 150, 47, 9, 132], ⟨areaIndex (0, 4, 6), true, ((mkRat (42351) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [44, 142, 50, 12, 70], ⟨areaIndex (0, 7, 8), true, ((mkRat (153629) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [106, 20, 30, 139, 25, 13, 58], ⟨areaIndex (2, 3, 6), true, ((mkRat (168427) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [145, 20, 47, 13, 114, 152, 64], ⟨areaIndex (3, 5, 6), true, ((mkRat (76777) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [156, 134, 142, 30, 12, 32, 60], ⟨areaIndex (1, 6, 7), true, ((mkRat (43159) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [146, 134, 143, 30, 13, 32, 60], ⟨areaIndex (1, 6, 8), true, ((mkRat (33933) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [147, 7, 20, 37, 13, 39, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (83139) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [159, 41, 55, 9, 21, 146, 70], ⟨areaIndex (0, 8, 9), true, ((mkRat (93149) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 47, 28, 18, 1, 161, 60], ⟨areaIndex (1, 5, 6), true, ((mkRat (9561) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 55, 146, 21, 143, 157, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (16683) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [163, 134, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (14199) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [161, 10, 18], ⟨areaIndex (0, 3, 6), true, ((mkRat (169777) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [155, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (158377) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [157, 62, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (609881) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [115, 158, 153], ⟨areaIndex (0, 4, 7), true, ((mkRat (115129) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [116, 158, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (211241) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [133, 158, 137], ⟨areaIndex (0, 4, 9), true, ((mkRat (418887) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [160, 25, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (354427) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [46, 154, 123], ⟨areaIndex (1, 3, 8), true, ((mkRat (1869) 5000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [114, 161, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (100221) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 157, 167], ⟨areaIndex (3, 4, 7), true, ((mkRat (89891) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [57, 30, 169, 134, 9, 28], ⟨areaIndex (3, 4, 6), true, ((mkRat (157073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [57, 30, 169, 134, 172, 33, 178], ⟨areaIndex (4, 6, 7), true, ((mkRat (37621) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [57, 30, 169, 134, 173, 34, 146], ⟨areaIndex (4, 6, 8), true, ((mkRat (8937) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [60, 177, 150, 10, 60], ⟨areaIndex (0, 4, 5), false, ((mkRat (123717) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [60, 177, 150, 10, 12, 178], ⟨areaIndex (3, 5, 7), true, ((mkRat (157599) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 9, false⟩, [60, 177, 150, 10, 170, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (137173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [60, 177, 150, 10, 159, 44, 50], ⟨areaIndex (5, 7, 8), true, ((mkRat (117581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [60, 179, 158, 169, 159, 44, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (102631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [62, 183, 151, 10, 63, 44], ⟨areaIndex (3, 5, 8), false, ((mkRat (169769) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [62, 157, 21, 170, 168, 176, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (4261) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [62, 157, 21, 170, 173, 146, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (161891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [62, 157, 21, 170, 20, 147, 186], ⟨areaIndex (6, 8, 9), true, ((mkRat (15147) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [63, 46, 165, 170, 1, 28, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (1351) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [63, 46, 165, 170, 12, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (100179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [171, 184, 19, 10, 0, 138], ⟨areaIndex (0, 1, 5), true, ((mkRat (42377) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [171, 184, 19, 10, 9, 174], ⟨areaIndex (0, 4, 5), true, ((mkRat (200751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [171, 184, 19, 10, 12, 21], ⟨areaIndex (0, 5, 7), true, ((mkRat (15001) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [171, 184, 19, 10, 13, 165], ⟨areaIndex (0, 5, 8), true, ((mkRat (26847) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 3, false⟩, [171, 184, 19, 10, 57, 154], ⟨areaIndex (1, 3, 5), false, ((mkRat (605133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [171, 184, 19, 10, 60, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (10516) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [64, 181, 20, 158, 195, 148, 185], ⟨areaIndex (5, 6, 7), true, ((mkRat (152219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [64, 181, 20, 158, 19, 149, 53], ⟨areaIndex (5, 6, 9), true, ((mkRat (12133) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [197, 161, 166, 30, 191, 41, 149], ⟨areaIndex (4, 6, 9), true, ((mkRat (66843) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [198, 47, 161, 179, 0, 1, 193], ⟨areaIndex (0, 1, 6), true, ((mkRat (193903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [198, 47, 161, 179, 9, 194], ⟨areaIndex (0, 4, 6), true, ((mkRat (85443) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [198, 47, 161, 179, 71, 187], ⟨areaIndex (3, 6, 8), false, ((mkRat (593119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [70, 167, 192, 41, 30, 32, 162], ⟨areaIndex (1, 6, 9), true, ((mkRat (25927) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [187, 53, 46, 184, 169, 18, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (25353) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [204, 190, 46, 43, 28, 32, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (108517) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [57, 30, 202], ⟨areaIndex (0, 3, 6), false, ((mkRat (609791) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [205, 202, 206], ⟨areaIndex (0, 1, 9), true, ((mkRat (53047) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [164, 7, 196], ⟨areaIndex (0, 2, 8), true, ((mkRat (393513) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [62, 192, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (152359) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [184, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (323173) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [180, 203, 153], ⟨areaIndex (0, 4, 7), true, ((mkRat (477407) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [181, 203, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (221313) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [201, 203, 206], ⟨areaIndex (0, 4, 9), true, ((mkRat (431337) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [179, 161, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (403627) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [41, 192, 167], ⟨areaIndex (3, 4, 7), true, ((mkRat (360009) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 46, 189], ⟨areaIndex (3, 4, 8), true, ((mkRat (347891) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [46, 43, 190], ⟨areaIndex (3, 6, 8), true, ((mkRat (38397) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [47, 180, 199], ⟨areaIndex (4, 5, 7), true, ((mkRat (108331) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [47, 201, 200], ⟨areaIndex (4, 5, 9), true, ((mkRat (21751) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 19, 10, 215, 211], ⟨areaIndex (0, 4, 5), true, ((mkRat (101399) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [12, 19, 10, 21, 211], ⟨areaIndex (0, 5, 7), true, ((mkRat (3753) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [13, 19, 10, 165, 211], ⟨areaIndex (0, 5, 8), true, ((mkRat (134333) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [12, 20, 169, 159, 63], ⟨areaIndex (0, 6, 7), true, ((mkRat (124379) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [41, 0, 28, 212, 60], ⟨areaIndex (1, 3, 9), true, ((mkRat (60249) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [44, 212, 46, 12, 63], ⟨areaIndex (3, 7, 9), true, ((mkRat (20163) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [179, 222, 47, 9, 198], ⟨areaIndex (0, 4, 6), true, ((mkRat (42841) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 9⟩), [216, 19, 221, 10, 182], ⟨areaIndex (3, 5, 9), true, ((mkRat (28251) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [44, 213, 50, 12, 70], ⟨areaIndex (0, 7, 8), true, ((mkRat (31503) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [175, 20, 30, 210, 25, 13, 58], ⟨areaIndex (2, 3, 6), true, ((mkRat (170053) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [216, 20, 47, 13, 179, 224, 64], ⟨areaIndex (3, 5, 6), true, ((mkRat (39113) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [217, 202, 213, 30, 12, 32, 60], ⟨areaIndex (1, 6, 7), true, ((mkRat (180781) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [218, 202, 214, 30, 13, 32, 60], ⟨areaIndex (1, 6, 8), true, ((mkRat (175133) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [219, 7, 20, 37, 13, 39, 208], ⟨areaIndex (2, 5, 8), true, ((mkRat (83437) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [230, 41, 55, 9, 21, 218, 70], ⟨areaIndex (0, 8, 9), true, ((mkRat (9433) 50000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 47, 28, 18, 1, 232, 60], ⟨areaIndex (1, 5, 6), true, ((mkRat (95883) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 55, 218, 21, 214, 227, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (171003) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [234, 202, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (115509) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [232, 10, 18], ⟨areaIndex (0, 3, 6), true, ((mkRat (85613) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [229, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (65451) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [227, 62, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (761) 1250))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [180, 228, 225], ⟨areaIndex (0, 4, 7), true, ((mkRat (60481) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [181, 228, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (13847) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [201, 228, 206], ⟨areaIndex (0, 4, 9), true, ((mkRat (86363) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [231, 25, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (356053) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [46, 226, 188], ⟨areaIndex (1, 3, 8), true, ((mkRat (191969) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [179, 232, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (16261) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 227, 238], ⟨areaIndex (3, 4, 7), true, ((mkRat (182409) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [57, 30, 240, 202, 9, 28], ⟨areaIndex (3, 4, 6), true, ((mkRat (157619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [57, 30, 240, 202, 243, 33, 249], ⟨areaIndex (4, 6, 7), true, ((mkRat (38463) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [57, 30, 240, 202, 244, 34, 218], ⟨areaIndex (4, 6, 8), true, ((mkRat (46107) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [57, 30, 240, 202, 245, 207, 41], ⟨areaIndex (4, 6, 9), true, ((mkRat (26813) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [60, 248, 222, 10, 60], ⟨areaIndex (0, 4, 5), false, ((mkRat (489227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [60, 248, 222, 10, 12, 249], ⟨areaIndex (3, 5, 7), true, ((mkRat (319651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 9, false⟩, [60, 248, 222, 10, 241, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (71649) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [60, 248, 222, 10, 230, 44, 50], ⟨areaIndex (5, 7, 8), true, ((mkRat (4781) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [60, 250, 228, 240, 230, 44, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (25821) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [62, 255, 223, 10, 63, 44], ⟨areaIndex (3, 5, 8), false, ((mkRat (42401) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [62, 227, 21, 241, 239, 247, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (34613) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [62, 227, 21, 241, 244, 218, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (16651) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [62, 227, 21, 241, 20, 219, 258], ⟨areaIndex (6, 8, 9), true, ((mkRat (12201) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [63, 46, 236, 241, 12, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (5061) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [242, 256, 19, 10, 0, 209], ⟨areaIndex (0, 1, 5), true, ((mkRat (85421) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [242, 256, 19, 10, 9, 245], ⟨areaIndex (0, 4, 5), true, ((mkRat (203083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [242, 256, 19, 10, 12, 21], ⟨areaIndex (0, 5, 7), true, ((mkRat (120221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [242, 256, 19, 10, 13, 236], ⟨areaIndex (0, 5, 8), true, ((mkRat (67417) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 3, false⟩, [242, 256, 19, 10, 57, 226], ⟨areaIndex (1, 3, 5), false, ((mkRat (60433) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [242, 256, 19, 10, 60, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (672463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [64, 252, 20, 228, 266, 220, 257], ⟨areaIndex (5, 6, 7), true, ((mkRat (78377) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [64, 252, 20, 228, 19, 221, 53], ⟨areaIndex (5, 6, 9), true, ((mkRat (61561) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [65, 253, 206, 228, 230, 50, 55], ⟨areaIndex (6, 7, 8), true, ((mkRat (12947) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [268, 232, 237, 30, 207, 41, 221], ⟨areaIndex (4, 6, 9), true, ((mkRat (136261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [269, 47, 232, 250, 0, 1, 264], ⟨areaIndex (0, 1, 6), true, ((mkRat (97181) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [269, 47, 232, 250, 9, 265], ⟨areaIndex (0, 4, 6), true, ((mkRat (85869) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [269, 47, 232, 250, 71, 259], ⟨areaIndex (3, 6, 8), false, ((mkRat (74109) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [70, 238, 263, 41, 30, 32, 233], ⟨areaIndex (1, 6, 9), true, ((mkRat (104803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [259, 53, 46, 256, 240, 18, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (25439) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [276, 262, 46, 43, 28, 32, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (10863) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [57, 30, 274], ⟨areaIndex (0, 3, 6), false, ((mkRat (152333) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [277, 274, 278], ⟨areaIndex (0, 1, 9), true, ((mkRat (10659) 25000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [235, 7, 267], ⟨areaIndex (0, 2, 8), true, ((mkRat (98677) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [62, 10, 266], ⟨areaIndex (3, 5, 7), false, ((mkRat (294697) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [62, 263, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (121679) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [256, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (164649) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [251, 275, 225], ⟨areaIndex (0, 4, 7), true, ((mkRat (30527) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [252, 275, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (224583) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [273, 275, 278], ⟨areaIndex (0, 4, 9), true, ((mkRat (217597) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [250, 232, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (407071) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [41, 263, 238], ⟨areaIndex (3, 4, 7), true, ((mkRat (365223) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 46, 261], ⟨areaIndex (3, 4, 8), true, ((mkRat (35251) 100000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [46, 43, 262], ⟨areaIndex (3, 6, 8), true, ((mkRat (30801) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [47, 251, 270], ⟨areaIndex (4, 5, 7), true, ((mkRat (442069) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [47, 273, 271], ⟨areaIndex (4, 5, 9), true, ((mkRat (352383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 19, 10, 288, 284], ⟨areaIndex (0, 4, 5), true, ((mkRat (101867) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [12, 19, 10, 21, 284], ⟨areaIndex (0, 5, 7), true, ((mkRat (120301) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [13, 19, 10, 236, 284], ⟨areaIndex (0, 5, 8), true, ((mkRat (33731) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [12, 20, 240, 230, 63], ⟨areaIndex (0, 6, 7), true, ((mkRat (1973) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [41, 0, 28, 285, 60], ⟨areaIndex (1, 3, 9), true, ((mkRat (24309) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [44, 285, 46, 12, 63], ⟨areaIndex (3, 7, 9), true, ((mkRat (50711) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 9⟩), [289, 19, 294, 10, 254], ⟨areaIndex (3, 5, 9), true, ((mkRat (144369) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [44, 286, 50, 12, 70], ⟨areaIndex (0, 7, 8), true, ((mkRat (79499) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [246, 20, 30, 282, 25, 13, 58], ⟨areaIndex (2, 3, 6), true, ((mkRat (85193) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [289, 20, 47, 13, 250, 297, 64], ⟨areaIndex (3, 5, 6), true, ((mkRat (15707) 100000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [290, 274, 286, 30, 12, 32, 60], ⟨areaIndex (1, 6, 7), true, ((mkRat (18301) 100000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [291, 274, 287, 30, 13, 32, 60], ⟨areaIndex (1, 6, 8), true, ((mkRat (176817) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [292, 7, 20, 37, 13, 39, 280], ⟨areaIndex (2, 5, 8), true, ((mkRat (167127) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [302, 41, 55, 9, 21, 291, 70], ⟨areaIndex (0, 8, 9), true, ((mkRat (4737) 25000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 7), [10, 251, 296, 250, 12, 47, 283], ⟨areaIndex (0, 4, 6), true, ((mkRat (86011) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 47, 28, 18, 1, 304, 60], ⟨areaIndex (1, 5, 6), true, ((mkRat (95941) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 55, 291, 21, 287, 300, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (86227) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [306, 274, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (464179) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [304, 10, 18], ⟨areaIndex (0, 3, 6), true, ((mkRat (34307) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [301, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (330369) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [300, 62, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (608193) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [251, 309, 298], ⟨areaIndex (0, 4, 7), true, ((mkRat (490609) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [252, 309, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (8989) 20000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [273, 309, 278], ⟨areaIndex (0, 4, 9), true, ((mkRat (217739) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [303, 25, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (178193) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [46, 299, 260], ⟨areaIndex (1, 3, 8), true, ((mkRat (38761) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [250, 304, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (407689) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 300, 311], ⟨areaIndex (3, 4, 7), true, ((mkRat (91719) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [57, 30, 313, 274, 9, 28], ⟨areaIndex (3, 4, 6), true, ((mkRat (31547) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [57, 30, 313, 274, 316, 33, 322], ⟨areaIndex (4, 6, 7), true, ((mkRat (193601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [57, 30, 313, 274, 317, 34, 291], ⟨areaIndex (4, 6, 8), true, ((mkRat (93109) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [60, 321, 295, 10, 12, 322], ⟨areaIndex (3, 5, 7), true, ((mkRat (160331) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 9, false⟩, [60, 321, 295, 10, 314, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (144967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [60, 321, 295, 10, 302, 44, 50], ⟨areaIndex (5, 7, 8), true, ((mkRat (30053) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [62, 326, 296, 10, 63, 44], ⟨areaIndex (3, 5, 8), false, ((mkRat (678177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [62, 300, 21, 314, 312, 320, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (4351) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [62, 300, 21, 314, 317, 291, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (10507) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [62, 300, 21, 314, 20, 292, 272], ⟨areaIndex (6, 8, 9), true, ((mkRat (61133) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [63, 46, 308, 314, 12, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (12691) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [315, 327, 19, 10, 0, 281], ⟨areaIndex (0, 1, 5), true, ((mkRat (42829) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [315, 327, 19, 10, 9, 318], ⟨areaIndex (0, 4, 5), true, ((mkRat (40769) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [315, 327, 19, 10, 12, 21], ⟨areaIndex (0, 5, 7), true, ((mkRat (120341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [315, 327, 19, 10, 13, 308], ⟨areaIndex (0, 5, 8), true, ((mkRat (67547) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 3, false⟩, [315, 327, 19, 10, 57, 299], ⟨areaIndex (1, 3, 5), false, ((mkRat (301939) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [315, 327, 19, 10, 60, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (672147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [64, 325, 20, 309, 336, 293, 328], ⟨areaIndex (5, 6, 7), true, ((mkRat (7913) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [64, 325, 20, 309, 19, 294, 53], ⟨areaIndex (5, 6, 9), true, ((mkRat (61819) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [65, 273, 278, 309, 302, 50, 55], ⟨areaIndex (6, 7, 8), true, ((mkRat (103997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [338, 304, 310, 30, 279, 41, 294], ⟨areaIndex (4, 6, 9), true, ((mkRat (137011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [339, 47, 304, 323, 0, 1, 334], ⟨areaIndex (0, 1, 6), true, ((mkRat (97267) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [339, 47, 304, 323, 9, 335], ⟨areaIndex (0, 4, 6), true, ((mkRat (172033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [339, 47, 304, 323, 71, 329], ⟨areaIndex (3, 6, 8), false, ((mkRat (9262) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [70, 311, 333, 41, 30, 32, 305], ⟨areaIndex (1, 6, 9), true, ((mkRat (105103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [329, 53, 46, 327, 313, 18, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (31823) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [346, 332, 46, 43, 28, 32, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (54333) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [57, 30, 344], ⟨areaIndex (0, 3, 6), false, ((mkRat (15229) 25000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [347, 344, 348], ⟨areaIndex (0, 1, 9), true, ((mkRat (426929) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [307, 7, 337], ⟨areaIndex (0, 2, 8), true, ((mkRat (395221) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [62, 10, 336], ⟨areaIndex (3, 5, 7), false, ((mkRat (294637) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [62, 333, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (608087) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [327, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (330967) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [324, 345, 298], ⟨areaIndex (0, 4, 7), true, ((mkRat (245953) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [325, 345, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (451251) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [343, 345, 348], ⟨areaIndex (0, 4, 9), true, ((mkRat (27271) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [323, 304, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (81561) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [41, 333, 311], ⟨areaIndex (3, 4, 7), true, ((mkRat (183491) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 46, 331], ⟨areaIndex (3, 4, 8), true, ((mkRat (5533) 15625))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [46, 43, 332], ⟨areaIndex (3, 6, 8), true, ((mkRat (154133) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [47, 324, 340], ⟨areaIndex (4, 5, 7), true, ((mkRat (444861) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [47, 343, 341], ⟨areaIndex (4, 5, 9), true, ((mkRat (353649) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 19, 10, 358, 354], ⟨areaIndex (0, 4, 5), true, ((mkRat (51003) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [12, 19, 10, 21, 354], ⟨areaIndex (0, 5, 7), true, ((mkRat (60181) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [13, 19, 10, 308, 354], ⟨areaIndex (0, 5, 8), true, ((mkRat (67559) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [12, 20, 313, 302, 63], ⟨areaIndex (0, 6, 7), true, ((mkRat (63459) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [41, 0, 28, 355, 60], ⟨areaIndex (1, 3, 9), true, ((mkRat (12183) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [41, 10, 359, 355, 60], ⟨areaIndex (3, 5, 9), true, ((mkRat (36313) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [44, 355, 46, 12, 63], ⟨areaIndex (3, 7, 9), true, ((mkRat (25397) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [44, 356, 50, 12, 70], ⟨areaIndex (0, 7, 8), true, ((mkRat (31893) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [319, 20, 30, 352, 25, 13, 58], ⟨areaIndex (2, 3, 6), true, ((mkRat (34097) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [359, 20, 47, 13, 323, 367, 64], ⟨areaIndex (3, 5, 6), true, ((mkRat (4913) 31250))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [360, 344, 356, 30, 12, 32, 60], ⟨areaIndex (1, 6, 7), true, ((mkRat (91873) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [361, 344, 357, 30, 13, 32, 60], ⟨areaIndex (1, 6, 8), true, ((mkRat (17739) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [362, 7, 20, 37, 13, 39, 350], ⟨areaIndex (2, 5, 8), true, ((mkRat (167213) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [372, 41, 55, 9, 21, 361, 70], ⟨areaIndex (0, 8, 9), true, ((mkRat (189759) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 7), [10, 324, 366, 323, 12, 47, 353], ⟨areaIndex (0, 4, 6), true, ((mkRat (1723) 10000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 47, 28, 18, 1, 374, 60], ⟨areaIndex (1, 5, 6), true, ((mkRat (19191) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 55, 361, 21, 357, 371, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (86459) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [376, 344, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (116231) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [374, 10, 18], ⟨areaIndex (0, 3, 6), true, ((mkRat (21451) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [370, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (82813) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [371, 62, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (608027) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [324, 379, 368], ⟨areaIndex (0, 4, 7), true, ((mkRat (492819) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [325, 379, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (225759) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [373, 25, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (71297) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [46, 369, 330], ⟨areaIndex (1, 3, 8), true, ((mkRat (38887) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [323, 374, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (407951) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 371, 381], ⟨areaIndex (3, 4, 7), true, ((mkRat (183753) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [57, 30, 383, 344, 9, 28], ⟨areaIndex (3, 4, 6), true, ((mkRat (157763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [57, 30, 383, 344, 386, 33, 391], ⟨areaIndex (4, 6, 7), true, ((mkRat (194019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [57, 30, 383, 344, 387, 34, 361], ⟨areaIndex (4, 6, 8), true, ((mkRat (18683) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [60, 390, 365, 10, 12, 391], ⟨areaIndex (3, 5, 7), true, ((mkRat (64181) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 9, false⟩, [60, 390, 365, 10, 384, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (145419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [60, 390, 365, 10, 372, 44, 50], ⟨areaIndex (5, 7, 8), true, ((mkRat (60211) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [62, 395, 366, 10, 63, 44], ⟨areaIndex (3, 5, 8), false, ((mkRat (135621) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [62, 371, 21, 384, 382, 389, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (174357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [62, 371, 21, 384, 387, 361, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (168633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [62, 371, 21, 384, 20, 362, 342], ⟨areaIndex (6, 8, 9), true, ((mkRat (122481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [63, 46, 378, 384, 12, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (6351) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [385, 396, 19, 10, 0, 351], ⟨areaIndex (0, 1, 5), true, ((mkRat (3429) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [385, 396, 19, 10, 12, 21], ⟨areaIndex (0, 5, 7), true, ((mkRat (60187) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [385, 396, 19, 10, 13, 378], ⟨areaIndex (0, 5, 8), true, ((mkRat (67587) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 3, false⟩, [385, 396, 19, 10, 57, 369], ⟨areaIndex (1, 3, 5), false, ((mkRat (120751) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [385, 396, 19, 10, 60, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (672061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [64, 394, 20, 379, 404, 363, 397], ⟨areaIndex (5, 6, 7), true, ((mkRat (158713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [64, 394, 20, 379, 19, 364, 53], ⟨areaIndex (5, 6, 9), true, ((mkRat (30947) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [65, 343, 348, 379, 372, 50, 55], ⟨areaIndex (6, 7, 8), true, ((mkRat (13017) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [406, 374, 380, 30, 349, 41, 364], ⟨areaIndex (4, 6, 9), true, ((mkRat (34307) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [407, 47, 374, 392, 0, 1, 403], ⟨areaIndex (0, 1, 6), true, ((mkRat (97291) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [407, 47, 374, 392, 71, 398], ⟨areaIndex (3, 6, 8), false, ((mkRat (592737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [70, 381, 402, 41, 30, 32, 375], ⟨areaIndex (1, 6, 9), true, ((mkRat (52601) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [398, 53, 46, 396, 383, 18, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (31829) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [413, 401, 46, 43, 28, 32, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (54347) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [57, 30, 412], ⟨areaIndex (0, 3, 6), false, ((mkRat (76139) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [414, 412, 415], ⟨areaIndex (0, 1, 9), true, ((mkRat (4271) 10000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [377, 7, 405], ⟨areaIndex (0, 2, 8), true, ((mkRat (395387) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [62, 10, 404], ⟨areaIndex (3, 5, 7), false, ((mkRat (589241) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [62, 402, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (607999) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [396, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (331419) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [393, 379, 368], ⟨areaIndex (0, 4, 7), true, ((mkRat (493237) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [394, 379, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (45213) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [411, 379, 415], ⟨areaIndex (0, 4, 9), true, ((mkRat (109211) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [392, 374, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (407979) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [41, 402, 381], ⟨areaIndex (3, 4, 7), true, ((mkRat (183767) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 46, 400], ⟨areaIndex (3, 4, 8), true, ((mkRat (354633) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [46, 43, 401], ⟨areaIndex (3, 6, 8), true, ((mkRat (308481) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [47, 393, 408], ⟨areaIndex (4, 5, 7), true, ((mkRat (111433) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [47, 411, 409], ⟨areaIndex (4, 5, 9), true, ((mkRat (11063) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 19, 10, 425, 421], ⟨areaIndex (0, 4, 5), true, ((mkRat (204119) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [12, 19, 10, 21, 421], ⟨areaIndex (0, 5, 7), true, ((mkRat (6019) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [13, 19, 10, 378, 421], ⟨areaIndex (0, 5, 8), true, ((mkRat (6759) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [12, 20, 383, 372, 63], ⟨areaIndex (0, 6, 7), true, ((mkRat (127113) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [41, 0, 28, 422, 60], ⟨areaIndex (1, 3, 9), true, ((mkRat (121907) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [41, 10, 426, 422, 60], ⟨areaIndex (3, 5, 9), true, ((mkRat (145497) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [44, 422, 46, 12, 63], ⟨areaIndex (3, 7, 9), true, ((mkRat (1588) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [44, 423, 50, 12, 70], ⟨areaIndex (0, 7, 8), true, ((mkRat (39911) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [388, 20, 30, 419, 25, 13, 58], ⟨areaIndex (2, 3, 6), true, ((mkRat (170517) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [426, 20, 47, 13, 392, 434, 64], ⟨areaIndex (3, 5, 6), true, ((mkRat (157253) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [427, 412, 423, 30, 12, 32, 60], ⟨areaIndex (1, 6, 7), true, ((mkRat (91999) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [428, 412, 424, 30, 13, 32, 60], ⟨areaIndex (1, 6, 8), true, ((mkRat (22199) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [429, 7, 20, 37, 13, 39, 417], ⟨areaIndex (2, 5, 8), true, ((mkRat (167259) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [439, 41, 55, 9, 21, 428, 70], ⟨areaIndex (0, 8, 9), true, ((mkRat (189853) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 7), [10, 393, 433, 392, 12, 47, 420], ⟨areaIndex (0, 4, 6), true, ((mkRat (86193) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 47, 28, 18, 1, 441, 60], ⟨areaIndex (1, 5, 6), true, ((mkRat (47979) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 55, 428, 21, 424, 438, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (86543) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [443, 412, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (232587) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [441, 10, 18], ⟨areaIndex (0, 3, 6), true, ((mkRat (343253) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [437, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (331497) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [438, 62, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (607983) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [393, 446, 435], ⟨areaIndex (0, 4, 7), true, ((mkRat (246759) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [394, 446, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (56527) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [440, 25, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (356517) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [46, 436, 399], ⟨areaIndex (1, 3, 8), true, ((mkRat (24329) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [392, 441, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (25501) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 438, 448], ⟨areaIndex (3, 4, 7), true, ((mkRat (183859) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [57, 30, 450, 412, 9, 28], ⟨areaIndex (3, 4, 6), true, ((mkRat (15777) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [57, 30, 450, 412, 453, 33, 458], ⟨areaIndex (4, 6, 7), true, ((mkRat (194153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [57, 30, 450, 412, 454, 34, 428], ⟨areaIndex (4, 6, 8), true, ((mkRat (18703) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [60, 457, 432, 10, 12, 458], ⟨areaIndex (3, 5, 7), true, ((mkRat (320971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 9, false⟩, [60, 457, 432, 10, 451, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (72771) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [60, 457, 432, 10, 439, 44, 50], ⟨areaIndex (5, 7, 8), true, ((mkRat (120501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [62, 462, 433, 10, 63, 44], ⟨areaIndex (3, 5, 8), false, ((mkRat (169521) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [62, 438, 21, 451, 449, 456, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (34891) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [62, 438, 21, 451, 454, 428, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (168801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [62, 438, 21, 451, 20, 429, 410], ⟨areaIndex (6, 8, 9), true, ((mkRat (122567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [63, 46, 445, 451, 12, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (2541) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [452, 463, 19, 10, 0, 418], ⟨areaIndex (0, 1, 5), true, ((mkRat (5359) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [452, 463, 19, 10, 12, 21], ⟨areaIndex (0, 5, 7), true, ((mkRat (120383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [452, 463, 19, 10, 13, 445], ⟨areaIndex (0, 5, 8), true, ((mkRat (67599) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 3, false⟩, [452, 463, 19, 10, 57, 436], ⟨areaIndex (1, 3, 5), false, ((mkRat (301861) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [452, 463, 19, 10, 60, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (336019) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [64, 461, 20, 446, 471, 430, 464], ⟨areaIndex (5, 6, 7), true, ((mkRat (158839) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [64, 461, 20, 446, 19, 431, 53], ⟨areaIndex (5, 6, 9), true, ((mkRat (123831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [65, 411, 415, 446, 439, 50, 55], ⟨areaIndex (6, 7, 8), true, ((mkRat (104183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [473, 441, 447, 30, 416, 41, 431], ⟨areaIndex (4, 6, 9), true, ((mkRat (27459) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [474, 47, 441, 459, 0, 1, 470], ⟨areaIndex (0, 1, 6), true, ((mkRat (38919) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [474, 47, 441, 459, 71, 465], ⟨areaIndex (3, 6, 8), false, ((mkRat (592729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [70, 448, 469, 41, 30, 32, 442], ⟨areaIndex (1, 6, 9), true, ((mkRat (26309) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [465, 53, 46, 463, 450, 18, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (63661) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [480, 468, 46, 43, 28, 32, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (21741) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [57, 30, 479], ⟨areaIndex (0, 3, 6), false, ((mkRat (609099) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [481, 479, 482], ⟨areaIndex (0, 1, 9), true, ((mkRat (427153) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [444, 7, 472], ⟨areaIndex (0, 2, 8), true, ((mkRat (395457) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [62, 10, 471], ⟨areaIndex (3, 5, 7), false, ((mkRat (36827) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [62, 469, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (24319) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [463, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (165771) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [460, 446, 435], ⟨areaIndex (0, 4, 7), true, ((mkRat (123413) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [461, 446, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (7069) 15625))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [478, 446, 482], ⟨areaIndex (0, 4, 9), true, ((mkRat (437003) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [459, 441, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (408023) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [41, 469, 448], ⟨areaIndex (3, 4, 7), true, ((mkRat (183863) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 46, 467], ⟨areaIndex (3, 4, 8), true, ((mkRat (354801) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [46, 43, 468], ⟨areaIndex (3, 6, 8), true, ((mkRat (308567) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [47, 460, 475], ⟨areaIndex (4, 5, 7), true, ((mkRat (55749) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [47, 478, 476], ⟨areaIndex (4, 5, 9), true, ((mkRat (177063) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 19, 10, 492, 488], ⟨areaIndex (0, 4, 5), true, ((mkRat (25519) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [12, 19, 10, 21, 488], ⟨areaIndex (0, 5, 7), true, ((mkRat (1881) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [13, 19, 10, 445, 488], ⟨areaIndex (0, 5, 8), true, ((mkRat (169) 1250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [12, 20, 450, 439, 63], ⟨areaIndex (0, 6, 7), true, ((mkRat (25437) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [41, 0, 28, 489, 60], ⟨areaIndex (1, 3, 9), true, ((mkRat (15241) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [41, 10, 493, 489, 60], ⟨areaIndex (3, 5, 9), true, ((mkRat (145563) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [44, 489, 46, 12, 63], ⟨areaIndex (3, 7, 9), true, ((mkRat (20329) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [44, 490, 50, 12, 70], ⟨areaIndex (0, 7, 8), true, ((mkRat (1597) 10000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [455, 20, 30, 486, 25, 13, 58], ⟨areaIndex (2, 3, 6), true, ((mkRat (170529) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [493, 20, 47, 13, 459, 501, 64], ⟨areaIndex (3, 5, 6), true, ((mkRat (9829) 62500))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [494, 479, 490, 30, 12, 32, 60], ⟨areaIndex (1, 6, 7), true, ((mkRat (184079) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [495, 479, 491, 30, 13, 32, 60], ⟨areaIndex (1, 6, 8), true, ((mkRat (177657) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [496, 7, 20, 37, 13, 39, 484], ⟨areaIndex (2, 5, 8), true, ((mkRat (41819) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [506, 41, 55, 9, 21, 495, 70], ⟨areaIndex (0, 8, 9), true, ((mkRat (189883) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 7), [10, 460, 500, 459, 12, 47, 487], ⟨areaIndex (0, 4, 6), true, ((mkRat (43103) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 47, 28, 18, 1, 508, 60], ⟨areaIndex (1, 5, 6), true, ((mkRat (95959) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 55, 495, 21, 491, 505, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (8657) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [510, 479, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (116313) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [508, 10, 18], ⟨areaIndex (0, 3, 6), true, ((mkRat (10727) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [504, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (331563) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [505, 62, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (60797) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [460, 513, 502], ⟨areaIndex (0, 4, 7), true, ((mkRat (79) 160))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [461, 513, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (226221) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [507, 25, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (356529) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [46, 503, 466], ⟨areaIndex (1, 3, 8), true, ((mkRat (389383) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [459, 508, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (204017) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 505, 515], ⟨areaIndex (3, 4, 7), true, ((mkRat (73557) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [57, 30, 517, 479, 9, 28], ⟨areaIndex (3, 4, 6), true, ((mkRat (39443) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [57, 30, 517, 479, 520, 33, 525], ⟨areaIndex (4, 6, 7), true, ((mkRat (38839) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [57, 30, 517, 479, 521, 34, 495], ⟨areaIndex (4, 6, 8), true, ((mkRat (187093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [60, 524, 499, 10, 12, 525], ⟨areaIndex (3, 5, 7), true, ((mkRat (32099) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 9, false⟩, [60, 524, 499, 10, 518, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (5823) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [60, 524, 499, 10, 506, 44, 50], ⟨areaIndex (5, 7, 8), true, ((mkRat (4821) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [62, 529, 500, 10, 63, 44], ⟨areaIndex (3, 5, 8), false, ((mkRat (2119) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [62, 505, 21, 518, 516, 523, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (34897) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [62, 505, 21, 518, 521, 495, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (33771) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [62, 505, 21, 518, 20, 496, 477], ⟨areaIndex (6, 8, 9), true, ((mkRat (122597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [63, 46, 512, 518, 12, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (101647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [519, 530, 19, 10, 0, 485], ⟨areaIndex (0, 1, 5), true, ((mkRat (343) 2000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [519, 530, 19, 10, 12, 21], ⟨areaIndex (0, 5, 7), true, ((mkRat (24077) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [519, 530, 19, 10, 13, 512], ⟨areaIndex (0, 5, 8), true, ((mkRat (27041) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 3, false⟩, [519, 530, 19, 10, 57, 503], ⟨areaIndex (1, 3, 5), false, ((mkRat (9433) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [519, 530, 19, 10, 60, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (672031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [64, 528, 20, 513, 538, 497, 531], ⟨areaIndex (5, 6, 7), true, ((mkRat (39719) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [64, 528, 20, 513, 19, 498, 53], ⟨areaIndex (5, 6, 9), true, ((mkRat (30961) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [65, 478, 482, 513, 506, 50, 55], ⟨areaIndex (6, 7, 8), true, ((mkRat (52099) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [540, 508, 514, 30, 483, 41, 498], ⟨areaIndex (4, 6, 9), true, ((mkRat (34329) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [541, 47, 508, 526, 0, 1, 537], ⟨areaIndex (0, 1, 6), true, ((mkRat (194599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [541, 47, 508, 526, 71, 532], ⟨areaIndex (3, 6, 8), false, ((mkRat (592727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [70, 515, 536, 41, 30, 32, 509], ⟨areaIndex (1, 6, 9), true, ((mkRat (105247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [532, 53, 46, 530, 517, 18, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (31831) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [547, 535, 46, 43, 28, 32, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (108709) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [57, 30, 546], ⟨areaIndex (0, 3, 6), false, ((mkRat (121819) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [548, 546, 549], ⟨areaIndex (0, 1, 9), true, ((mkRat (42717) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [511, 7, 539], ⟨areaIndex (0, 2, 8), true, ((mkRat (395481) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [62, 10, 538], ⟨areaIndex (3, 5, 7), false, ((mkRat (58923) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [62, 536, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (18999) 31250))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [530, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (13263) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [527, 513, 502], ⟨areaIndex (0, 4, 7), true, ((mkRat (15431) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [528, 513, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (90501) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [545, 513, 549], ⟨areaIndex (0, 4, 9), true, ((mkRat (109263) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [526, 508, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (102009) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 46, 534], ⟨areaIndex (3, 4, 8), true, ((mkRat (70971) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [46, 43, 535], ⟨areaIndex (3, 6, 8), true, ((mkRat (308597) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [47, 527, 542], ⟨areaIndex (4, 5, 7), true, ((mkRat (446071) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [47, 545, 543], ⟨areaIndex (4, 5, 9), true, ((mkRat (4427) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 19, 10, 559, 555], ⟨areaIndex (0, 4, 5), true, ((mkRat (102081) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [12, 19, 10, 21, 555], ⟨areaIndex (0, 5, 7), true, ((mkRat (60193) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [13, 19, 10, 512, 555], ⟨areaIndex (0, 5, 8), true, ((mkRat (67603) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [12, 20, 517, 506, 63], ⟨areaIndex (0, 6, 7), true, ((mkRat (127207) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [41, 0, 28, 556, 60], ⟨areaIndex (1, 3, 9), true, ((mkRat (60967) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [41, 10, 560, 556, 60], ⟨areaIndex (3, 5, 9), true, ((mkRat (145581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [44, 556, 46, 12, 63], ⟨areaIndex (3, 7, 9), true, ((mkRat (6353) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [44, 557, 50, 12, 70], ⟨areaIndex (0, 7, 8), true, ((mkRat (159719) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [522, 20, 30, 553, 25, 13, 58], ⟨areaIndex (2, 3, 6), true, ((mkRat (170533) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [560, 20, 47, 13, 526, 567, 64], ⟨areaIndex (3, 5, 6), true, ((mkRat (157267) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [561, 546, 558, 30, 13, 32, 60], ⟨areaIndex (1, 6, 8), true, ((mkRat (177677) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [562, 7, 20, 37, 13, 39, 551], ⟨areaIndex (2, 5, 8), true, ((mkRat (167281) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [572, 41, 55, 9, 21, 561, 70], ⟨areaIndex (0, 8, 9), true, ((mkRat (189893) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 7), [10, 527, 566, 526, 12, 47, 554], ⟨areaIndex (0, 4, 6), true, ((mkRat (172421) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 55, 561, 21, 558, 571, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (43289) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [575, 546, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (116319) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [574, 10, 18], ⟨areaIndex (0, 3, 6), true, ((mkRat (343267) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [62, 10, 566], ⟨areaIndex (3, 5, 7), false, ((mkRat (589229) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [570, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (331581) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [571, 62, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (607967) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [527, 578, 568], ⟨areaIndex (0, 4, 7), true, ((mkRat (493823) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [528, 578, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (226257) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [573, 25, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (356533) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [46, 569, 533], ⟨areaIndex (1, 3, 8), true, ((mkRat (389419) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [526, 574, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (408039) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 571, 579], ⟨areaIndex (3, 4, 7), true, ((mkRat (91951) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [57, 30, 581, 546, 9, 28], ⟨areaIndex (3, 4, 6), true, ((mkRat (157773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [57, 30, 581, 546, 585, 33, 590], ⟨areaIndex (4, 6, 7), true, ((mkRat (6069) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [57, 30, 581, 546, 586, 34, 561], ⟨areaIndex (4, 6, 8), true, ((mkRat (93557) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [60, 589, 565, 10, 12, 590], ⟨areaIndex (3, 5, 7), true, ((mkRat (64199) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 9, false⟩, [60, 589, 565, 10, 583, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (9099) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [60, 589, 565, 10, 572, 44, 50], ⟨areaIndex (5, 7, 8), true, ((mkRat (120533) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [62, 594, 566, 10, 63, 44], ⟨areaIndex (3, 5, 8), false, ((mkRat (678077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [62, 571, 21, 583, 580, 588, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (174493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [62, 571, 21, 583, 586, 561, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (21109) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [62, 571, 21, 583, 20, 562, 544], ⟨areaIndex (6, 8, 9), true, ((mkRat (122607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [63, 46, 577, 583, 12, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (101649) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [584, 595, 19, 10, 0, 552], ⟨areaIndex (0, 1, 5), true, ((mkRat (10719) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [584, 595, 19, 10, 13, 577], ⟨areaIndex (0, 5, 8), true, ((mkRat (16901) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 3, false⟩, [584, 595, 19, 10, 57, 569], ⟨areaIndex (1, 3, 5), false, ((mkRat (60371) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [584, 595, 19, 10, 60, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (67203) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [64, 593, 20, 578, 566, 563, 596], ⟨areaIndex (5, 6, 7), true, ((mkRat (19861) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [64, 593, 20, 578, 19, 564, 53], ⟨areaIndex (5, 6, 9), true, ((mkRat (15481) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [65, 545, 549, 578, 572, 50, 55], ⟨areaIndex (6, 7, 8), true, ((mkRat (104203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [604, 574, 514, 30, 550, 41, 564], ⟨areaIndex (4, 6, 9), true, ((mkRat (137323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [605, 47, 574, 591, 0, 1, 602], ⟨areaIndex (0, 1, 6), true, ((mkRat (973) 5000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [605, 47, 574, 591, 71, 597], ⟨areaIndex (3, 6, 8), false, ((mkRat (296363) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [611, 600, 46, 43, 28, 32, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (108711) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [57, 30, 610], ⟨areaIndex (0, 3, 6), false, ((mkRat (304547) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [576, 7, 603], ⟨areaIndex (0, 2, 8), true, ((mkRat (395489) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [62, 601, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (303983) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [595, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (5181) 15625))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [592, 578, 568], ⟨areaIndex (0, 4, 7), true, ((mkRat (123459) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [593, 578, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (90507) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [609, 578, 549], ⟨areaIndex (0, 4, 9), true, ((mkRat (109267) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [591, 574, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (10201) 25000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [41, 601, 579], ⟨areaIndex (3, 4, 7), true, ((mkRat (73561) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 46, 599], ⟨areaIndex (3, 4, 8), true, ((mkRat (44359) 125000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [46, 43, 600], ⟨areaIndex (3, 6, 8), true, ((mkRat (308607) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 6), [47, 592, 606], ⟨areaIndex (4, 5, 7), true, ((mkRat (27881) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [47, 609, 607], ⟨areaIndex (4, 5, 9), true, ((mkRat (354171) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 19, 10, 619, 615], ⟨areaIndex (0, 4, 5), true, ((mkRat (40833) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [41, 0, 28, 616, 60], ⟨areaIndex (1, 3, 9), true, ((mkRat (24387) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [41, 10, 620, 616, 60], ⟨areaIndex (3, 5, 9), true, ((mkRat (72793) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [44, 617, 50, 12, 70], ⟨areaIndex (0, 7, 8), true, ((mkRat (6389) 40000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [587, 20, 30, 614, 25, 13, 58], ⟨areaIndex (2, 3, 6), true, ((mkRat (85267) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [620, 20, 47, 13, 591, 603, 64], ⟨areaIndex (3, 5, 6), true, ((mkRat (39317) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [621, 610, 617, 30, 12, 32, 60], ⟨areaIndex (1, 6, 7), true, ((mkRat (92057) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [622, 610, 618, 30, 13, 32, 60], ⟨areaIndex (1, 6, 8), true, ((mkRat (44421) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [623, 7, 20, 37, 13, 39, 613], ⟨areaIndex (2, 5, 8), true, ((mkRat (167283) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 7), [10, 592, 566, 591, 12, 47, 582], ⟨areaIndex (0, 4, 6), true, ((mkRat (172423) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 55, 622, 21, 618, 601, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (86581) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [633, 610, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (116321) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 8)), [634, 7, 603], ⟨areaIndex (0, 2, 8), true, ((mkRat (395491) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [631, 10, 18], ⟨areaIndex (0, 3, 6), true, ((mkRat (85817) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [628, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (165793) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [593, 635, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (452537) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [630, 25, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (178267) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [631, 30, 514], ⟨areaIndex (1, 3, 5), true, ((mkRat (346227) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [46, 627, 598], ⟨areaIndex (1, 3, 8), true, ((mkRat (97357) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [591, 631, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (408041) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 601, 636], ⟨areaIndex (3, 4, 7), true, ((mkRat (367811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [57, 30, 639, 610, 641, 34, 622], ⟨areaIndex (4, 6, 8), true, ((mkRat (2339) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [60, 645, 626, 10, 12, 646], ⟨areaIndex (3, 5, 7), true, ((mkRat (320997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 9, false⟩, [60, 645, 626, 10, 640, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (145587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 7, 8, false⟩, [60, 645, 626, 10, 629, 44, 50], ⟨areaIndex (5, 7, 8), true, ((mkRat (15067) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [62, 601, 21, 640, 637, 644, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (5453) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [62, 601, 21, 640, 20, 623, 608], ⟨areaIndex (6, 8, 9), true, ((mkRat (12261) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 3, false⟩, [615, 649, 19, 10, 57, 627], ⟨areaIndex (1, 3, 5), false, ((mkRat (603709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [615, 649, 19, 10, 20, 623, 652], ⟨areaIndex (5, 6, 8), true, ((mkRat (13051) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [64, 647, 20, 635, 566, 624, 650], ⟨areaIndex (5, 6, 7), true, ((mkRat (39723) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [64, 647, 20, 635, 19, 625, 53], ⟨areaIndex (5, 6, 9), true, ((mkRat (123849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [653, 631, 514, 30, 612, 41, 625], ⟨areaIndex (4, 6, 9), true, ((mkRat (5493) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [649, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (331587) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [46, 627, 651], ⟨areaIndex (1, 3, 8), true, ((mkRat (389431) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 7) 6), [514, 632, 655], ⟨areaIndex (1, 5, 7), true, ((mkRat (87793) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [47, 647, 654], ⟨areaIndex (4, 5, 8), true, ((mkRat (41063) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [47, 657, 656], ⟨areaIndex (4, 5, 9), true, ((mkRat (177087) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 7), [24, 12, 660, 6, 26, 10, 57], ⟨areaIndex (2, 5, 7), true, ((mkRat (4307) 25000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [642, 20, 30, 638, 25, 13, 58], ⟨areaIndex (2, 3, 6), true, ((mkRat (34107) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 55, 659, 21, 637, 601, 63], ⟨areaIndex (1, 7, 9), true, ((mkRat (157787) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [663, 7, 566], ⟨areaIndex (0, 2, 7), true, ((mkRat (192833) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [664, 25, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (71307) 200000))⟩⟩]⟩,
   ⟨[⟨.endpoint 6 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 666 (0, 2, 7) true, [((mkRat (-192833) 500000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 12 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 667 (1, 2, 3) true, [((mkRat (-71307) 200000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 44 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 50 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 34 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 648 (3, 5, 7) false, [((mkRat (-320997) 1000000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 661 (4, 5, 8) true, [((mkRat (-41063) 100000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 46 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 47 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 10 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 566 (0, 5, 7) true, [((mkRat (-60193) 500000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 20 (0, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 30 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 639 (0, 3, 6) true, [((mkRat (-85817) 250000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 658 (0, 3, 9) true, [((mkRat (-331587) 1000000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 643 (1, 3, 5) false, [((mkRat (-346227) 1000000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 665 (1, 7, 9) false, [((mkRat (-157787) 1000000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 662 (4, 5, 9) true, [((mkRat (-177087) 500000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.top .deficits, [((mkRat (-2029) 250), []), (2, [2]), (3, [2, 3]), (-5, [2, 8]), (2, [3]), (-5, [3, 11]), (5, [8]), (5, [11])]⟩,
    ⟨.endpoint 55 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩],
    [⟨0, 2, true, ((mkRat (54503) 500000))⟩,
    ⟨1, 1, true, ((mkRat (438167) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (385831) 500000))⟩,
    ⟨3, 3, true, ((mkRat (51857) 500000))⟩,
    ⟨4, 1, false, ((mkRat (106269) 125000))⟩,
    ⟨5, 10, false, ((mkRat (175881) 200000))⟩,
    ⟨6, 9, false, ((mkRat (880107) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (448271) 500000))⟩,
    ⟨8, 4, false, ((mkRat (583717) 1000000))⟩,
    ⟨9, 10, true, ((mkRat (142337) 250000))⟩,
    ⟨10, 12, false, ((mkRat (214457) 250000))⟩,
    ⟨11, 6, true, ((mkRat (32681) 125000))⟩,
    ⟨12, 5, true, ((mkRat (23639) 200000))⟩,
    ⟨13, 4, true, ((mkRat (116233) 500000))⟩,
    ⟨14, 6, false, ((mkRat (525289) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (92691) 250000))⟩,
    ⟨15, 7, false, ((mkRat (637467) 1000000))⟩,
    ⟨16, 7, true, ((mkRat (371767) 1000000))⟩,
    ⟨17, 13, true, ((mkRat (390723) 1000000))⟩,
    ⟨18, 5, false, ((mkRat (402649) 1000000))⟩,
    ⟨19, 13, false, ((mkRat (729839) 1000000))⟩,
    ⟨20, 12, true, ((mkRat (272403) 500000))⟩,
    ⟨21, 3, false, ((mkRat (391687) 1000000))⟩,
    ⟨22, 10, false, ((mkRat (439697) 500000))⟩,
    ⟨23, 11, true, ((mkRat (222889) 250000))⟩,
    ⟨24, 8, true, ((mkRat (142547) 200000))⟩,
    ⟨0, 2, true, ((mkRat (6837) 62500))⟩,
    ⟨1, 1, true, ((mkRat (438203) 1000000))⟩,
    ⟨2, 2, false, ((mkRat (261117) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (771967) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (103731) 1000000))⟩,
    ⟨4, 1, false, ((mkRat (212459) 250000))⟩,
    ⟨5, 10, false, ((mkRat (879333) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (440047) 500000))⟩,
    ⟨7, 0, false, ((mkRat (896393) 1000000))⟩,
    ⟨8, 4, false, ((mkRat (583501) 1000000))⟩,
    ⟨9, 10, true, ((mkRat (2847) 5000))⟩,
    ⟨25, 8, true, ((mkRat (142567) 200000))⟩,
    ⟨10, 12, false, ((mkRat (42873) 50000))⟩,
    ⟨11, 6, true, ((mkRat (131061) 500000))⟩,
    ⟨12, 5, true, ((mkRat (118429) 1000000))⟩,
    ⟨13, 4, true, ((mkRat (232709) 1000000))⟩,
    ⟨14, 6, false, ((mkRat (8194) 15625))⟩,
    ⟨15, 7, false, ((mkRat (318437) 500000))⟩,
    ⟨16, 7, true, ((mkRat (185971) 500000))⟩,
    ⟨17, 13, true, ((mkRat (24449) 62500))⟩,
    ⟨18, 5, false, ((mkRat (100583) 250000))⟩,
    ⟨19, 13, false, ((mkRat (729727) 1000000))⟩,
    ⟨20, 12, true, ((mkRat (272513) 500000))⟩,
    ⟨21, 3, false, ((mkRat (391423) 1000000))⟩,
    ⟨23, 11, true, ((mkRat (891873) 1000000))⟩,
    ⟨24, 8, true, ((mkRat (712853) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (13679) 125000))⟩,
    ⟨2, 2, false, ((mkRat (4079) 15625))⟩,
    ⟨2, 9, true, ((mkRat (96501) 125000))⟩,
    ⟨3, 3, true, ((mkRat (103749) 1000000))⟩,
    ⟨4, 1, false, ((mkRat (21243) 25000))⟩,
    ⟨7, 0, false, ((mkRat (112017) 125000))⟩,
    ⟨8, 4, false, ((mkRat (583479) 1000000))⟩,
    ⟨9, 10, true, ((mkRat (284771) 500000))⟩,
    ⟨25, 8, true, ((mkRat (178279) 250000))⟩,
    ⟨10, 12, false, ((mkRat (857397) 1000000))⟩,
    ⟨11, 6, true, ((mkRat (131181) 500000))⟩,
    ⟨12, 5, true, ((mkRat (23693) 200000))⟩,
    ⟨13, 4, true, ((mkRat (29097) 125000))⟩,
    ⟨14, 6, false, ((mkRat (104729) 200000))⟩,
    ⟨15, 7, false, ((mkRat (159129) 250000))⟩,
    ⟨16, 7, true, ((mkRat (185989) 500000))⟩,
    ⟨17, 13, true, ((mkRat (39123) 100000))⟩,
    ⟨18, 5, false, ((mkRat (201039) 500000))⟩,
    ⟨19, 13, false, ((mkRat (364803) 500000))⟩,
    ⟨20, 12, true, ((mkRat (109019) 200000))⟩,
    ⟨21, 3, false, ((mkRat (97849) 250000))⟩,
    ⟨23, 11, true, ((mkRat (891917) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (112017) 125000)), ((mkRat (438203) 1000000), (mkRat (21243) 25000)), ((mkRat (13679) 125000), (mkRat (4079) 15625)), ((mkRat (103749) 1000000), (mkRat (97849) 250000)), ((mkRat (29097) 125000), (mkRat (583479) 1000000)), ((mkRat (23693) 200000), (mkRat (201039) 500000)), ((mkRat (131181) 500000), (mkRat (104729) 200000)), ((mkRat (185989) 500000), (mkRat (159129) 250000)), ((mkRat (178279) 250000), 1), ((mkRat (96501) 125000), (mkRat (440047) 500000)), ((mkRat (284771) 500000), (mkRat (879333) 1000000)), ((mkRat (891917) 1000000), 1), ((mkRat (109019) 200000), (mkRat (857397) 1000000)), ((mkRat (39123) 100000), (mkRat (364803) 500000))]⟩⟩

def bittt_node_rpmpmmpppmmmmmEnd : WeightedLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-735241659) 3125000000)),
    .box (0, 3, 9) true ((mkRat (-2615646387) 15625000000)),
    .box (0, 4, 5) false ((mkRat (-9425534889) 125000000000)),
    .box (0, 4, 6) false ((mkRat (-827011479) 62500000000)),
    .box (0, 4, 9) false ((mkRat (-32441266253) 125000000000)),
    .box (1, 2, 9) true ((mkRat (-297252633) 5000000000)),
    .box (1, 3, 5) false ((mkRat (6145144009) 125000000000)),
    .box (1, 5, 7) true ((mkRat (-5658315979) 25000000000)),
    .box (1, 5, 8) true ((mkRat (-53083041829) 250000000000)),
    .box (1, 5, 9) true ((mkRat (12350343) 488281250)),
    .box (1, 6, 7) true ((mkRat (-24007459) 390625000)),
    .box (1, 6, 8) true ((mkRat (-42332726141) 500000000000)),
    .box (1, 7, 9) false ((mkRat (-172894269) 25000000000)),
    .box (1, 8, 9) false ((mkRat (-76574036317) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (-13532298183) 500000000000)),
    .box (2, 6, 8) false ((mkRat (18293390729) 500000000000)),
    .box (2, 6, 9) false ((mkRat (265313457) 4000000000)),
    .box (3, 4, 5) true ((mkRat (-54328001891) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-199949622817) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (61528687) 3906250000)),
    .box (3, 6, 8) false ((mkRat (-5555761239) 40000000000)),
    .box (4, 5, 7) true ((mkRat (-18571259813) 125000000000)),
    .box (4, 5, 9) true ((mkRat (879835909) 31250000000)),
    .box (4, 6, 7) true ((mkRat (-10848544809) 125000000000)),
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (4273152759) 6250000000)),
    .capacity ⟨(7, 8, 9), [], 6, ((6, 8, 9), false)⟩ true ((mkRat (66905909271) 250000000000))], ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (10096659) 62500000))),
    (.floor (0, 1, 6) false, ((mkRat (45519807) 250000000))),
    (.floor (0, 1, 7) false, ((mkRat (61862813) 125000000))),
    (.floor (0, 1, 9) false, ((mkRat (37829593) 100000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 8) true, ((mkRat (390840705151) 1000000000000))),
    (.floor (0, 3, 4) true, ((mkRat (3507123929) 3906250000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 6) true [5], ((mkRat (279) 1000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (46081341097) 125000000000))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (66135730453) 125000000000))),
    (.cost (1, 2, 9) true [6], ((mkRat (279) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (4243822873) 25000000000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 8) true, ((mkRat (4468571667) 12500000000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (2379577131) 3125000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (112017) 125000))),
    (.cap (0, 1, 8) false .box, ((mkRat (98500244661) 125000000000))),
    (.cap (0, 2, 6) true .box, ((mkRat (3380377347) 6250000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (123580817429) 125000000000))),
    (.cap (0, 3, 6) true .box, ((mkRat (37987825101) 62500000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (25064259059) 31250000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (58604617491) 62500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (114988117751) 125000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (786797503167) 1000000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (81680727873) 100000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (444553173737) 500000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (109532159421) 125000000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (984124403) 1562500000))),
    (.cap (1, 3, 7) true .box, ((mkRat (385331) 500000))),
    (.cap (3, 4, 5) true .box, ((mkRat (694732897797) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (345353294081) 500000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (2698087077) 3906250000)))], #[⟨.relation (.fan (0, 1, 2) 5), [24, 7, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (173773) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [62, 45, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (616057) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 19, 10, 17, 75], ⟨areaIndex (0, 4, 5), true, ((mkRat (177653) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [12, 19, 10, 21, 75], ⟨areaIndex (0, 5, 7), true, ((mkRat (23761) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [13, 19, 10, 22, 75], ⟨areaIndex (0, 5, 8), true, ((mkRat (23761) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [28, 10, 29, 9, 57], ⟨areaIndex (3, 4, 5), true, ((mkRat (148571) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [28, 11, 30, 9, 57], ⟨areaIndex (3, 4, 6), true, ((mkRat (5841) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [41, 0, 28, 14, 60], ⟨areaIndex (1, 3, 9), true, ((mkRat (28297) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [40, 12, 44, 9, 63], ⟨areaIndex (3, 4, 7), true, ((mkRat (295543) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [44, 14, 46, 12, 63], ⟨areaIndex (3, 7, 9), true, ((mkRat (96503) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [80, 76, 47, 9, 71], ⟨areaIndex (0, 4, 6), true, ((mkRat (157527) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 3, 8⟩), [44, 4, 36, 12, 70], ⟨areaIndex (0, 7, 8), true, ((mkRat (143471) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [23, 20, 30, 8, 25, 13, 58], ⟨areaIndex (2, 3, 6), true, ((mkRat (503) 3125))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [79, 20, 47, 13, 80, 78, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (139203) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 9), [10, 27, 19, 23, 14, 24, 56], ⟨areaIndex (3, 5, 9), true, ((mkRat (4089) 40000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 7 8), [54, 74, 85, 25, 20, 26, 68], ⟨areaIndex (0, 6, 7), true, ((mkRat (54133) 500000))⟩⟩,
    ⟨.relation (.six 1 3 4 5 6 8), [47, 31, 51, 28, 48, 30, 69], ⟨areaIndex (4, 6, 8), true, ((mkRat (59523) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [82, 3, 15, 30, 12, 32, 60], ⟨areaIndex (1, 6, 7), true, ((mkRat (154391) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [40, 3, 16, 30, 13, 32, 60], ⟨areaIndex (1, 6, 8), true, ((mkRat (142911) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [85, 41, 55, 9, 21, 40, 72], ⟨areaIndex (0, 8, 9), true, ((mkRat (17777) 100000))⟩⟩,
    ⟨.relation (.six 4 7 0 1 3 6), [30, 15, 11, 33, 3, 82, 57], ⟨areaIndex (4, 6, 7), true, ((mkRat (127261) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [83, 16, 21, 40, 14, 50, 62], ⟨areaIndex (4, 8, 9), true, ((mkRat (9827) 100000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 47, 28, 18, 1, 87, 60], ⟨areaIndex (1, 5, 6), true, ((mkRat (47173) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 55, 40, 21, 16, 83, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (145433) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [92, 3, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (41799) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [41, 9, 75], ⟨areaIndex (0, 4, 9), true, ((mkRat (187383) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [87, 10, 18], ⟨areaIndex (0, 3, 6), true, ((mkRat (325203) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [88, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (11529) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [83, 62, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (306277) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [94, 84, 89], ⟨areaIndex (0, 4, 7), true, ((mkRat (196527) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [90, 84, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (369573) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [86, 25, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (4337) 12500))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 9)), [96, 35, 52], ⟨areaIndex (1, 5, 9), true, ((mkRat (140173) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [80, 87, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (94557) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 83, 97], ⟨areaIndex (3, 4, 7), true, ((mkRat (41867) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 46, 95], ⟨areaIndex (3, 4, 8), true, ((mkRat (28427) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [57, 30, 100, 3, 9, 28], ⟨areaIndex (3, 4, 6), true, ((mkRat (154777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [57, 30, 100, 3, 103, 33, 108], ⟨areaIndex (4, 6, 7), true, ((mkRat (10831) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [57, 30, 100, 3, 104, 34, 109], ⟨areaIndex (4, 6, 8), true, ((mkRat (32113) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 9, false⟩, [58, 92, 20, 3, 19, 106, 53], ⟨areaIndex (5, 6, 9), true, ((mkRat (11511) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [59, 39, 18, 7, 101, 38, 43], ⟨areaIndex (3, 5, 9), true, ((mkRat (15821) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [60, 107, 76, 10, 12, 108], ⟨areaIndex (3, 5, 7), true, ((mkRat (297011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [60, 110, 84, 100, 85, 44, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (100901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [62, 115, 77, 10, 63, 44], ⟨areaIndex (3, 5, 8), false, ((mkRat (84909) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [62, 83, 21, 101, 98, 31, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (16277) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [62, 83, 21, 101, 104, 109, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (29691) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [62, 83, 21, 101, 20, 42, 116], ⟨areaIndex (6, 8, 9), true, ((mkRat (58703) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [63, 46, 93, 101, 1, 28, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (107551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [63, 46, 93, 101, 12, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (48709) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [102, 114, 19, 10, 0, 5], ⟨areaIndex (0, 1, 5), true, ((mkRat (162799) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [102, 114, 19, 10, 9, 99], ⟨areaIndex (0, 4, 5), true, ((mkRat (24151) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 3, false⟩, [102, 114, 19, 10, 57, 81], ⟨areaIndex (1, 3, 5), false, ((mkRat (606843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [102, 114, 19, 10, 60, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (84291) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [125, 87, 96, 30, 121, 41, 49], ⟨areaIndex (4, 6, 9), true, ((mkRat (62421) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [126, 47, 87, 110, 0, 1, 123], ⟨areaIndex (0, 1, 6), true, ((mkRat (191907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [126, 47, 87, 110, 9, 124], ⟨areaIndex (0, 4, 6), true, ((mkRat (16817) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [72, 97, 122, 41, 30, 32, 91], ⟨areaIndex (1, 6, 9), true, ((mkRat (20253) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [117, 53, 46, 114, 100, 18, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (124791) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [130, 128, 131], ⟨areaIndex (0, 1, 9), true, ((mkRat (417963) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [62, 122, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (611639) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [114, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (39071) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [111, 129, 89], ⟨areaIndex (0, 4, 7), true, ((mkRat (112433) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [112, 129, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (84347) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [127, 129, 131], ⟨areaIndex (0, 4, 9), true, ((mkRat (417803) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [110, 87, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (19349) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 46, 119], ⟨areaIndex (3, 4, 8), true, ((mkRat (66891) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [46, 43, 120], ⟨areaIndex (3, 6, 8), true, ((mkRat (151703) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [47, 127, 113], ⟨areaIndex (4, 5, 9), true, ((mkRat (41619) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 19, 10, 137, 133], ⟨areaIndex (0, 4, 5), true, ((mkRat (200041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [12, 19, 10, 21, 133], ⟨areaIndex (0, 5, 7), true, ((mkRat (119663) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [13, 19, 10, 93, 133], ⟨areaIndex (0, 5, 8), true, ((mkRat (132553) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [12, 20, 100, 85, 63], ⟨areaIndex (0, 6, 7), true, ((mkRat (11859) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [41, 0, 28, 134, 60], ⟨areaIndex (1, 3, 9), true, ((mkRat (118951) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [41, 10, 138, 134, 60], ⟨areaIndex (3, 5, 9), true, ((mkRat (65547) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [139, 12, 44, 9, 63], ⟨areaIndex (3, 4, 7), true, ((mkRat (336587) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [44, 134, 46, 12, 63], ⟨areaIndex (3, 7, 9), true, ((mkRat (99833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [110, 142, 47, 9, 126], ⟨areaIndex (0, 4, 6), true, ((mkRat (84869) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [44, 135, 50, 12, 72], ⟨areaIndex (0, 7, 8), true, ((mkRat (153997) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [105, 20, 30, 8, 25, 13, 58], ⟨areaIndex (2, 3, 6), true, ((mkRat (168981) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [138, 20, 47, 13, 110, 144, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (19231) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [148, 128, 135, 30, 12, 32, 60], ⟨areaIndex (1, 6, 7), true, ((mkRat (172923) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [139, 128, 136, 30, 13, 32, 60], ⟨areaIndex (1, 6, 8), true, ((mkRat (42469) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [140, 7, 20, 37, 13, 39, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (83421) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [151, 41, 55, 9, 21, 139, 72], ⟨areaIndex (0, 8, 9), true, ((mkRat (93327) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 47, 28, 18, 1, 153, 60], ⟨areaIndex (1, 5, 6), true, ((mkRat (95723) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 55, 139, 21, 136, 149, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (2089) 12500))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [155, 128, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (454783) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [153, 10, 18], ⟨areaIndex (0, 3, 6), true, ((mkRat (42481) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [147, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (158547) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [149, 62, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (76153) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [111, 150, 145], ⟨areaIndex (0, 4, 7), true, ((mkRat (57703) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [112, 150, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (423303) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [127, 150, 131], ⟨areaIndex (0, 4, 9), true, ((mkRat (419371) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [152, 25, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (354981) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [46, 146, 118], ⟨areaIndex (1, 3, 8), true, ((mkRat (374721) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [110, 153, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (3213) 8000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 149, 159], ⟨areaIndex (3, 4, 7), true, ((mkRat (359953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [57, 30, 161, 128, 9, 28], ⟨areaIndex (3, 4, 6), true, ((mkRat (157551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [57, 30, 161, 128, 164, 33, 170], ⟨areaIndex (4, 6, 7), true, ((mkRat (188423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [57, 30, 161, 128, 165, 34, 139], ⟨areaIndex (4, 6, 8), true, ((mkRat (35797) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [60, 169, 142, 10, 60], ⟨areaIndex (0, 4, 5), false, ((mkRat (247011) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [60, 169, 142, 10, 12, 170], ⟨areaIndex (3, 5, 7), true, ((mkRat (78947) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 9, false⟩, [60, 169, 142, 10, 162, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (137563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [60, 171, 150, 161, 151, 44, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (321) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [62, 175, 143, 10, 63, 44], ⟨areaIndex (3, 5, 8), false, ((mkRat (678269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [62, 149, 21, 162, 160, 168, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (170697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [62, 149, 21, 162, 165, 139, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (16211) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [62, 149, 21, 162, 20, 140, 177], ⟨areaIndex (6, 8, 9), true, ((mkRat (121239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [63, 46, 157, 162, 1, 28, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (54139) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [63, 46, 157, 162, 12, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (100281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [163, 176, 19, 10, 0, 132], ⟨areaIndex (0, 1, 5), true, ((mkRat (10609) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [163, 176, 19, 10, 9, 166], ⟨areaIndex (0, 4, 5), true, ((mkRat (100537) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [163, 176, 19, 10, 13, 157], ⟨areaIndex (0, 5, 8), true, ((mkRat (67217) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 3, false⟩, [163, 176, 19, 10, 57, 146], ⟨areaIndex (1, 3, 5), false, ((mkRat (302191) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [163, 176, 19, 10, 60, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (67261) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [65, 173, 20, 150, 19, 141, 53], ⟨areaIndex (5, 6, 9), true, ((mkRat (60681) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [187, 153, 158, 30, 182, 41, 141], ⟨areaIndex (4, 6, 9), true, ((mkRat (133811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [188, 47, 153, 171, 0, 1, 184], ⟨areaIndex (0, 1, 6), true, ((mkRat (7763) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [188, 47, 153, 171, 9, 185], ⟨areaIndex (0, 4, 6), true, ((mkRat (85619) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [188, 47, 153, 171, 73, 178], ⟨areaIndex (3, 6, 8), false, ((mkRat (296147) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [72, 159, 183, 41, 30, 32, 154], ⟨areaIndex (1, 6, 9), true, ((mkRat (103761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [178, 53, 46, 176, 161, 18, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (63423) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [193, 181, 46, 43, 28, 32, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (10871) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [194, 191, 195], ⟨areaIndex (0, 1, 9), true, ((mkRat (212341) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [156, 7, 186], ⟨areaIndex (0, 2, 8), true, ((mkRat (98569) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [62, 183, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (76097) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [176, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (323563) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [172, 192, 145], ⟨areaIndex (0, 4, 7), true, ((mkRat (478251) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [173, 192, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (443223) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [190, 192, 195], ⟨areaIndex (0, 4, 9), true, ((mkRat (86379) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [171, 153, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (404399) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [41, 183, 159], ⟨areaIndex (3, 4, 7), true, ((mkRat (360401) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 46, 180], ⟨areaIndex (3, 4, 8), true, ((mkRat (34811) 100000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [46, 43, 181], ⟨areaIndex (3, 6, 8), true, ((mkRat (307239) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [47, 190, 189], ⟨areaIndex (4, 5, 9), true, ((mkRat (348173) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 19, 10, 203, 199], ⟨areaIndex (0, 4, 5), true, ((mkRat (40627) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [12, 19, 10, 21, 199], ⟨areaIndex (0, 5, 7), true, ((mkRat (60113) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [13, 19, 10, 157, 199], ⟨areaIndex (0, 5, 8), true, ((mkRat (134533) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [12, 20, 161, 151, 63], ⟨areaIndex (0, 6, 7), true, ((mkRat (62323) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [41, 0, 28, 200, 60], ⟨areaIndex (1, 3, 9), true, ((mkRat (120839) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [44, 200, 46, 12, 63], ⟨areaIndex (3, 7, 9), true, ((mkRat (100923) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [171, 209, 47, 9, 188], ⟨areaIndex (0, 4, 6), true, ((mkRat (171721) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 9⟩), [204, 19, 208, 10, 174], ⟨areaIndex (3, 5, 9), true, ((mkRat (17709) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [44, 201, 50, 12, 72], ⟨areaIndex (0, 7, 8), true, ((mkRat (157837) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [167, 20, 30, 198, 25, 13, 58], ⟨areaIndex (2, 3, 6), true, ((mkRat (170333) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [204, 20, 47, 13, 171, 211, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (15677) 100000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [205, 191, 201, 30, 12, 32, 60], ⟨areaIndex (1, 6, 7), true, ((mkRat (181019) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [206, 191, 202, 30, 13, 32, 60], ⟨areaIndex (1, 6, 8), true, ((mkRat (175311) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [207, 7, 20, 37, 13, 39, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (167429) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [217, 41, 55, 9, 21, 206, 72], ⟨areaIndex (0, 8, 9), true, ((mkRat (18901) 100000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 47, 28, 18, 1, 219, 60], ⟨areaIndex (1, 5, 6), true, ((mkRat (47999) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 55, 206, 21, 202, 214, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (85639) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [221, 191, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (231193) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [219, 10, 18], ⟨areaIndex (0, 3, 6), true, ((mkRat (34277) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [216, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (40959) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [214, 62, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (304067) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [172, 215, 212], ⟨areaIndex (0, 4, 7), true, ((mkRat (48479) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [173, 215, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (221853) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [190, 215, 195], ⟨areaIndex (0, 4, 9), true, ((mkRat (216189) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [218, 25, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (356333) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [46, 213, 179], ⟨areaIndex (1, 3, 8), true, ((mkRat (48067) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [171, 219, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (407321) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 214, 225], ⟨areaIndex (3, 4, 7), true, ((mkRat (365201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [57, 30, 227, 191, 9, 28], ⟨areaIndex (3, 4, 6), true, ((mkRat (31621) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [57, 30, 227, 191, 230, 33, 236], ⟨areaIndex (4, 6, 7), true, ((mkRat (192609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [57, 30, 227, 191, 231, 34, 206], ⟨areaIndex (4, 6, 8), true, ((mkRat (46161) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [57, 30, 227, 191, 232, 196, 41], ⟨areaIndex (4, 6, 9), true, ((mkRat (134229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [60, 235, 209, 10, 60], ⟨areaIndex (0, 4, 5), false, ((mkRat (244163) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [60, 235, 209, 10, 12, 236], ⟨areaIndex (3, 5, 7), true, ((mkRat (8007) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 9, false⟩, [60, 235, 209, 10, 228, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (35937) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [60, 237, 215, 227, 217, 44, 50], ⟨areaIndex (6, 7, 8), true, ((mkRat (12921) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [62, 242, 210, 10, 63, 44], ⟨areaIndex (3, 5, 8), false, ((mkRat (677611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [62, 214, 21, 228, 226, 234, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (43321) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [62, 214, 21, 228, 231, 206, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (166709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [62, 214, 21, 228, 20, 207, 244], ⟨areaIndex (6, 8, 9), true, ((mkRat (122077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [63, 46, 223, 228, 12, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (101331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [229, 243, 19, 10, 0, 197], ⟨areaIndex (0, 1, 5), true, ((mkRat (42769) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [229, 243, 19, 10, 9, 232], ⟨areaIndex (0, 4, 5), true, ((mkRat (203423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [229, 243, 19, 10, 12, 21], ⟨areaIndex (0, 5, 7), true, ((mkRat (120353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [229, 243, 19, 10, 13, 223], ⟨areaIndex (0, 5, 8), true, ((mkRat (27007) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 3, false⟩, [229, 243, 19, 10, 57, 213], ⟨areaIndex (1, 3, 5), false, ((mkRat (603571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [229, 243, 19, 10, 60, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (168011) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [65, 239, 20, 215, 19, 208, 53], ⟨areaIndex (5, 6, 9), true, ((mkRat (123161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [66, 240, 195, 215, 217, 50, 55], ⟨areaIndex (6, 7, 8), true, ((mkRat (51827) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [254, 219, 224, 30, 196, 41, 208], ⟨areaIndex (4, 6, 9), true, ((mkRat (68199) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [255, 47, 219, 237, 0, 1, 250], ⟨areaIndex (0, 1, 6), true, ((mkRat (24317) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [255, 47, 219, 237, 9, 251], ⟨areaIndex (0, 4, 6), true, ((mkRat (172101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [255, 47, 219, 237, 73, 245], ⟨areaIndex (3, 6, 8), false, ((mkRat (296023) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [72, 225, 249, 41, 30, 32, 220], ⟨areaIndex (1, 6, 9), true, ((mkRat (104851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [245, 53, 46, 243, 227, 18, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (1591) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [261, 248, 46, 43, 28, 32, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (54413) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [262, 259, 263], ⟨areaIndex (0, 1, 9), true, ((mkRat (426667) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [222, 7, 253], ⟨areaIndex (0, 2, 8), true, ((mkRat (49433) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [62, 10, 252], ⟨areaIndex (3, 5, 7), false, ((mkRat (18397) 31250))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [62, 249, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (303863) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [243, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (82437) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [238, 260, 212], ⟨areaIndex (0, 4, 7), true, ((mkRat (122339) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [239, 260, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (89949) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [258, 260, 263], ⟨areaIndex (0, 4, 9), true, ((mkRat (435779) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [237, 219, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (3263) 8000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [41, 249, 225], ⟨areaIndex (3, 4, 7), true, ((mkRat (365609) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 46, 247], ⟨areaIndex (3, 4, 8), true, ((mkRat (352709) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [46, 43, 248], ⟨areaIndex (3, 6, 8), true, ((mkRat (308077) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [47, 258, 256], ⟨areaIndex (4, 5, 9), true, ((mkRat (352559) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 19, 10, 272, 268], ⟨areaIndex (0, 4, 5), true, ((mkRat (2551) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [12, 19, 10, 21, 268], ⟨areaIndex (0, 5, 7), true, ((mkRat (60217) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [13, 19, 10, 223, 268], ⟨areaIndex (0, 5, 8), true, ((mkRat (67563) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [12, 20, 227, 217, 63], ⟨areaIndex (0, 6, 7), true, ((mkRat (126529) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [41, 0, 28, 269, 60], ⟨areaIndex (1, 3, 9), true, ((mkRat (121901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [44, 269, 46, 12, 63], ⟨areaIndex (3, 7, 9), true, ((mkRat (3173) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 9⟩), [273, 19, 277, 10, 241], ⟨areaIndex (3, 5, 9), true, ((mkRat (72411) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [44, 270, 50, 12, 72], ⟨areaIndex (0, 7, 8), true, ((mkRat (39833) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [233, 20, 30, 266, 25, 13, 58], ⟨areaIndex (2, 3, 6), true, ((mkRat (21329) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [273, 20, 47, 13, 237, 280, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (31479) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [274, 259, 270, 30, 12, 32, 60], ⟨areaIndex (1, 6, 7), true, ((mkRat (22907) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [275, 259, 271, 30, 13, 32, 60], ⟨areaIndex (1, 6, 8), true, ((mkRat (5531) 31250))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [276, 7, 20, 37, 13, 39, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (167557) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [285, 41, 55, 9, 21, 275, 72], ⟨areaIndex (0, 8, 9), true, ((mkRat (18983) 100000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 7), [10, 238, 279, 237, 12, 47, 267], ⟨areaIndex (0, 4, 6), true, ((mkRat (34481) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 47, 28, 18, 1, 287, 60], ⟨areaIndex (1, 5, 6), true, ((mkRat (96057) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 55, 275, 21, 271, 283, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (17273) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [289, 259, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (29033) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [287, 10, 18], ⟨areaIndex (0, 3, 6), true, ((mkRat (68679) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [284, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (165411) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [283, 62, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (607521) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [238, 292, 281], ⟨areaIndex (0, 4, 7), true, ((mkRat (491543) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [239, 292, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (450049) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [286, 25, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (44579) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [46, 282, 246], ⟨areaIndex (1, 3, 8), true, ((mkRat (77637) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [237, 287, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (817) 2000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 283, 294], ⟨areaIndex (3, 4, 7), true, ((mkRat (183633) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [57, 30, 296, 259, 9, 28], ⟨areaIndex (3, 4, 6), true, ((mkRat (158223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [57, 30, 296, 259, 299, 33, 304], ⟨areaIndex (4, 6, 7), true, ((mkRat (96949) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [57, 30, 296, 259, 300, 34, 275], ⟨areaIndex (4, 6, 8), true, ((mkRat (2913) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [60, 303, 278, 10, 12, 304], ⟨areaIndex (3, 5, 7), true, ((mkRat (160651) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 9, false⟩, [60, 303, 278, 10, 297, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (145441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [62, 308, 279, 10, 63, 44], ⟨areaIndex (3, 5, 8), false, ((mkRat (84671) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [62, 283, 21, 297, 295, 302, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (8713) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [62, 283, 21, 297, 300, 275, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (84157) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [62, 283, 21, 297, 20, 276, 257], ⟨areaIndex (6, 8, 9), true, ((mkRat (122333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [63, 46, 291, 297, 12, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (101643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [298, 309, 19, 10, 0, 265], ⟨areaIndex (0, 1, 5), true, ((mkRat (5361) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [298, 309, 19, 10, 12, 21], ⟨areaIndex (0, 5, 7), true, ((mkRat (60237) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [298, 309, 19, 10, 13, 291], ⟨areaIndex (0, 5, 8), true, ((mkRat (135297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 3, false⟩, [298, 309, 19, 10, 57, 282], ⟨areaIndex (1, 3, 5), false, ((mkRat (603113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [298, 309, 19, 10, 60, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (167931) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [65, 307, 20, 292, 19, 277, 53], ⟨areaIndex (5, 6, 9), true, ((mkRat (773) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [66, 258, 263, 292, 285, 50, 55], ⟨areaIndex (6, 7, 8), true, ((mkRat (26019) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [318, 287, 293, 30, 264, 41, 277], ⟨areaIndex (4, 6, 9), true, ((mkRat (68577) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [319, 47, 287, 305, 0, 1, 315], ⟨areaIndex (0, 1, 6), true, ((mkRat (194711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [319, 47, 287, 305, 73, 310], ⟨areaIndex (3, 6, 8), false, ((mkRat (591939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [72, 294, 314, 41, 30, 32, 288], ⟨areaIndex (1, 6, 9), true, ((mkRat (1643) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [310, 53, 46, 309, 296, 18, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (63689) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [324, 313, 46, 43, 28, 32, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (54431) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [325, 323, 326], ⟨areaIndex (0, 1, 9), true, ((mkRat (427241) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [290, 7, 317], ⟨areaIndex (0, 2, 8), true, ((mkRat (197927) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [62, 10, 316], ⟨areaIndex (3, 5, 7), false, ((mkRat (588583) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [62, 314, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (303707) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [309, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (331441) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [306, 292, 281], ⟨areaIndex (0, 4, 7), true, ((mkRat (15401) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [307, 292, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (451837) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [322, 292, 326], ⟨areaIndex (0, 4, 9), true, ((mkRat (436937) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [305, 287, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (204309) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [41, 314, 294], ⟨areaIndex (3, 4, 7), true, ((mkRat (367373) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 46, 312], ⟨areaIndex (3, 4, 8), true, ((mkRat (177157) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [46, 43, 313], ⟨areaIndex (3, 6, 8), true, ((mkRat (308333) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [47, 322, 320], ⟨areaIndex (4, 5, 9), true, ((mkRat (176917) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 19, 10, 335, 331], ⟨areaIndex (0, 4, 5), true, ((mkRat (102181) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [12, 19, 10, 21, 331], ⟨areaIndex (0, 5, 7), true, ((mkRat (7531) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [13, 19, 10, 291, 331], ⟨areaIndex (0, 5, 8), true, ((mkRat (135321) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [12, 20, 296, 285, 63], ⟨areaIndex (0, 6, 7), true, ((mkRat (63591) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [41, 0, 28, 332, 60], ⟨areaIndex (1, 3, 9), true, ((mkRat (7637) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [41, 10, 336, 332, 60], ⟨areaIndex (3, 5, 9), true, ((mkRat (18217) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [44, 332, 46, 12, 63], ⟨areaIndex (3, 7, 9), true, ((mkRat (12713) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [44, 333, 50, 12, 72], ⟨areaIndex (0, 7, 8), true, ((mkRat (799) 5000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [301, 20, 30, 329, 25, 13, 58], ⟨areaIndex (2, 3, 6), true, ((mkRat (85357) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [336, 20, 47, 13, 305, 343, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (78771) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [337, 323, 333, 30, 12, 32, 60], ⟨areaIndex (1, 6, 7), true, ((mkRat (36799) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [338, 323, 334, 30, 13, 32, 60], ⟨areaIndex (1, 6, 8), true, ((mkRat (177567) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [339, 7, 20, 37, 13, 39, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (41899) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [348, 41, 55, 9, 21, 338, 72], ⟨areaIndex (0, 8, 9), true, ((mkRat (190109) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 7), [10, 306, 342, 305, 12, 47, 330], ⟨areaIndex (0, 4, 6), true, ((mkRat (34537) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 47, 28, 18, 1, 350, 60], ⟨areaIndex (1, 5, 6), true, ((mkRat (96071) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 55, 338, 21, 334, 347, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (173197) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [352, 323, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (232639) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [350, 10, 18], ⟨areaIndex (0, 3, 6), true, ((mkRat (171771) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [346, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (41467) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [347, 62, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (607353) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [306, 355, 344], ⟨areaIndex (0, 4, 7), true, ((mkRat (98753) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [307, 355, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (452117) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [349, 25, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (178357) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [46, 345, 311], ⟨areaIndex (1, 3, 8), true, ((mkRat (97363) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [305, 350, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (81753) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 347, 357], ⟨areaIndex (3, 4, 7), true, ((mkRat (367901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [57, 30, 359, 323, 9, 28], ⟨areaIndex (3, 4, 6), true, ((mkRat (158251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [57, 30, 359, 323, 362, 33, 367], ⟨areaIndex (4, 6, 7), true, ((mkRat (2429) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [57, 30, 359, 323, 363, 34, 338], ⟨areaIndex (4, 6, 8), true, ((mkRat (93523) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [60, 366, 341, 10, 12, 367], ⟨areaIndex (3, 5, 7), true, ((mkRat (80387) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 9, false⟩, [60, 366, 341, 10, 360, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (145907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [62, 371, 342, 10, 63, 44], ⟨areaIndex (3, 5, 8), false, ((mkRat (135459) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [62, 347, 21, 360, 358, 365, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (8729) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [62, 347, 21, 360, 363, 338, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (168837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [62, 347, 21, 360, 20, 339, 321], ⟨areaIndex (6, 8, 9), true, ((mkRat (122549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [63, 46, 354, 360, 12, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (50867) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [361, 372, 19, 10, 0, 328], ⟨areaIndex (0, 1, 5), true, ((mkRat (21461) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [361, 372, 19, 10, 12, 21], ⟨areaIndex (0, 5, 7), true, ((mkRat (30127) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [361, 372, 19, 10, 13, 354], ⟨areaIndex (0, 5, 8), true, ((mkRat (135377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 3, false⟩, [361, 372, 19, 10, 57, 345], ⟨areaIndex (1, 3, 5), false, ((mkRat (602987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [361, 372, 19, 10, 60, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (671637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [65, 370, 20, 355, 19, 340, 53], ⟨areaIndex (5, 6, 9), true, ((mkRat (12383) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [66, 322, 326, 355, 348, 50, 55], ⟨areaIndex (6, 7, 8), true, ((mkRat (13027) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [381, 350, 356, 30, 327, 41, 340], ⟨areaIndex (4, 6, 9), true, ((mkRat (137373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [382, 47, 350, 368, 0, 1, 378], ⟨areaIndex (0, 1, 6), true, ((mkRat (194759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [382, 47, 350, 368, 73, 373], ⟨areaIndex (3, 6, 8), false, ((mkRat (591909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [72, 357, 377, 41, 30, 32, 351], ⟨areaIndex (1, 6, 9), true, ((mkRat (105251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [373, 53, 46, 372, 359, 18, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (63701) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [387, 376, 46, 43, 28, 32, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (10889) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [388, 386, 389], ⟨areaIndex (0, 1, 9), true, ((mkRat (106853) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [353, 7, 380], ⟨areaIndex (0, 2, 8), true, ((mkRat (395973) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [62, 10, 379], ⟨areaIndex (3, 5, 7), false, ((mkRat (588549) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [62, 377, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (607323) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [372, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (331907) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [369, 355, 344], ⟨areaIndex (0, 4, 7), true, ((mkRat (494187) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [370, 355, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (452731) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [385, 355, 389], ⟨areaIndex (0, 4, 9), true, ((mkRat (21873) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [368, 350, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (408793) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [41, 377, 357], ⟨areaIndex (3, 4, 7), true, ((mkRat (367931) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 46, 375], ⟨areaIndex (3, 4, 8), true, ((mkRat (354837) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [46, 43, 376], ⟨areaIndex (3, 6, 8), true, ((mkRat (308549) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [47, 385, 383], ⟨areaIndex (4, 5, 9), true, ((mkRat (354203) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 19, 10, 398, 394], ⟨areaIndex (0, 4, 5), true, ((mkRat (204473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [12, 19, 10, 21, 394], ⟨areaIndex (0, 5, 7), true, ((mkRat (60257) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [13, 19, 10, 354, 394], ⟨areaIndex (0, 5, 8), true, ((mkRat (16923) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [12, 20, 359, 348, 63], ⟨areaIndex (0, 6, 7), true, ((mkRat (127379) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [41, 0, 28, 395, 60], ⟨areaIndex (1, 3, 9), true, ((mkRat (3821) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [41, 10, 399, 395, 60], ⟨areaIndex (3, 5, 9), true, ((mkRat (145987) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [44, 395, 46, 12, 63], ⟨areaIndex (3, 7, 9), true, ((mkRat (101751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [44, 396, 50, 12, 72], ⟨areaIndex (0, 7, 8), true, ((mkRat (159983) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [364, 20, 30, 392, 25, 13, 58], ⟨areaIndex (2, 3, 6), true, ((mkRat (85369) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [399, 20, 47, 13, 368, 406, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (157581) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [400, 386, 396, 30, 12, 32, 60], ⟨areaIndex (1, 6, 7), true, ((mkRat (184251) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [401, 386, 397, 30, 13, 32, 60], ⟨areaIndex (1, 6, 8), true, ((mkRat (44443) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [402, 7, 20, 37, 13, 39, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (167629) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [411, 41, 55, 9, 21, 401, 72], ⟨areaIndex (0, 8, 9), true, ((mkRat (38041) 200000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 7), [10, 369, 405, 368, 12, 47, 393], ⟨areaIndex (0, 4, 6), true, ((mkRat (43193) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 47, 28, 18, 1, 413, 60], ⟨areaIndex (1, 5, 6), true, ((mkRat (48037) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 55, 401, 21, 397, 410, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (21671) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [415, 386, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (465531) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [413, 10, 18], ⟨areaIndex (0, 3, 6), true, ((mkRat (343581) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [409, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (331987) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [410, 62, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (303653) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [369, 418, 407], ⟨areaIndex (0, 4, 7), true, ((mkRat (494471) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [370, 418, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (226409) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [412, 25, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (178369) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [46, 408, 374], ⟨areaIndex (1, 3, 8), true, ((mkRat (97463) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [368, 413, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (6388) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 410, 420], ⟨areaIndex (3, 4, 7), true, ((mkRat (368119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [57, 30, 422, 386, 9, 28], ⟨areaIndex (3, 4, 6), true, ((mkRat (79129) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [57, 30, 422, 386, 425, 33, 430], ⟨areaIndex (4, 6, 7), true, ((mkRat (24307) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [57, 30, 422, 386, 426, 34, 401], ⟨areaIndex (4, 6, 8), true, ((mkRat (187247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [60, 429, 404, 10, 12, 430], ⟨areaIndex (3, 5, 7), true, ((mkRat (64323) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 9, false⟩, [60, 429, 404, 10, 423, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (146033) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [62, 434, 405, 10, 63, 44], ⟨areaIndex (3, 5, 8), false, ((mkRat (338637) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [62, 410, 21, 423, 421, 428, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (4367) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [62, 410, 21, 423, 426, 401, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (169007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [62, 410, 21, 423, 20, 402, 384], ⟨areaIndex (6, 8, 9), true, ((mkRat (24527) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [63, 46, 417, 423, 12, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (101759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [424, 435, 19, 10, 0, 391], ⟨areaIndex (0, 1, 5), true, ((mkRat (171727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [424, 435, 19, 10, 12, 21], ⟨areaIndex (0, 5, 7), true, ((mkRat (120517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [424, 435, 19, 10, 13, 417], ⟨areaIndex (0, 5, 8), true, ((mkRat (135403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 3, false⟩, [424, 435, 19, 10, 57, 408], ⟨areaIndex (1, 3, 5), false, ((mkRat (75369) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [424, 435, 19, 10, 60, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (167903) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [65, 433, 20, 418, 19, 403, 53], ⟨areaIndex (5, 6, 9), true, ((mkRat (61937) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [66, 385, 389, 418, 411, 50, 55], ⟨areaIndex (6, 7, 8), true, ((mkRat (20853) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [444, 413, 419, 30, 390, 41, 403], ⟨areaIndex (4, 6, 9), true, ((mkRat (137441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [445, 47, 413, 431, 0, 1, 441], ⟨areaIndex (0, 1, 6), true, ((mkRat (194773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [445, 47, 413, 431, 73, 436], ⟨areaIndex (3, 6, 8), false, ((mkRat (5919) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [72, 420, 440, 41, 30, 32, 414], ⟨areaIndex (1, 6, 9), true, ((mkRat (52643) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [436, 53, 46, 435, 422, 18, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (7963) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [450, 439, 46, 43, 28, 32, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (54451) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [451, 449, 452], ⟨areaIndex (0, 1, 9), true, ((mkRat (427467) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [416, 7, 443], ⟨areaIndex (0, 2, 8), true, ((mkRat (6188) 15625))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 5), [62, 10, 442], ⟨areaIndex (3, 5, 7), false, ((mkRat (29427) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [62, 440, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (303649) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [435, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (332033) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [432, 418, 407], ⟨areaIndex (0, 4, 7), true, ((mkRat (494607) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [433, 418, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (453019) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [448, 418, 452], ⟨areaIndex (0, 4, 9), true, ((mkRat (437621) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [431, 413, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (408839) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [41, 440, 420], ⟨areaIndex (3, 4, 7), true, ((mkRat (368127) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 46, 438], ⟨areaIndex (3, 4, 8), true, ((mkRat (355007) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [46, 43, 439], ⟨areaIndex (3, 6, 8), true, ((mkRat (61727) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [47, 448, 446], ⟨areaIndex (4, 5, 9), true, ((mkRat (70863) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 19, 10, 461, 457], ⟨areaIndex (0, 4, 5), true, ((mkRat (102253) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [12, 19, 10, 21, 457], ⟨areaIndex (0, 5, 7), true, ((mkRat (120519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [13, 19, 10, 417, 457], ⟨areaIndex (0, 5, 8), true, ((mkRat (33851) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [12, 20, 422, 411, 63], ⟨areaIndex (0, 6, 7), true, ((mkRat (31863) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [41, 0, 28, 458, 60], ⟨areaIndex (1, 3, 9), true, ((mkRat (61147) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [41, 10, 462, 458, 60], ⟨areaIndex (3, 5, 9), true, ((mkRat (29211) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [44, 458, 46, 12, 63], ⟨areaIndex (3, 7, 9), true, ((mkRat (101763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [44, 459, 50, 12, 72], ⟨areaIndex (0, 7, 8), true, ((mkRat (160039) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [427, 20, 30, 455, 25, 13, 58], ⟨areaIndex (2, 3, 6), true, ((mkRat (170747) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [462, 20, 47, 13, 431, 469, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (157591) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [463, 449, 459, 30, 12, 32, 60], ⟨areaIndex (1, 6, 7), true, ((mkRat (92167) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [464, 449, 460, 30, 13, 32, 60], ⟨areaIndex (1, 6, 8), true, ((mkRat (177837) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [465, 7, 20, 37, 13, 39, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (83821) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [474, 41, 55, 9, 21, 464, 72], ⟨areaIndex (0, 8, 9), true, ((mkRat (38047) 200000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 7), [10, 432, 468, 431, 12, 47, 456], ⟨areaIndex (0, 4, 6), true, ((mkRat (172799) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 47, 28, 18, 1, 476, 60], ⟨areaIndex (1, 5, 6), true, ((mkRat (3843) 40000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 55, 464, 21, 460, 473, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (86711) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [478, 449, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (46561) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [476, 10, 18], ⟨areaIndex (0, 3, 6), true, ((mkRat (343591) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [62, 10, 468], ⟨areaIndex (3, 5, 7), false, ((mkRat (294269) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [472, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (66411) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [473, 62, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (303647) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [432, 481, 470], ⟨areaIndex (0, 4, 7), true, ((mkRat (494707) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [433, 481, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (226523) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [475, 25, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (356747) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [46, 471, 437], ⟨areaIndex (1, 3, 8), true, ((mkRat (194987) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [431, 476, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (408849) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 473, 483], ⟨areaIndex (3, 4, 7), true, ((mkRat (73637) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [57, 30, 485, 449, 9, 28], ⟨areaIndex (3, 4, 6), true, ((mkRat (7913) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [57, 30, 485, 449, 489, 33, 494], ⟨areaIndex (4, 6, 7), true, ((mkRat (194499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [57, 30, 485, 449, 490, 34, 464], ⟨areaIndex (4, 6, 8), true, ((mkRat (187311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [60, 493, 467, 10, 12, 494], ⟨areaIndex (3, 5, 7), true, ((mkRat (160817) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 9, false⟩, [60, 493, 467, 10, 487, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (146067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [62, 498, 468, 10, 63, 44], ⟨areaIndex (3, 5, 8), false, ((mkRat (169317) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [62, 473, 21, 487, 484, 492, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (17471) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [62, 473, 21, 487, 490, 464, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (84531) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [62, 473, 21, 487, 20, 465, 447], ⟨areaIndex (6, 8, 9), true, ((mkRat (122667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [63, 46, 480, 487, 12, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (20353) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [488, 499, 19, 10, 0, 454], ⟨areaIndex (0, 1, 5), true, ((mkRat (171739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [488, 499, 19, 10, 13, 480], ⟨areaIndex (0, 5, 8), true, ((mkRat (13541) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 3, false⟩, [488, 499, 19, 10, 57, 471], ⟨areaIndex (1, 3, 5), false, ((mkRat (602943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [488, 499, 19, 10, 60, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (335803) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [65, 497, 20, 481, 19, 466, 53], ⟨areaIndex (5, 6, 9), true, ((mkRat (123887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [66, 448, 452, 481, 474, 50, 55], ⟨areaIndex (6, 7, 8), true, ((mkRat (2607) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [507, 476, 482, 30, 453, 41, 466], ⟨areaIndex (4, 6, 9), true, ((mkRat (68731) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [508, 47, 476, 495, 0, 1, 505], ⟨areaIndex (0, 1, 6), true, ((mkRat (194777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [508, 47, 476, 495, 73, 500], ⟨areaIndex (3, 6, 8), false, ((mkRat (295949) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [72, 483, 504, 41, 30, 32, 477], ⟨areaIndex (1, 6, 9), true, ((mkRat (105297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [500, 53, 46, 499, 485, 18, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (12741) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [513, 503, 46, 43, 28, 32, 34], ⟨areaIndex (1, 4, 9), true, ((mkRat (54453) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [514, 512, 515], ⟨areaIndex (0, 1, 9), true, ((mkRat (106871) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [479, 7, 506], ⟨areaIndex (0, 2, 8), true, ((mkRat (99013) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [62, 504, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (151823) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [499, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (332067) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [496, 481, 470], ⟨areaIndex (0, 4, 7), true, ((mkRat (1979) 4000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [497, 481, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (45311) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [511, 481, 515], ⟨areaIndex (0, 4, 9), true, ((mkRat (437671) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [495, 476, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (408851) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 46, 502], ⟨areaIndex (3, 4, 8), true, ((mkRat (177531) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [46, 43, 503], ⟨areaIndex (3, 6, 8), true, ((mkRat (308667) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [47, 511, 509], ⟨areaIndex (4, 5, 9), true, ((mkRat (354349) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 19, 10, 523, 519], ⟨areaIndex (0, 4, 5), true, ((mkRat (51129) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [12, 19, 10, 21, 519], ⟨areaIndex (0, 5, 7), true, ((mkRat (3013) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [12, 20, 485, 474, 63], ⟨areaIndex (0, 6, 7), true, ((mkRat (63737) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [41, 0, 28, 520, 60], ⟨areaIndex (1, 3, 9), true, ((mkRat (122299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [41, 10, 524, 520, 60], ⟨areaIndex (3, 5, 9), true, ((mkRat (146073) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [44, 520, 46, 12, 63], ⟨areaIndex (3, 7, 9), true, ((mkRat (50883) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [44, 521, 50, 12, 72], ⟨areaIndex (0, 7, 8), true, ((mkRat (80029) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [491, 20, 30, 518, 25, 13, 58], ⟨areaIndex (2, 3, 6), true, ((mkRat (170751) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [524, 20, 47, 13, 495, 506, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (78797) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [525, 512, 522, 30, 13, 32, 60], ⟨areaIndex (1, 6, 8), true, ((mkRat (88929) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [526, 7, 20, 37, 13, 39, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (167647) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [534, 41, 55, 9, 21, 525, 72], ⟨areaIndex (0, 8, 9), true, ((mkRat (38049) 200000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 7), [10, 496, 529, 495, 12, 47, 486], ⟨areaIndex (0, 4, 6), true, ((mkRat (172807) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 47, 28, 18, 1, 536, 60], ⟨areaIndex (1, 5, 6), true, ((mkRat (24019) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 55, 525, 21, 522, 533, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (173439) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [537, 512, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (93127) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [536, 10, 18], ⟨areaIndex (0, 3, 6), true, ((mkRat (171797) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [62, 10, 529], ⟨areaIndex (3, 5, 7), false, ((mkRat (588537) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [532, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (332073) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [533, 62, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (607291) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [496, 540, 530], ⟨areaIndex (0, 4, 7), true, ((mkRat (24739) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [497, 540, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (226559) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [535, 25, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (356751) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [46, 531, 501], ⟨areaIndex (1, 3, 8), true, ((mkRat (390009) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [495, 536, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (204427) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 533, 542], ⟨areaIndex (3, 4, 7), true, ((mkRat (73641) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [57, 30, 544, 512, 9, 28], ⟨areaIndex (3, 4, 6), true, ((mkRat (158261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [57, 30, 544, 512, 548, 33, 553], ⟨areaIndex (4, 6, 7), true, ((mkRat (12157) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [57, 30, 544, 512, 549, 34, 525], ⟨areaIndex (4, 6, 8), true, ((mkRat (46833) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 9, false⟩, [60, 552, 528, 10, 546, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (36519) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [62, 533, 21, 546, 543, 551, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (174719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [62, 533, 21, 546, 549, 525, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (84539) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [62, 533, 21, 546, 20, 526, 510], ⟨areaIndex (6, 8, 9), true, ((mkRat (122677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [63, 46, 539, 546, 12, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (101767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [547, 557, 19, 10, 0, 517], ⟨areaIndex (0, 1, 5), true, ((mkRat (171743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [547, 557, 19, 10, 13, 539], ⟨areaIndex (0, 5, 8), true, ((mkRat (33853) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 3, false⟩, [547, 557, 19, 10, 57, 531], ⟨areaIndex (1, 3, 5), false, ((mkRat (602941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [547, 557, 19, 10, 60, 41], ⟨areaIndex (3, 4, 5), false, ((mkRat (167901) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 9, true⟩, [564, 536, 541, 30, 516, 41, 527], ⟨areaIndex (4, 6, 9), true, ((mkRat (34367) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [565, 47, 536, 554, 0, 1, 562], ⟨areaIndex (0, 1, 6), true, ((mkRat (97389) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [538, 7, 563], ⟨areaIndex (0, 2, 8), true, ((mkRat (396059) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [62, 561, 21], ⟨areaIndex (0, 3, 9), false, ((mkRat (60729) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [557, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (83019) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [555, 540, 530], ⟨areaIndex (0, 4, 7), true, ((mkRat (494793) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [556, 540, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (453139) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [566, 540, 515], ⟨areaIndex (0, 4, 9), true, ((mkRat (87537) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [554, 536, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (81771) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 46, 559], ⟨areaIndex (3, 4, 8), true, ((mkRat (177539) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [46, 43, 560], ⟨areaIndex (3, 6, 8), true, ((mkRat (308677) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [9, 19, 10, 573, 569], ⟨areaIndex (0, 4, 5), true, ((mkRat (102259) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [12, 20, 544, 534, 63], ⟨areaIndex (0, 6, 7), true, ((mkRat (63741) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [41, 0, 28, 570, 60], ⟨areaIndex (1, 3, 9), true, ((mkRat (122301) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [41, 10, 574, 570, 60], ⟨areaIndex (3, 5, 9), true, ((mkRat (73039) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [44, 571, 50, 12, 72], ⟨areaIndex (0, 7, 8), true, ((mkRat (2501) 15625))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [550, 20, 30, 568, 25, 13, 58], ⟨areaIndex (2, 3, 6), true, ((mkRat (2668) 15625))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [574, 20, 47, 13, 554, 563, 65], ⟨areaIndex (3, 5, 6), true, ((mkRat (31519) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [575, 567, 572, 30, 13, 32, 60], ⟨areaIndex (1, 6, 8), true, ((mkRat (22233) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 6 8), [576, 7, 20, 37, 13, 39, 61], ⟨areaIndex (2, 5, 8), true, ((mkRat (167649) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [581, 41, 55, 9, 21, 575, 72], ⟨areaIndex (0, 8, 9), true, ((mkRat (23781) 125000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 5 7), [10, 555, 529, 554, 12, 47, 545], ⟨areaIndex (0, 4, 6), true, ((mkRat (17281) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 55, 575, 21, 572, 561, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (43361) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [584, 567, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (232821) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [583, 10, 18], ⟨areaIndex (0, 3, 6), true, ((mkRat (68719) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [580, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (166039) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [555, 587, 578], ⟨areaIndex (0, 4, 7), true, ((mkRat (123701) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [556, 587, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (226571) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [582, 25, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (22297) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [46, 579, 558], ⟨areaIndex (1, 3, 8), true, ((mkRat (19501) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [554, 583, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (51107) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 561, 588], ⟨areaIndex (3, 4, 7), true, ((mkRat (368211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [57, 30, 590, 567, 592, 33, 597], ⟨areaIndex (4, 6, 7), true, ((mkRat (48629) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 8, true⟩, [57, 30, 590, 567, 593, 34, 575], ⟨areaIndex (4, 6, 8), true, ((mkRat (93669) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 9, false⟩, [60, 596, 577, 10, 591, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (146079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [62, 561, 21, 591, 589, 595, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (174721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [62, 561, 21, 591, 593, 575, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (42271) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [63, 46, 586, 591, 12, 44], ⟨areaIndex (3, 7, 9), true, ((mkRat (12721) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [569, 600, 19, 10, 13, 586], ⟨areaIndex (0, 5, 8), true, ((mkRat (135413) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 5), [585, 7, 604], ⟨areaIndex (0, 2, 8), true, ((mkRat (198031) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [600, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (332079) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [598, 587, 578], ⟨areaIndex (0, 4, 7), true, ((mkRat (61851) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [599, 587, 20], ⟨areaIndex (0, 4, 8), true, ((mkRat (113287) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [46, 579, 601], ⟨areaIndex (1, 3, 8), true, ((mkRat (195011) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 46, 602], ⟨areaIndex (3, 4, 8), true, ((mkRat (88771) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 9⟩), [41, 10, 596, 606, 60], ⟨areaIndex (3, 5, 9), true, ((mkRat (913) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [44, 607, 50, 12, 72], ⟨areaIndex (0, 7, 8), true, ((mkRat (80033) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 3 6), [594, 20, 30, 605, 25, 13, 58], ⟨areaIndex (2, 3, 6), true, ((mkRat (170753) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [610, 567, 608, 30, 13, 32, 60], ⟨areaIndex (1, 6, 8), true, ((mkRat (88933) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [612, 41, 55, 9, 21, 610, 72], ⟨areaIndex (0, 8, 9), true, ((mkRat (190249) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 55, 610, 21, 608, 603, 63], ⟨areaIndex (4, 7, 9), true, ((mkRat (86723) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [614, 567, 20], ⟨areaIndex (0, 1, 8), true, ((mkRat (116411) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [611, 10, 19], ⟨areaIndex (0, 3, 9), true, ((mkRat (4151) 12500))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [613, 25, 30], ⟨areaIndex (1, 2, 3), true, ((mkRat (356753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [62, 603, 21, 618, 617, 609, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (87361) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [62, 603, 21, 618, 608, 610, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (84543) 500000))⟩⟩]⟩, .unit ⟨[.physical ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    .endpoint 3 true,
    .endpoint 9 false,
    .physical ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    .endpoint 4 true,
    .physical ⟨.endpoint 58 (0, 1, 8) false, [((mkRat (98500244661) 125000000000), []), (-1, [0, 10])]⟩,
    .endpoint 8 false,
    .physical ⟨.endpoint 6 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    .endpoint 6 false,
    .physical ⟨.endpoint 7 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    .endpoint 0 true,
    .endpoint 1 false,
    .endpoint 2 false,
    .endpoint 3 false,
    .endpoint 6 true,
    .endpoint 7 false,
    .endpoint 11 false,
    .physical ⟨.endpoint 10 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    .endpoint 8 true,
    .endpoint 10 true,
    .endpoint 12 true,
    .endpoint 13 true,
    .physical ⟨.endpoint 12 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    .endpoint 12 false,
    .physical ⟨.endpoint 13 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    .physical ⟨.endpoint 64 (0, 4, 7) false, [((mkRat (114988117751) 125000000000), []), (1, [3, 9]), (-1, [8])]⟩,
    .endpoint 10 false,
    .physical ⟨.endpoint 65 (0, 4, 8) false, [((mkRat (786797503167) 1000000000000), []), (1, [3, 11]), (-1, [10])]⟩,
    .physical ⟨.endpoint 18 (0, 5, 6) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [5, 6])]⟩,
    .physical ⟨.endpoint 529 (0, 5, 7) true, [((mkRat (-3013) 25000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    .physical ⟨.endpoint 19 (0, 5, 9) true, [((mkRat (-93) 1000), []), (1, [4, 13]), (-1, [5, 12])]⟩,
    .endpoint 2 true,
    .physical ⟨.endpoint 20 (0, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    .endpoint 0 false,
    .endpoint 4 false,
    .physical ⟨.endpoint 21 (0, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [8, 13]), (1, [9, 12])]⟩,
    .endpoint 5 true,
    .physical ⟨.endpoint 615 (0, 8, 9) false, [((mkRat (-190249) 1000000), []), (-1, [10, 13]), (1, [11, 12])]⟩,
    .physical ⟨.endpoint 619 (1, 2, 3) true, [((mkRat (-356753) 1000000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    .physical ⟨.endpoint 25 (1, 2, 6) true, [((mkRat (-93) 1000), []), (-1, [0, 1]), (1, [0, 6]), (1, [1, 7])]⟩,
    .endpoint 11 true,
    .physical ⟨.endpoint 67 (1, 2, 7) true, [((mkRat (444553173737) 500000000000), []), (1, [0, 1]), (-1, [0, 8]), (-1, [1, 9])]⟩,
    .physical ⟨.endpoint 30 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    .endpoint 1 true,
    .endpoint 5 false,
    .physical ⟨.endpoint 32 (1, 4, 6) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    .physical ⟨.endpoint 34 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    .endpoint 9 true,
    .physical ⟨.endpoint 620 (1, 8, 9) false, [((mkRat (-87361) 500000), []), (1, [0, 10]), (-1, [0, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    .physical ⟨.endpoint 39 (2, 5, 6) false, [((mkRat (-93) 1000), []), (-1, [1, 5]), (1, [1, 7]), (-1, [4, 7]), (1, [5, 6])]⟩,
    .physical ⟨.endpoint 72 (3, 4, 7) false, [((mkRat (845353294081) 500000000000), []), (-1, [2, 3]), (1, [2, 8]), (1, [3, 9]), (-1, [8]), (-1, [9])]⟩,
    .physical ⟨.endpoint 41 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    .physical ⟨.endpoint 44 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    .physical ⟨.endpoint 603 (3, 7, 9) true, [((mkRat (-12721) 125000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    .physical ⟨.endpoint 46 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    .physical ⟨.endpoint 47 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    .physical ⟨.endpoint 50 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    .physical ⟨.endpoint 616 (4, 7, 9) false, [((mkRat (-86723) 500000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    .physical ⟨.endpoint 621 (4, 8, 9) false, [((mkRat (-84543) 500000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    .physical ⟨.endpoint 53 (5, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [4, 13]), (1, [5, 10]), (-1, [5, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    .physical ⟨.endpoint 55 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    .endpoint 7 true,
    .endpoint 13 false], [(1288, [0, 1]), (373, [0, 2]), (67, [3, 1]), (590, [3, 4]), (5, [5, 6]), (384, [7, 8]), (1068, [9, 10]), (447, [9, 11]), (304, [9, 12]), (3700, [9, 13]), (52, [9, 14]), (1397, [9, 15]), (506, [9, 2]), (26, [9, 16]), (264, [17]), (894, [17, 11]), (2093, [17, 13]), (1768, [17, 14]), (181, [17, 15]), (3973, [17, 18]), (637, [17, 19]), (1107, [17, 20]), (441, [17, 21]), (32, [22, 1]), (144, [22, 6]), (689, [22, 23]), (929, [24, 6]), (483, [25, 26]), (786, [27, 6]), (72, [27, 26]), (211, [28, 16]), (2222, [29, 23]), (6583, [30]), (197, [30, 31]), (175, [30, 13]), (4316, [30, 18]), (754, [30, 2]), (732, [30, 19]), (5309, [32]), (1077, [32, 33]), (523, [32, 11]), (296, [32, 31]), (3184, [32, 1]), (2209, [32, 34]), (1085, [32, 26]), (47, [32, 16]), (35, [35, 12]), (3414, [35, 4]), (369, [35, 36]), (367, [35, 2]), (2130, [35, 19]), (372, [37, 6]), (218, [38, 26]), (1423, [39]), (68, [39, 11]), (1009, [39, 13]), (1498, [39, 36]), (77, [39, 2]), (156, [39, 40]), (221, [41, 26]), (3213, [42]), (605, [42, 43]), (4684, [42, 13]), (2373, [42, 4]), (173, [42, 44]), (705, [42, 19]), (124, [42, 16]), (9538, [45]), (673, [45, 11]), (5, [45, 1]), (790, [45, 34]), (199, [45, 44]), (77, [45, 2]), (1680, [45, 26]), (2405, [45, 40]), (276, [46, 11]), (12, [46, 4]), (2892, [46, 8]), (1307, [46, 15]), (74, [46, 47]), (38, [46, 16]), (210, [48, 6]), (68, [49, 43]), (304, [49, 12]), (643, [49, 1]), (77, [49, 47]), (477, [50, 26]), (800, [51, 34]), (270, [51, 2]), (1912, [51, 26]), (45, [52, 1]), (51, [53, 6]), (565, [53, 16]), (615, [54, 6]), (65, [54, 16]), (10000, [55]), (1333, [55, 10]), (150, [55, 43]), (751, [55, 12]), (5, [55, 13]), (77, [55, 47]), (211, [55, 40]), (149, [56, 31]), (874, [56, 1]), (335, [56, 4]), (65, [56, 16]), (2075, [56, 20]), (51, [57, 6]), (1603, [58, 6]), (436, [59, 26]), (8639, [60]), (286, [60, 31]), (1739, [60, 13]), (335, [60, 34]), (414, [60, 2]), (436, [60, 26]), (65, [60, 40]), (6, [33, 11, 11]), (29, [33, 43, 1]), (6, [33, 11, 2]), (17, [33, 11, 26]), (13, [33, 43, 16]), (45, [33, 1, 34]), (97, [33, 1, 36]), (26, [33, 1, 14]), (177, [33, 1, 15]), (98, [33, 1, 26]), (73, [33, 1, 40]), (65, [33, 13, 16]), (84, [33, 4, 8]), (124, [33, 4, 61]), (1, [33, 4, 26]), (233, [33, 8, 26]), (82, [33, 14, 16]), (6, [33, 61, 26]), (13, [33, 6, 23]), (5, [10, 2, 26]), (2, [33, 26, 16]), (60, [11, 11, 36]), (48, [11, 31, 4]), (33, [11, 31, 15]), (14, [11, 31, 26]), (9, [43, 1, 16]), (8, [43, 4, 15]), (68, [11, 36, 2]), (3, [11, 36, 16]), (15, [43, 14, 16]), (43, [11, 61, 26]), (17, [11, 15, 16]), (10, [11, 2, 26]), (76, [12, 1, 4]), (57, [31, 1, 15]), (59, [12, 1, 6]), (7, [12, 1, 2]), (5, [31, 13, 16]), (211, [12, 4, 6]), (34, [31, 34, 26]), (26, [31, 36, 8]), (28, [31, 14, 26]), (13, [31, 8, 16]), (24, [31, 61, 26]), (8, [12, 6, 6]), (16, [12, 6, 2]), (52, [12, 6, 26]), (38, [31, 6, 40]), (2, [31, 6, 23]), (24, [31, 6, 62]), (32, [31, 2, 26]), (21, [31, 2, 20]), (3, [31, 26, 40]), (91, [31, 26, 20]), (30, [31, 26, 21]), (39, [31, 16, 23]), (29, [1, 1, 2]), (29, [1, 4, 2]), (29, [13, 4, 16]), (36, [1, 4, 62]), (21, [1, 34, 21]), (48, [1, 36, 8]), (15, [1, 36, 15]), (6, [1, 36, 2]), (17, [1, 36, 16]), (15, [1, 36, 23]), (389, [1, 61, 26]), (118, [1, 15, 16]), (2, [1, 6, 47]), (40, [13, 6, 2]), (8, [13, 6, 62]), (48, [1, 2, 26]), (4, [1, 2, 16]), (6, [1, 2, 20]), (26, [1, 2, 21]), (4, [1, 26, 21]), (3, [13, 16, 16]), (6, [1, 16, 23]), (62, [4, 14, 16]), (181, [34, 61, 26]), (213, [34, 6, 62]), (20, [4, 2, 26]), (20, [4, 2, 20]), (89, [4, 2, 62]), (36, [4, 19, 16]), (11, [34, 16, 23]), (201, [36, 6, 23]), (36, [36, 6, 62]), (79, [36, 2, 20]), (38, [36, 26, 26]), (26, [36, 26, 23]), (31, [8, 26, 16]), (1, [8, 16, 16]), (89, [61, 26, 26]), (4, [61, 26, 16]), (12, [18, 2, 2]), (11, [18, 2, 16]), (2, [6, 2, 40]), (76, [6, 2, 62]), (14, [6, 26, 40]), (11, [6, 16, 23]), (61, [6, 40, 62]), (26, [2, 2, 26]), (26, [2, 2, 20]), (15, [2, 26, 26]), (12, [2, 26, 20]), (43, [2, 26, 21]), (35, [2, 16, 23])]⟩⟩

def bittt_node_rpmpmmpppmmmmmStage0Input : Box := [((mkRat (83341) 200000), (mkRat (90049) 100000)), ((mkRat (83341) 200000), (mkRat (90049) 100000)), ((mkRat (51609) 500000), (mkRat (262217) 1000000)), ((mkRat (51609) 500000), (mkRat (395613) 1000000)), ((mkRat (2859) 12500), (mkRat (20847) 31250)), ((mkRat (116591) 1000000), (mkRat (142209) 250000)), ((mkRat (225457) 1000000), (mkRat (312571) 500000)), ((mkRat (347379) 1000000), (mkRat (880327) 1000000)), ((mkRat (35541) 50000), 1), ((mkRat (191839) 250000), (mkRat (880327) 1000000)), ((mkRat (50297) 100000), (mkRat (88033) 100000)), ((mkRat (887029) 1000000), 1), ((mkRat (478777) 1000000), (mkRat (86259) 100000)), ((mkRat (356031) 1000000), (mkRat (388497) 500000))]

def bittt_node_rpmpmmpppmmmmmStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))

def bittt_node_rpmpmmpppmmmmmStage0SignData1 : List SignStep := (bittt_node_rpmpmmpppmmmmmStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmmmStage0Facts1 : List SFact := bittt_node_rpmpmmpppmmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmmStage0Facts0
theorem bittt_node_rpmpmmpppmmmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts0 bittt_node_rpmpmmpppmmmmmStage0SignData1 = some bittt_node_rpmpmmpppmmmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage0SignData2 : List SignStep := (bittt_node_rpmpmmpppmmmmmStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmmmStage0Facts2 : List SFact := bittt_node_rpmpmmpppmmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmmStage0Facts1
theorem bittt_node_rpmpmmpppmmmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts1 bittt_node_rpmpmmpppmmmmmStage0SignData2 = some bittt_node_rpmpmmpppmmmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage0SignData3 : List SignStep := (bittt_node_rpmpmmpppmmmmmStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmmmStage0Facts3 : List SFact := bittt_node_rpmpmmpppmmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmmStage0Facts2
theorem bittt_node_rpmpmmpppmmmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts2 bittt_node_rpmpmmpppmmmmmStage0SignData3 = some bittt_node_rpmpmmpppmmmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage0SignData4 : List SignStep := (bittt_node_rpmpmmpppmmmmmStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmmmStage0Facts4 : List SFact := bittt_node_rpmpmmpppmmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmmStage0Facts3
theorem bittt_node_rpmpmmpppmmmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts3 bittt_node_rpmpmmpppmmmmmStage0SignData4 = some bittt_node_rpmpmmpppmmmmmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage0SignData5 : List SignStep := (bittt_node_rpmpmmpppmmmmmStage0.signs.drop 32).take 8
def bittt_node_rpmpmmpppmmmmmStage0Facts5 : List SFact := bittt_node_rpmpmmpppmmmmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmmStage0Facts4
theorem bittt_node_rpmpmmpppmmmmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts4 bittt_node_rpmpmmpppmmmmmStage0SignData5 = some bittt_node_rpmpmmpppmmmmmStage0Facts5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage0SignData6 : List SignStep := (bittt_node_rpmpmmpppmmmmmStage0.signs.drop 40).take 1
def bittt_node_rpmpmmpppmmmmmStage0Facts6 : List SFact := bittt_node_rpmpmmpppmmmmmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmmStage0Facts5
theorem bittt_node_rpmpmmpppmmmmmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts5 bittt_node_rpmpmmpppmmmmmStage0SignData6 = some bittt_node_rpmpmmpppmmmmmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts0 bittt_node_rpmpmmpppmmmmmStage0.signs = some bittt_node_rpmpmmpppmmmmmStage0Facts6 := by
  let chunks := bittt_node_rpmpmmpppmmmmmStage0SignData1 ++ (bittt_node_rpmpmmpppmmmmmStage0SignData2 ++ (bittt_node_rpmpmmpppmmmmmStage0SignData3 ++ (bittt_node_rpmpmmpppmmmmmStage0SignData4 ++ (bittt_node_rpmpmmpppmmmmmStage0SignData5 ++ (bittt_node_rpmpmmpppmmmmmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts0 steps = some bittt_node_rpmpmmpppmmmmmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmmmStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmmStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmmStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmmStage0Signs4_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmmStage0Signs5_checked (bittt_node_rpmpmmpppmmmmmStage0Signs6_checked))))))

theorem bittt_node_rpmpmmpppmmmmmStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Seeds7_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Seeds_checked : bittt_node_rpmpmmpppmmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmmStage0Seeds0_checked, bittt_node_rpmpmmpppmmmmmStage0Seeds1_checked, bittt_node_rpmpmmpppmmmmmStage0Seeds2_checked, bittt_node_rpmpmmpppmmmmmStage0Seeds3_checked, bittt_node_rpmpmmpppmmmmmStage0Seeds4_checked, bittt_node_rpmpmmpppmmmmmStage0Seeds5_checked, bittt_node_rpmpmmpppmmmmmStage0Seeds6_checked, bittt_node_rpmpmmpppmmmmmStage0Seeds7_checked]

def bittt_node_rpmpmmpppmmmmmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (18789811837) 200000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
    ⟨28, true, ((mkRat (73925883889) 200000000000))⟩,
    ⟨34, true, ((mkRat (896263545979) 1000000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (279) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (362551194549) 1000000000000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (82695631257) 500000000000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨159, true, ((mkRat (279) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (8108822401) 10000000000))⟩,
    ⟨13, false, ((mkRat (90049) 100000))⟩,
    ⟨18, false, ((mkRat (7927283617) 10000000000))⟩,
    ⟨23, false, ((mkRat (23612378633) 100000000000))⟩,
    ⟨34, false, ((mkRat (247336511119) 250000000000))⟩,
    ⟨37, false, ((mkRat (20173939531) 25000000000))⟩,
    ⟨38, false, ((mkRat (47404222127) 50000000000))⟩,
    ⟨48, false, ((mkRat (394386320339) 500000000000))⟩,
    ⟨135, false, ((mkRat (7973914993) 12500000000))⟩,
    ⟨345, false, ((mkRat (174908011943) 250000000000))⟩,
    ⟨347, false, ((mkRat (348448681619) 500000000000))⟩,
    ⟨348, false, ((mkRat (43556253349) 62500000000))⟩,
    ⟨15, false, ((mkRat (52849) 100000))⟩,
    ⟨19, true, ((mkRat (279949) 1000000))⟩,
    ⟨39, false, ((mkRat (310479) 500000))⟩,
    ⟨15, true, ((mkRat (72933) 500000))⟩,
    ⟨45, true, ((mkRat (176017) 1000000))⟩,
    ⟨57, true, ((mkRat (117867) 1000000))⟩,
    ⟨58, true, ((mkRat (117867) 1000000))⟩,
    ⟨345, true, ((mkRat (294771) 1000000))⟩,
    ⟨346, true, ((mkRat (71903) 500000))⟩,
    ⟨138, true, ((mkRat (19483) 62500))⟩,
    ⟨139, true, ((mkRat (55939) 500000))⟩,
    ⟨347, true, ((mkRat (58429) 200000))⟩,
    ⟨379, true, ((mkRat (23861) 250000))⟩,
    ⟨46, true, ((mkRat (155317) 1000000))⟩,
    ⟨359, true, ((mkRat (6137) 62500))⟩,
    ⟨78, true, ((mkRat (28199) 200000))⟩,
    ⟨236, true, ((mkRat (19689) 125000))⟩,
    ⟨356, true, ((mkRat (138069) 1000000))⟩,
    ⟨468, true, ((mkRat (110233) 1000000))⟩,
    ⟨16, true, ((mkRat (154897) 1000000))⟩,
    ⟨167, true, ((mkRat (145057) 1000000))⟩,
    ⟨168, true, ((mkRat (27029) 200000))⟩,
    ⟨89, true, ((mkRat (43913) 250000))⟩,
    ⟨489, true, ((mkRat (97307) 1000000))⟩,
    ⟨156, true, ((mkRat (46881) 500000))⟩,
    ⟨567, true, ((mkRat (97731) 1000000))⟩,
    ⟨479, true, ((mkRat (143371) 1000000))⟩,
    ⟨18, true, ((mkRat (191521) 500000))⟩,
    ⟨19, true, ((mkRat (340897) 1000000))⟩,
    ⟨47, true, ((mkRat (7629) 20000))⟩,
    ⟨49, true, ((mkRat (73661) 200000))⟩,
    ⟨36, true, ((mkRat (324069) 1000000))⟩,
    ⟨39, true, ((mkRat (8881) 31250))⟩,
    ⟨39, false, ((mkRat (309257) 500000))⟩,
    ⟨48, true, ((mkRat (7171) 20000))⟩,
    ⟨123, true, ((mkRat (42939) 125000))⟩,
    ⟨135, true, ((mkRat (324831) 1000000))⟩,
    ⟨157, true, ((mkRat (6731) 20000))⟩,
    ⟨345, true, ((mkRat (2999) 8000))⟩,
    ⟨347, true, ((mkRat (66363) 200000))⟩,
    ⟨348, true, ((mkRat (283307) 1000000))⟩,
    ⟨45, false, ((mkRat (520681) 1000000))⟩,
    ⟨578, true, ((mkRat (110313) 1000000))⟩,
    ⟨26, false, ((mkRat (628271) 1000000))⟩,
    ⟨346, true, ((mkRat (38021) 250000))⟩,
    ⟨467, true, ((mkRat (163869) 1000000))⟩,
    ⟨468, true, ((mkRat (3829) 25000))⟩,
    ⟨567, true, ((mkRat (69071) 500000))⟩,
    ⟨359, true, ((mkRat (121301) 1000000))⟩,
    ⟨357, true, ((mkRat (58831) 200000))⟩,
    ⟨678, true, ((mkRat (100377) 1000000))⟩,
    ⟨358, false, ((mkRat (344811) 500000))⟩,
    ⟨189, true, ((mkRat (152513) 1000000))⟩,
    ⟨489, true, ((mkRat (7317) 50000))⟩,
    ⟨689, true, ((mkRat (58517) 500000))⟩,
    ⟨149, true, ((mkRat (106411) 1000000))⟩,
    ⟨379, true, ((mkRat (95953) 1000000))⟩,
    ⟨15, true, ((mkRat (155607) 1000000))⟩,
    ⟨45, true, ((mkRat (190141) 1000000))⟩,
    ⟨135, false, ((mkRat (76609) 125000))⟩,
    ⟨345, false, ((mkRat (338923) 500000))⟩,
    ⟨569, true, ((mkRat (11493) 100000))⟩,
    ⟨469, true, ((mkRat (24849) 200000))⟩,
    ⟨16, true, ((mkRat (189503) 1000000))⟩,
    ⟨46, true, ((mkRat (165627) 1000000))⟩,
    ⟨368, false, ((mkRat (599653) 1000000))⟩,
    ⟨169, true, ((mkRat (49973) 500000))⟩,
    ⟨69, true, ((mkRat (124161) 1000000))⟩,
    ⟨149, true, ((mkRat (13391) 125000))⟩,
    ⟨36, false, ((mkRat (617987) 1000000))⟩,
    ⟨19, true, ((mkRat (41361) 100000))⟩,
    ⟨39, false, ((mkRat (123601) 200000))⟩,
    ⟨39, true, ((mkRat (307301) 1000000))⟩,
    ⟨48, true, ((mkRat (411787) 1000000))⟩,
    ⟨49, true, ((mkRat (414033) 1000000))⟩,
    ⟨345, true, ((mkRat (383153) 1000000))⟩,
    ⟨347, true, ((mkRat (83081) 250000))⟩,
    ⟨348, true, ((mkRat (16617) 50000))⟩,
    ⟨368, true, ((mkRat (151517) 500000))⟩,
    ⟨457, true, ((mkRat (395011) 1000000))⟩,
    ⟨459, true, ((mkRat (13287) 40000))⟩,
    ⟨45, true, ((mkRat (98589) 500000))⟩,
    ⟨47, true, ((mkRat (434717) 1000000))⟩,
    ⟨57, true, ((mkRat (118431) 1000000))⟩,
    ⟨58, true, ((mkRat (32717) 250000))⟩,
    ⟨67, true, ((mkRat (11627) 100000))⟩,
    ⟨139, true, ((mkRat (116609) 1000000))⟩,
    ⟨379, true, ((mkRat (4911) 50000))⟩,
    ⟨46, true, ((mkRat (83603) 500000))⟩,
    ⟨359, true, ((mkRat (63883) 500000))⟩,
    ⟨78, true, ((mkRat (241) 1600))⟩,
    ⟨236, true, ((mkRat (4127) 25000))⟩,
    ⟨356, true, ((mkRat (76117) 500000))⟩,
    ⟨167, true, ((mkRat (33951) 200000))⟩,
    ⟨168, true, ((mkRat (167603) 1000000))⟩,
    ⟨258, true, ((mkRat (164037) 1000000))⟩,
    ⟨89, true, ((mkRat (23007) 125000))⟩,
    ⟨156, true, ((mkRat (47547) 500000))⟩,
    ⟨479, true, ((mkRat (163177) 1000000))⟩,
    ⟨18, true, ((mkRat (225053) 500000))⟩,
    ⟨36, true, ((mkRat (169117) 500000))⟩,
    ⟨39, true, ((mkRat (156883) 500000))⟩,
    ⟨39, false, ((mkRat (307869) 500000))⟩,
    ⟨47, true, ((mkRat (89469) 200000))⟩,
    ⟨48, true, ((mkRat (206683) 500000))⟩,
    ⟨49, true, ((mkRat (103903) 250000))⟩,
    ⟨123, true, ((mkRat (8777) 25000))⟩,
    ⟨138, true, ((mkRat (181061) 500000))⟩,
    ⟨345, true, ((mkRat (198659) 500000))⟩,
    ⟨347, true, ((mkRat (354397) 1000000))⟩,
    ⟨346, true, ((mkRat (77343) 500000))⟩,
    ⟨467, true, ((mkRat (36921) 200000))⟩,
    ⟨468, true, ((mkRat (88227) 500000))⟩,
    ⟨45, false, ((mkRat (499029) 1000000))⟩,
    ⟨357, true, ((mkRat (312021) 1000000))⟩,
    ⟨359, true, ((mkRat (134749) 1000000))⟩,
    ⟨578, true, ((mkRat (58071) 500000))⟩,
    ⟨678, true, ((mkRat (102009) 1000000))⟩,
    ⟨358, false, ((mkRat (688959) 1000000))⟩,
    ⟨189, true, ((mkRat (167481) 1000000))⟩,
    ⟨489, true, ((mkRat (159577) 1000000))⟩,
    ⟨689, true, ((mkRat (30177) 250000))⟩,
    ⟨379, true, ((mkRat (49427) 500000))⟩,
    ⟨15, true, ((mkRat (167291) 1000000))⟩,
    ⟨45, true, ((mkRat (198143) 1000000))⟩,
    ⟨57, true, ((mkRat (118867) 1000000))⟩,
    ⟨58, true, ((mkRat (6631) 50000))⟩,
    ⟨135, false, ((mkRat (610861) 1000000))⟩,
    ⟨345, false, ((mkRat (338221) 500000))⟩,
    ⟨567, true, ((mkRat (149631) 1000000))⟩,
    ⟨569, true, ((mkRat (121199) 1000000))⟩,
    ⟨469, true, ((mkRat (132933) 1000000))⟩,
    ⟨16, true, ((mkRat (24077) 125000))⟩,
    ⟨46, true, ((mkRat (42133) 250000))⟩,
    ⟨368, false, ((mkRat (74909) 125000))⟩,
    ⟨169, true, ((mkRat (51621) 500000))⟩,
    ⟨69, true, ((mkRat (126103) 1000000))⟩,
    ⟨149, true, ((mkRat (107581) 1000000))⟩,
    ⟨36, false, ((mkRat (307437) 500000))⟩,
    ⟨19, true, ((mkRat (421961) 1000000))⟩,
    ⟨28, true, ((mkRat (389657) 1000000))⟩,
    ⟨39, false, ((mkRat (9611) 15625))⟩,
    ⟨39, true, ((mkRat (320749) 1000000))⟩,
    ⟨47, true, ((mkRat (469407) 1000000))⟩,
    ⟨48, true, ((mkRat (218993) 500000))⟩,
    ⟨49, true, ((mkRat (26723) 62500))⟩,
    ⟨345, true, ((mkRat (4999) 12500))⟩,
    ⟨347, true, ((mkRat (355031) 1000000))⟩,
    ⟨348, true, ((mkRat (345577) 1000000))⟩,
    ⟨368, true, ((mkRat (76677) 250000))⟩,
    ⟨457, true, ((mkRat (106809) 250000))⟩,
    ⟨459, true, ((mkRat (86783) 250000))⟩,
    ⟨45, true, ((mkRat (40031) 200000))⟩,
    ⟨57, true, ((mkRat (118989) 1000000))⟩,
    ⟨58, true, ((mkRat (33189) 250000))⟩,
    ⟨67, true, ((mkRat (30453) 250000))⟩,
    ⟨139, true, ((mkRat (118857) 1000000))⟩,
    ⟨379, true, ((mkRat (99539) 1000000))⟩,
    ⟨46, true, ((mkRat (5281) 31250))⟩,
    ⟨359, true, ((mkRat (69611) 500000))⟩,
    ⟨78, true, ((mkRat (31051) 200000))⟩,
    ⟨236, true, ((mkRat (84159) 500000))⟩,
    ⟨356, true, ((mkRat (155013) 1000000))⟩,
    ⟨167, true, ((mkRat (178483) 1000000))⟩,
    ⟨168, true, ((mkRat (21711) 125000))⟩,
    ⟨258, true, ((mkRat (165423) 1000000))⟩,
    ⟨89, true, ((mkRat (4661) 25000))⟩,
    ⟨156, true, ((mkRat (19071) 200000))⟩,
    ⟨479, true, ((mkRat (167799) 1000000))⟩,
    ⟨18, true, ((mkRat (57413) 125000))⟩,
    ⟨36, true, ((mkRat (341013) 1000000))⟩,
    ⟨39, true, ((mkRat (162611) 500000))⟩,
    ⟨39, false, ((mkRat (614419) 1000000))⟩,
    ⟨47, true, ((mkRat (475409) 1000000))⟩,
    ⟨48, true, ((mkRat (219223) 500000))⟩,
    ⟨49, true, ((mkRat (107007) 250000))⟩,
    ⟨123, true, ((mkRat (177159) 500000))⟩,
    ⟨138, true, ((mkRat (189669) 500000))⟩,
    ⟨345, true, ((mkRat (402699) 1000000))⟩,
    ⟨347, true, ((mkRat (180169) 500000))⟩,
    ⟨346, true, ((mkRat (38799) 250000))⟩,
    ⟨467, true, ((mkRat (94839) 500000))⟩,
    ⟨468, true, ((mkRat (182703) 1000000))⟩,
    ⟨469, true, ((mkRat (66561) 500000))⟩,
    ⟨45, false, ((mkRat (30853) 62500))⟩,
    ⟨357, true, ((mkRat (158177) 500000))⟩,
    ⟨359, true, ((mkRat (141119) 1000000))⟩,
    ⟨578, true, ((mkRat (118339) 1000000))⟩,
    ⟨678, true, ((mkRat (20553) 200000))⟩,
    ⟨358, false, ((mkRat (43019) 62500))⟩,
    ⟨189, true, ((mkRat (171183) 1000000))⟩,
    ⟨489, true, ((mkRat (2059) 12500))⟩,
    ⟨689, true, ((mkRat (30391) 250000))⟩,
    ⟨49, false, ((mkRat (102937) 125000))⟩,
    ⟨379, true, ((mkRat (49989) 500000))⟩,
    ⟨15, true, ((mkRat (84457) 500000))⟩,
    ⟨45, true, ((mkRat (3132) 15625))⟩,
    ⟨57, true, ((mkRat (59561) 500000))⟩,
    ⟨58, true, ((mkRat (26653) 200000))⟩,
    ⟨135, false, ((mkRat (609899) 1000000))⟩,
    ⟨345, false, ((mkRat (67577) 100000))⟩,
    ⟨567, true, ((mkRat (7747) 50000))⟩,
    ⟨569, true, ((mkRat (122963) 1000000))⟩,
    ⟨678, true, ((mkRat (103063) 1000000))⟩,
    ⟨469, true, ((mkRat (135457) 1000000))⟩,
    ⟨16, true, ((mkRat (24143) 125000))⟩,
    ⟨46, true, ((mkRat (84689) 500000))⟩,
    ⟨368, false, ((mkRat (299509) 500000))⟩,
    ⟨169, true, ((mkRat (104407) 1000000))⟩,
    ⟨69, true, ((mkRat (12651) 100000))⟩,
    ⟨149, true, ((mkRat (10769) 100000))⟩,
    ⟨36, false, ((mkRat (307173) 500000))⟩,
    ⟨19, true, ((mkRat (424061) 1000000))⟩,
    ⟨28, true, ((mkRat (48961) 125000))⟩,
    ⟨39, false, ((mkRat (30699) 50000))⟩,
    ⟨39, true, ((mkRat (327119) 1000000))⟩,
    ⟨47, true, ((mkRat (120217) 250000))⟩,
    ⟨48, true, ((mkRat (445081) 1000000))⟩,
    ⟨49, true, ((mkRat (86269) 200000))⟩,
    ⟨345, true, ((mkRat (403209) 1000000))⟩,
    ⟨347, true, ((mkRat (360777) 1000000))⟩,
    ⟨348, true, ((mkRat (1096) 3125))⟩,
    ⟨368, true, ((mkRat (76891) 250000))⟩,
    ⟨457, true, ((mkRat (218809) 500000))⟩,
    ⟨459, true, ((mkRat (17571) 50000))⟩,
    ⟨45, true, ((mkRat (201093) 1000000))⟩,
    ⟨57, true, ((mkRat (119207) 1000000))⟩,
    ⟨58, true, ((mkRat (1667) 12500))⟩,
    ⟨67, true, ((mkRat (123919) 1000000))⟩,
    ⟨139, true, ((mkRat (59961) 500000))⟩,
    ⟨379, true, ((mkRat (25041) 250000))⟩,
    ⟨46, true, ((mkRat (169527) 1000000))⟩,
    ⟨359, true, ((mkRat (142167) 1000000))⟩,
    ⟨78, true, ((mkRat (9799) 62500))⟩,
    ⟨236, true, ((mkRat (21117) 125000))⟩,
    ⟨356, true, ((mkRat (31121) 200000))⟩,
    ⟨167, true, ((mkRat (180871) 1000000))⟩,
    ⟨168, true, ((mkRat (21943) 125000))⟩,
    ⟨258, true, ((mkRat (33139) 200000))⟩,
    ⟨89, true, ((mkRat (18733) 100000))⟩,
    ⟨156, true, ((mkRat (95411) 1000000))⟩,
    ⟨479, true, ((mkRat (84671) 500000))⟩,
    ⟨18, true, ((mkRat (57711) 125000))⟩,
    ⟨36, true, ((mkRat (68321) 200000))⟩,
    ⟨39, true, ((mkRat (328167) 1000000))⟩,
    ⟨39, false, ((mkRat (306897) 500000))⟩,
    ⟨47, true, ((mkRat (120781) 250000))⟩,
    ⟨48, true, ((mkRat (44523) 100000))⟩,
    ⟨49, true, ((mkRat (215747) 500000))⟩,
    ⟨123, true, ((mkRat (44367) 125000))⟩,
    ⟨138, true, ((mkRat (76821) 200000))⟩,
    ⟨345, true, ((mkRat (403801) 1000000))⟩,
    ⟨347, true, ((mkRat (181253) 500000))⟩,
    ⟨346, true, ((mkRat (31061) 200000))⟩,
    ⟨467, true, ((mkRat (23887) 125000))⟩,
    ⟨468, true, ((mkRat (36931) 200000))⟩,
    ⟨357, true, ((mkRat (317331) 1000000))⟩,
    ⟨359, true, ((mkRat (142683) 1000000))⟩,
    ⟨578, true, ((mkRat (119033) 1000000))⟩,
    ⟨358, false, ((mkRat (43003) 62500))⟩,
    ⟨189, true, ((mkRat (21539) 125000))⟩,
    ⟨489, true, ((mkRat (83211) 500000))⟩,
    ⟨689, true, ((mkRat (6091) 50000))⟩,
    ⟨49, false, ((mkRat (822873) 1000000))⟩,
    ⟨379, true, ((mkRat (50133) 500000))⟩,
    ⟨15, true, ((mkRat (42351) 250000))⟩,
    ⟨45, true, ((mkRat (201177) 1000000))⟩,
    ⟨57, true, ((mkRat (119243) 1000000))⟩,
    ⟨58, true, ((mkRat (4173) 31250))⟩,
    ⟨135, false, ((mkRat (304721) 500000))⟩,
    ⟨345, false, ((mkRat (675451) 1000000))⟩,
    ⟨567, true, ((mkRat (39161) 250000))⟩,
    ⟨569, true, ((mkRat (30867) 250000))⟩,
    ⟨678, true, ((mkRat (103499) 1000000))⟩,
    ⟨469, true, ((mkRat (27237) 200000))⟩,
    ⟨16, true, ((mkRat (48329) 250000))⟩,
    ⟨46, true, ((mkRat (84829) 500000))⟩,
    ⟨368, false, ((mkRat (9358) 15625))⟩,
    ⟨169, true, ((mkRat (52363) 500000))⟩,
    ⟨69, true, ((mkRat (63301) 500000))⟩,
    ⟨149, true, ((mkRat (26931) 250000))⟩,
    ⟨36, false, ((mkRat (307087) 500000))⟩,
    ⟨19, true, ((mkRat (106161) 250000))⟩,
    ⟨28, true, ((mkRat (392231) 1000000))⟩,
    ⟨39, false, ((mkRat (153423) 250000))⟩,
    ⟨39, true, ((mkRat (328683) 1000000))⟩,
    ⟨47, true, ((mkRat (484673) 1000000))⟩,
    ⟨48, true, ((mkRat (447313) 1000000))⟩,
    ⟨49, true, ((mkRat (86489) 200000))⟩,
    ⟨345, true, ((mkRat (40391) 100000))⟩,
    ⟨347, true, ((mkRat (22663) 62500))⟩,
    ⟨348, true, ((mkRat (176211) 500000))⟩,
    ⟨368, true, ((mkRat (15391) 50000))⟩,
    ⟨457, true, ((mkRat (22037) 50000))⟩,
    ⟨459, true, ((mkRat (352653) 1000000))⟩,
    ⟨45, true, ((mkRat (100677) 500000))⟩,
    ⟨57, true, ((mkRat (119263) 1000000))⟩,
    ⟨58, true, ((mkRat (66779) 500000))⟩,
    ⟨67, true, ((mkRat (124567) 1000000))⟩,
    ⟨139, true, ((mkRat (120183) 1000000))⟩,
    ⟨359, true, ((mkRat (14293) 100000))⟩,
    ⟨379, true, ((mkRat (100317) 1000000))⟩,
    ⟨46, true, ((mkRat (169699) 1000000))⟩,
    ⟨78, true, ((mkRat (39323) 250000))⟩,
    ⟨236, true, ((mkRat (10567) 62500))⟩,
    ⟨356, true, ((mkRat (31149) 200000))⟩,
    ⟨167, true, ((mkRat (181649) 1000000))⟩,
    ⟨168, true, ((mkRat (176147) 1000000))⟩,
    ⟨258, true, ((mkRat (8289) 50000))⟩,
    ⟨89, true, ((mkRat (1501) 8000))⟩,
    ⟨156, true, ((mkRat (1491) 15625))⟩,
    ⟨479, true, ((mkRat (21227) 125000))⟩,
    ⟨18, true, ((mkRat (462463) 1000000))⟩,
    ⟨36, true, ((mkRat (68349) 200000))⟩,
    ⟨39, true, ((mkRat (32893) 100000))⟩,
    ⟨39, false, ((mkRat (613641) 1000000))⟩,
    ⟨47, true, ((mkRat (242681) 500000))⟩,
    ⟨48, true, ((mkRat (223677) 500000))⟩,
    ⟨49, true, ((mkRat (216243) 500000))⟩,
    ⟨123, true, ((mkRat (5548) 15625))⟩,
    ⟨138, true, ((mkRat (77099) 200000))⟩,
    ⟨345, true, ((mkRat (8081) 20000))⟩,
    ⟨347, true, ((mkRat (363133) 1000000))⟩,
    ⟨346, true, ((mkRat (155331) 1000000))⟩,
    ⟨467, true, ((mkRat (191513) 1000000))⟩,
    ⟨468, true, ((mkRat (185289) 1000000))⟩,
    ⟨357, true, ((mkRat (63513) 200000))⟩,
    ⟨359, true, ((mkRat (143077) 1000000))⟩,
    ⟨578, true, ((mkRat (14907) 125000))⟩,
    ⟨358, false, ((mkRat (343991) 500000))⟩,
    ⟨189, true, ((mkRat (172639) 1000000))⟩,
    ⟨489, true, ((mkRat (166949) 1000000))⟩,
    ⟨689, true, ((mkRat (122037) 1000000))⟩,
    ⟨49, false, ((mkRat (102839) 125000))⟩,
    ⟨379, true, ((mkRat (100341) 1000000))⟩,
    ⟨15, true, ((mkRat (33907) 200000))⟩,
    ⟨45, true, ((mkRat (201377) 1000000))⟩,
    ⟨57, true, ((mkRat (119273) 1000000))⟩,
    ⟨58, true, ((mkRat (66807) 500000))⟩,
    ⟨135, false, ((mkRat (60933) 100000))⟩,
    ⟨345, false, ((mkRat (168843) 250000))⟩,
    ⟨567, true, ((mkRat (39291) 250000))⟩,
    ⟨569, true, ((mkRat (61807) 500000))⟩,
    ⟨678, true, ((mkRat (51821) 500000))⟩,
    ⟨469, true, ((mkRat (136393) 1000000))⟩,
    ⟨16, true, ((mkRat (193361) 1000000))⟩,
    ⟨46, true, ((mkRat (42433) 250000))⟩,
    ⟨368, false, ((mkRat (119777) 200000))⟩,
    ⟨169, true, ((mkRat (10483) 100000))⟩,
    ⟨69, true, ((mkRat (3957) 31250))⟩,
    ⟨149, true, ((mkRat (107751) 1000000))⟩,
    ⟨36, false, ((mkRat (614129) 1000000))⟩,
    ⟨19, true, ((mkRat (84963) 200000))⟩,
    ⟨28, true, ((mkRat (196197) 500000))⟩,
    ⟨39, false, ((mkRat (613617) 1000000))⟩,
    ⟨39, true, ((mkRat (329077) 1000000))⟩,
    ⟨47, true, ((mkRat (121453) 250000))⟩,
    ⟨48, true, ((mkRat (448021) 1000000))⟩,
    ⟨49, true, ((mkRat (432749) 1000000))⟩,
    ⟨345, true, ((mkRat (101019) 250000))⟩,
    ⟨347, true, ((mkRat (363157) 1000000))⟩,
    ⟨348, true, ((mkRat (352949) 1000000))⟩,
    ⟨368, true, ((mkRat (308037) 1000000))⟩,
    ⟨457, true, ((mkRat (441677) 1000000))⟩,
    ⟨459, true, ((mkRat (353007) 1000000))⟩,
    ⟨45, true, ((mkRat (8057) 40000))⟩,
    ⟨57, true, ((mkRat (119277) 1000000))⟩,
    ⟨58, true, ((mkRat (133619) 1000000))⟩,
    ⟨67, true, ((mkRat (124773) 1000000))⟩,
    ⟨139, true, ((mkRat (120249) 1000000))⟩,
    ⟨359, true, ((mkRat (71573) 500000))⟩,
    ⟨379, true, ((mkRat (25089) 250000))⟩,
    ⟨46, true, ((mkRat (169743) 1000000))⟩,
    ⟨78, true, ((mkRat (39361) 250000))⟩,
    ⟨236, true, ((mkRat (169107) 1000000))⟩,
    ⟨356, true, ((mkRat (155781) 1000000))⟩,
    ⟨167, true, ((mkRat (4547) 25000))⟩,
    ⟨168, true, ((mkRat (176333) 1000000))⟩,
    ⟨258, true, ((mkRat (6633) 40000))⟩,
    ⟨89, true, ((mkRat (46929) 250000))⟩,
    ⟨156, true, ((mkRat (95427) 1000000))⟩,
    ⟨479, true, ((mkRat (84981) 500000))⟩,
    ⟨18, true, ((mkRat (231347) 500000))⟩,
    ⟨36, true, ((mkRat (341781) 1000000))⟩,
    ⟨39, true, ((mkRat (164573) 500000))⟩,
    ⟨39, false, ((mkRat (306801) 500000))⟩,
    ⟨47, true, ((mkRat (486029) 1000000))⟩,
    ⟨48, true, ((mkRat (14001) 31250))⟩,
    ⟨49, true, ((mkRat (10819) 25000))⟩,
    ⟨123, true, ((mkRat (355107) 1000000))⟩,
    ⟨138, true, ((mkRat (12059) 31250))⟩,
    ⟨345, true, ((mkRat (25257) 62500))⟩,
    ⟨347, true, ((mkRat (181659) 500000))⟩,
    ⟨346, true, ((mkRat (155337) 1000000))⟩,
    ⟨467, true, ((mkRat (38327) 200000))⟩,
    ⟨468, true, ((mkRat (37097) 200000))⟩,
    ⟨357, true, ((mkRat (158813) 500000))⟩,
    ⟨359, true, ((mkRat (71593) 500000))⟩,
    ⟨578, true, ((mkRat (119323) 1000000))⟩,
    ⟨358, false, ((mkRat (137593) 200000))⟩,
    ⟨189, true, ((mkRat (172731) 1000000))⟩,
    ⟨489, true, ((mkRat (167111) 1000000))⟩,
    ⟨689, true, ((mkRat (122123) 1000000))⟩,
    ⟨49, false, ((mkRat (411333) 500000))⟩,
    ⟨379, true, ((mkRat (50181) 500000))⟩,
    ⟨15, true, ((mkRat (42393) 250000))⟩,
    ⟨45, true, ((mkRat (25179) 125000))⟩,
    ⟨57, true, ((mkRat (1491) 12500))⟩,
    ⟨58, true, ((mkRat (33409) 250000))⟩,
    ⟨135, false, ((mkRat (609301) 1000000))⟩,
    ⟨345, false, ((mkRat (675353) 1000000))⟩,
    ⟨567, true, ((mkRat (157301) 1000000))⟩,
    ⟨569, true, ((mkRat (15457) 125000))⟩,
    ⟨678, true, ((mkRat (25921) 250000))⟩,
    ⟨469, true, ((mkRat (136457) 1000000))⟩,
    ⟨16, true, ((mkRat (193373) 1000000))⟩,
    ⟨46, true, ((mkRat (169751) 1000000))⟩,
    ⟨368, false, ((mkRat (299439) 500000))⟩,
    ⟨169, true, ((mkRat (5243) 50000))⟩,
    ⟨69, true, ((mkRat (12663) 100000))⟩,
    ⟨149, true, ((mkRat (53881) 500000))⟩,
    ⟨36, false, ((mkRat (614117) 1000000))⟩,
    ⟨19, true, ((mkRat (424863) 1000000))⟩,
    ⟨28, true, ((mkRat (392461) 1000000))⟩,
    ⟨39, false, ((mkRat (153399) 250000))⟩,
    ⟨39, true, ((mkRat (164593) 500000))⟩,
    ⟨47, true, ((mkRat (486159) 1000000))⟩,
    ⟨48, true, ((mkRat (112059) 250000))⟩,
    ⟨49, true, ((mkRat (216419) 500000))⟩,
    ⟨345, true, ((mkRat (202059) 500000))⟩,
    ⟨347, true, ((mkRat (90831) 250000))⟩,
    ⟨348, true, ((mkRat (353111) 1000000))⟩,
    ⟨368, true, ((mkRat (308123) 1000000))⟩,
    ⟨457, true, ((mkRat (27621) 62500))⟩,
    ⟨459, true, ((mkRat (353113) 1000000))⟩,
    ⟨45, true, ((mkRat (40289) 200000))⟩,
    ⟨57, true, ((mkRat (59641) 500000))⟩,
    ⟨58, true, ((mkRat (133637) 1000000))⟩,
    ⟨67, true, ((mkRat (62417) 500000))⟩,
    ⟨139, true, ((mkRat (120267) 1000000))⟩,
    ⟨359, true, ((mkRat (35801) 250000))⟩,
    ⟨379, true, ((mkRat (50183) 500000))⟩,
    ⟨46, true, ((mkRat (84877) 500000))⟩,
    ⟨78, true, ((mkRat (15749) 100000))⟩,
    ⟨236, true, ((mkRat (169119) 1000000))⟩,
    ⟨356, true, ((mkRat (155791) 1000000))⟩,
    ⟨167, true, ((mkRat (3639) 20000))⟩,
    ⟨168, true, ((mkRat (176389) 1000000))⟩,
    ⟨258, true, ((mkRat (82921) 500000))⟩,
    ⟨89, true, ((mkRat (5867) 31250))⟩,
    ⟨156, true, ((mkRat (23857) 250000))⟩,
    ⟨479, true, ((mkRat (34001) 200000))⟩,
    ⟨18, true, ((mkRat (231381) 500000))⟩,
    ⟨36, true, ((mkRat (341791) 1000000))⟩,
    ⟨39, true, ((mkRat (82301) 250000))⟩,
    ⟨39, false, ((mkRat (76699) 125000))⟩,
    ⟨47, true, ((mkRat (486223) 1000000))⟩,
    ⟨48, true, ((mkRat (448239) 1000000))⟩,
    ⟨49, true, ((mkRat (432841) 1000000))⟩,
    ⟨123, true, ((mkRat (355119) 1000000))⟩,
    ⟨138, true, ((mkRat (192999) 500000))⟩,
    ⟨345, true, ((mkRat (12629) 31250))⟩,
    ⟨347, true, ((mkRat (363371) 1000000))⟩,
    ⟨346, true, ((mkRat (155339) 1000000))⟩,
    ⟨467, true, ((mkRat (19167) 100000))⟩,
    ⟨468, true, ((mkRat (23193) 125000))⟩,
    ⟨357, true, ((mkRat (158821) 500000))⟩,
    ⟨359, true, ((mkRat (28643) 200000))⟩,
    ⟨578, true, ((mkRat (59671) 500000))⟩,
    ⟨358, false, ((mkRat (687959) 1000000))⟩,
    ⟨189, true, ((mkRat (43189) 250000))⟩,
    ⟨489, true, ((mkRat (4179) 25000))⟩,
    ⟨689, true, ((mkRat (122151) 1000000))⟩,
    ⟨49, false, ((mkRat (411327) 500000))⟩,
    ⟨379, true, ((mkRat (6273) 62500))⟩,
    ⟨15, true, ((mkRat (84791) 500000))⟩,
    ⟨45, true, ((mkRat (201447) 1000000))⟩,
    ⟨58, true, ((mkRat (66821) 500000))⟩,
    ⟨135, false, ((mkRat (304647) 500000))⟩,
    ⟨345, false, ((mkRat (675347) 1000000))⟩,
    ⟨567, true, ((mkRat (157337) 1000000))⟩,
    ⟨569, true, ((mkRat (30917) 250000))⟩,
    ⟨678, true, ((mkRat (103697) 1000000))⟩,
    ⟨469, true, ((mkRat (136477) 1000000))⟩,
    ⟨16, true, ((mkRat (6043) 31250))⟩,
    ⟨46, true, ((mkRat (169757) 1000000))⟩,
    ⟨368, false, ((mkRat (149719) 250000))⟩,
    ⟨169, true, ((mkRat (10487) 100000))⟩,
    ⟨69, true, ((mkRat (15829) 125000))⟩,
    ⟨149, true, ((mkRat (21553) 200000))⟩,
    ⟨36, false, ((mkRat (307057) 500000))⟩,
    ⟨19, true, ((mkRat (212439) 500000))⟩,
    ⟨28, true, ((mkRat (98121) 250000))⟩,
    ⟨39, false, ((mkRat (61359) 100000))⟩,
    ⟨39, true, ((mkRat (65843) 200000))⟩,
    ⟨47, true, ((mkRat (486261) 1000000))⟩,
    ⟨48, true, ((mkRat (448301) 1000000))⟩,
    ⟨49, true, ((mkRat (216433) 500000))⟩,
    ⟨345, true, ((mkRat (40413) 100000))⟩,
    ⟨348, true, ((mkRat (8829) 25000))⟩,
    ⟨368, true, ((mkRat (308151) 1000000))⟩,
    ⟨457, true, ((mkRat (442007) 1000000))⟩,
    ⟨459, true, ((mkRat (70629) 200000))⟩,
    ⟨45, true, ((mkRat (50363) 250000))⟩,
    ⟨57, true, ((mkRat (119283) 1000000))⟩,
    ⟨58, true, ((mkRat (133643) 1000000))⟩,
    ⟨67, true, ((mkRat (31213) 250000))⟩,
    ⟨139, true, ((mkRat (7517) 62500))⟩,
    ⟨359, true, ((mkRat (7161) 50000))⟩,
    ⟨379, true, ((mkRat (100369) 1000000))⟩,
    ⟨46, true, ((mkRat (84879) 500000))⟩,
    ⟨78, true, ((mkRat (2461) 15625))⟩,
    ⟨236, true, ((mkRat (169123) 1000000))⟩,
    ⟨356, true, ((mkRat (77897) 500000))⟩,
    ⟨168, true, ((mkRat (88203) 500000))⟩,
    ⟨258, true, ((mkRat (165847) 1000000))⟩,
    ⟨89, true, ((mkRat (23469) 125000))⟩,
    ⟨479, true, ((mkRat (85009) 500000))⟩,
    ⟨18, true, ((mkRat (231391) 500000))⟩,
    ⟨36, true, ((mkRat (170897) 500000))⟩,
    ⟨39, true, ((mkRat (16461) 50000))⟩,
    ⟨39, false, ((mkRat (613589) 1000000))⟩,
    ⟨47, true, ((mkRat (12157) 25000))⟩,
    ⟨48, true, ((mkRat (224151) 500000))⟩,
    ⟨123, true, ((mkRat (355123) 1000000))⟩,
    ⟨138, true, ((mkRat (96507) 250000))⟩,
    ⟨345, true, ((mkRat (404133) 1000000))⟩,
    ⟨347, true, ((mkRat (363387) 1000000))⟩,
    ⟨346, true, ((mkRat (7767) 50000))⟩,
    ⟨467, true, ((mkRat (191681) 1000000))⟩,
    ⟨468, true, ((mkRat (92781) 500000))⟩,
    ⟨359, true, ((mkRat (143223) 1000000))⟩,
    ⟨578, true, ((mkRat (29837) 250000))⟩,
    ⟨189, true, ((mkRat (43191) 250000))⟩,
    ⟨489, true, ((mkRat (6687) 40000))⟩,
    ⟨689, true, ((mkRat (122159) 1000000))⟩,
    ⟨49, false, ((mkRat (16453) 20000))⟩,
    ⟨379, true, ((mkRat (10037) 100000))⟩,
    ⟨15, true, ((mkRat (33917) 200000))⟩,
    ⟨58, true, ((mkRat (33411) 250000))⟩,
    ⟨135, false, ((mkRat (152323) 250000))⟩,
    ⟨345, false, ((mkRat (337673) 500000))⟩,
    ⟨567, true, ((mkRat (157347) 1000000))⟩,
    ⟨569, true, ((mkRat (15459) 125000))⟩,
    ⟨679, true, ((mkRat (319) 3125))⟩,
    ⟨678, true, ((mkRat (103701) 1000000))⟩,
    ⟨469, true, ((mkRat (68241) 500000))⟩,
    ⟨16, true, ((mkRat (193377) 1000000))⟩,
    ⟨46, true, ((mkRat (169759) 1000000))⟩,
    ⟨149, true, ((mkRat (53883) 500000))⟩,
    ⟨36, false, ((mkRat (614113) 1000000))⟩,
    ⟨28, true, ((mkRat (392491) 1000000))⟩,
    ⟨39, false, ((mkRat (153397) 250000))⟩,
    ⟨39, true, ((mkRat (329223) 1000000))⟩,
    ⟨47, true, ((mkRat (121573) 250000))⟩,
    ⟨48, true, ((mkRat (448321) 1000000))⟩,
    ⟨49, true, ((mkRat (432873) 1000000))⟩,
    ⟨345, true, ((mkRat (202067) 500000))⟩,
    ⟨348, true, ((mkRat (14127) 40000))⟩,
    ⟨367, true, ((mkRat (5909) 20000))⟩,
    ⟨368, true, ((mkRat (308159) 1000000))⟩,
    ⟨457, true, ((mkRat (110507) 250000))⟩,
    ⟨459, true, ((mkRat (176577) 500000))⟩,
    ⟨45, true, ((mkRat (201453) 1000000))⟩,
    ⟨67, true, ((mkRat (124857) 1000000))⟩,
    ⟨139, true, ((mkRat (60137) 500000))⟩,
    ⟨359, true, ((mkRat (5729) 40000))⟩,
    ⟨78, true, ((mkRat (39377) 250000))⟩,
    ⟨236, true, ((mkRat (42281) 250000))⟩,
    ⟨168, true, ((mkRat (176411) 1000000))⟩,
    ⟨257, true, ((mkRat (42187) 250000))⟩,
    ⟨258, true, ((mkRat (20731) 125000))⟩,
    ⟨89, true, ((mkRat (37551) 200000))⟩,
    ⟨479, true, ((mkRat (85011) 500000))⟩,
    ⟨18, true, ((mkRat (115697) 250000))⟩,
    ⟨27, true, ((mkRat (381031) 1000000))⟩,
    ⟨39, true, ((mkRat (13169) 40000))⟩,
    ⟨47, true, ((mkRat (486297) 1000000))⟩,
    ⟨123, true, ((mkRat (88781) 250000))⟩,
    ⟨138, true, ((mkRat (193019) 500000))⟩,
    ⟨347, true, ((mkRat (5678) 15625))⟩,
    ⟨467, true, ((mkRat (47921) 250000))⟩,
    ⟨468, true, ((mkRat (5799) 31250))⟩,
    ⟨578, true, ((mkRat (2387) 20000))⟩,
    ⟨189, true, ((mkRat (86383) 500000))⟩,
    ⟨489, true, ((mkRat (167179) 1000000))⟩,
    ⟨689, true, ((mkRat (61081) 500000))⟩,
    ⟨58, true, ((mkRat (26729) 200000))⟩,
    ⟨135, false, ((mkRat (609291) 1000000))⟩,
    ⟨568, true, ((mkRat (130031) 1000000))⟩,
    ⟨567, true, ((mkRat (3147) 20000))⟩,
    ⟨569, true, ((mkRat (123673) 1000000))⟩,
    ⟨679, true, ((mkRat (102081) 1000000))⟩,
    ⟨469, true, ((mkRat (34121) 250000))⟩,
    ⟨28, true, ((mkRat (392493) 1000000))⟩,
    ⟨47, true, ((mkRat (4863) 10000))⟩,
    ⟨48, true, ((mkRat (448327) 1000000))⟩,
    ⟨49, true, ((mkRat (3463) 8000))⟩,
    ⟨138, true, ((mkRat (9651) 25000))⟩,
    ⟨348, true, ((mkRat (353179) 1000000))⟩,
    ⟨367, true, ((mkRat (295451) 1000000))⟩,
    ⟨458, true, ((mkRat (408599) 1000000))⟩,
    ⟨459, true, ((mkRat (353157) 1000000))⟩,
    ⟨45, true, ((mkRat (100727) 500000))⟩,
    ⟨236, true, ((mkRat (1353) 8000))⟩,
    ⟨356, true, ((mkRat (31159) 200000))⟩,
    ⟨167, true, ((mkRat (90989) 500000))⟩,
    ⟨156, true, ((mkRat (95429) 1000000))⟩,
    ⟨179, true, ((mkRat (154937) 1000000))⟩,
    ⟨479, true, ((mkRat (170023) 1000000))⟩,
    ⟨36, true, ((mkRat (68359) 200000))⟩,
    ⟨123, true, ((mkRat (2841) 8000))⟩,
    ⟨135, true, ((mkRat (10757) 31250))⟩,
    ⟨157, true, ((mkRat (434757) 1000000))⟩,
    ⟨345, true, ((mkRat (80827) 200000))⟩,
    ⟨347, true, ((mkRat (363393) 1000000))⟩,
    ⟨468, true, ((mkRat (185569) 1000000))⟩,
    ⟨357, true, ((mkRat (317649) 1000000))⟩]
theorem bittt_node_rpmpmmpppmmmmmStage0Records_eq : bittt_node_rpmpmmpppmmmmmStage0Records = bittt_node_rpmpmmpppmmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmmmStage0Area0_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area1_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area2_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area3_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area4_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area5_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area6_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area7_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area8_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area9_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area10_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area11_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area12_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area13_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area14_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area15_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area16_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area17_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area18_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area19_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area20_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area21_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area22_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area23_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area24_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area25_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area26_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area27_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area28_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area29_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area30_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area31_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area32_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area33_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area34_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area35_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area36_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area37_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area38_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area39_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area40_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area41_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area42_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (504,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area43_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (516,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area44_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (528,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area45_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (540,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area46_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (552,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area47_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (564,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area48_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (576,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area49_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (588,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area50_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (600,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area51_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records (612,6) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Area_checked :
    bittt_node_rpmpmmpppmmmmmStage0.area.check .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 12), (576, 12), (588, 12), (600, 12), (612, 6)] bittt_node_rpmpmmpppmmmmmStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpppmmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmmStage0Area0_checked, bittt_node_rpmpmmpppmmmmmStage0Area1_checked, bittt_node_rpmpmmpppmmmmmStage0Area2_checked, bittt_node_rpmpmmpppmmmmmStage0Area3_checked, bittt_node_rpmpmmpppmmmmmStage0Area4_checked, bittt_node_rpmpmmpppmmmmmStage0Area5_checked, bittt_node_rpmpmmpppmmmmmStage0Area6_checked, bittt_node_rpmpmmpppmmmmmStage0Area7_checked, bittt_node_rpmpmmpppmmmmmStage0Area8_checked, bittt_node_rpmpmmpppmmmmmStage0Area9_checked, bittt_node_rpmpmmpppmmmmmStage0Area10_checked, bittt_node_rpmpmmpppmmmmmStage0Area11_checked, bittt_node_rpmpmmpppmmmmmStage0Area12_checked, bittt_node_rpmpmmpppmmmmmStage0Area13_checked, bittt_node_rpmpmmpppmmmmmStage0Area14_checked, bittt_node_rpmpmmpppmmmmmStage0Area15_checked, bittt_node_rpmpmmpppmmmmmStage0Area16_checked, bittt_node_rpmpmmpppmmmmmStage0Area17_checked, bittt_node_rpmpmmpppmmmmmStage0Area18_checked, bittt_node_rpmpmmpppmmmmmStage0Area19_checked, bittt_node_rpmpmmpppmmmmmStage0Area20_checked, bittt_node_rpmpmmpppmmmmmStage0Area21_checked, bittt_node_rpmpmmpppmmmmmStage0Area22_checked, bittt_node_rpmpmmpppmmmmmStage0Area23_checked, bittt_node_rpmpmmpppmmmmmStage0Area24_checked, bittt_node_rpmpmmpppmmmmmStage0Area25_checked, bittt_node_rpmpmmpppmmmmmStage0Area26_checked, bittt_node_rpmpmmpppmmmmmStage0Area27_checked, bittt_node_rpmpmmpppmmmmmStage0Area28_checked, bittt_node_rpmpmmpppmmmmmStage0Area29_checked, bittt_node_rpmpmmpppmmmmmStage0Area30_checked, bittt_node_rpmpmmpppmmmmmStage0Area31_checked, bittt_node_rpmpmmpppmmmmmStage0Area32_checked, bittt_node_rpmpmmpppmmmmmStage0Area33_checked, bittt_node_rpmpmmpppmmmmmStage0Area34_checked, bittt_node_rpmpmmpppmmmmmStage0Area35_checked, bittt_node_rpmpmmpppmmmmmStage0Area36_checked, bittt_node_rpmpmmpppmmmmmStage0Area37_checked, bittt_node_rpmpmmpppmmmmmStage0Area38_checked, bittt_node_rpmpmmpppmmmmmStage0Area39_checked, bittt_node_rpmpmmpppmmmmmStage0Area40_checked, bittt_node_rpmpmmpppmmmmmStage0Area41_checked, bittt_node_rpmpmmpppmmmmmStage0Area42_checked, bittt_node_rpmpmmpppmmmmmStage0Area43_checked, bittt_node_rpmpmmpppmmmmmStage0Area44_checked, bittt_node_rpmpmmpppmmmmmStage0Area45_checked, bittt_node_rpmpmmpppmmmmmStage0Area46_checked, bittt_node_rpmpmmpppmmmmmStage0Area47_checked, bittt_node_rpmpmmpppmmmmmStage0Area48_checked, bittt_node_rpmpmmpppmmmmmStage0Area49_checked, bittt_node_rpmpmmpppmmmmmStage0Area50_checked, bittt_node_rpmpmmpppmmmmmStage0Area51_checked]

theorem bittt_node_rpmpmmpppmmmmmStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Factors3_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Factors4_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmStage0.coordinate.factors (32,1)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Factors_checked : bittt_node_rpmpmmpppmmmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmmStage0Factors0_checked, bittt_node_rpmpmmpppmmmmmStage0Factors1_checked, bittt_node_rpmpmmpppmmmmmStage0Factors2_checked, bittt_node_rpmpmmpppmmmmmStage0Factors3_checked, bittt_node_rpmpmmpppmmmmmStage0Factors4_checked]

def bittt_node_rpmpmmpppmmmmmStage0CutData1 : List Cut := (bittt_node_rpmpmmpppmmmmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmmmmmStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (90049) 100000)), ((mkRat (108207) 250000), (mkRat (90049) 100000)), ((mkRat (103277) 1000000), (mkRat (26213) 100000)), ((mkRat (51609) 500000), (mkRat (395613) 1000000)), ((mkRat (2859) 12500), (mkRat (20847) 31250)), ((mkRat (116591) 1000000), (mkRat (142209) 250000)), ((mkRat (225457) 1000000), (mkRat (312571) 500000)), ((mkRat (347379) 1000000), (mkRat (880327) 1000000)), ((mkRat (35541) 50000), 1), ((mkRat (767411) 1000000), (mkRat (880327) 1000000)), ((mkRat (50297) 100000), (mkRat (88033) 100000)), ((mkRat (887029) 1000000), 1), ((mkRat (478777) 1000000), (mkRat (86259) 100000)), ((mkRat (356031) 1000000), (mkRat (388497) 500000))]
theorem bittt_node_rpmpmmpppmmmmmStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0CutData1 = some bittt_node_rpmpmmpppmmmmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage0CutData2 : List Cut := (bittt_node_rpmpmmpppmmmmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmmmmmStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (90049) 100000)), ((mkRat (108207) 250000), (mkRat (854323) 1000000)), ((mkRat (103277) 1000000), (mkRat (26213) 100000)), ((mkRat (103277) 1000000), (mkRat (395613) 1000000)), ((mkRat (2859) 12500), (mkRat (20847) 31250)), ((mkRat (116591) 1000000), (mkRat (142209) 250000)), ((mkRat (225457) 1000000), (mkRat (312571) 500000)), ((mkRat (347379) 1000000), (mkRat (880327) 1000000)), ((mkRat (35541) 50000), 1), ((mkRat (767411) 1000000), (mkRat (220079) 250000)), ((mkRat (134971) 250000), (mkRat (880317) 1000000)), ((mkRat (887029) 1000000), 1), ((mkRat (478777) 1000000), (mkRat (86259) 100000)), ((mkRat (356031) 1000000), (mkRat (388497) 500000))]
theorem bittt_node_rpmpmmpppmmmmmStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage0CutBox1 bittt_node_rpmpmmpppmmmmmStage0CutData2 = some bittt_node_rpmpmmpppmmmmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage0CutData3 : List Cut := (bittt_node_rpmpmmpppmmmmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmmmmmStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (900337) 1000000)), ((mkRat (108207) 250000), (mkRat (854323) 1000000)), ((mkRat (103277) 1000000), (mkRat (26213) 100000)), ((mkRat (103277) 1000000), (mkRat (395613) 1000000)), ((mkRat (2859) 12500), (mkRat (295603) 500000)), ((mkRat (116591) 1000000), (mkRat (5927) 12500)), ((mkRat (225457) 1000000), (mkRat (312571) 500000)), ((mkRat (347379) 1000000), (mkRat (880327) 1000000)), ((mkRat (35541) 50000), 1), ((mkRat (767411) 1000000), (mkRat (220079) 250000)), ((mkRat (134971) 250000), (mkRat (880317) 1000000)), ((mkRat (887029) 1000000), 1), ((mkRat (478777) 1000000), (mkRat (86259) 100000)), ((mkRat (356031) 1000000), (mkRat (388497) 500000))]
theorem bittt_node_rpmpmmpppmmmmmStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage0CutBox2 bittt_node_rpmpmmpppmmmmmStage0CutData3 = some bittt_node_rpmpmmpppmmmmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage0CutData4 : List Cut := (bittt_node_rpmpmmpppmmmmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmmmmmStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (900337) 1000000)), ((mkRat (108207) 250000), (mkRat (854323) 1000000)), ((mkRat (103277) 1000000), (mkRat (26213) 100000)), ((mkRat (103277) 1000000), (mkRat (395613) 1000000)), ((mkRat (2859) 12500), (mkRat (295603) 500000)), ((mkRat (116591) 1000000), (mkRat (5927) 12500)), ((mkRat (225457) 1000000), (mkRat (309887) 500000)), ((mkRat (347379) 1000000), (mkRat (152237) 200000)), ((mkRat (35541) 50000), 1), ((mkRat (767411) 1000000), (mkRat (220079) 250000)), ((mkRat (282901) 500000), (mkRat (880317) 1000000)), ((mkRat (887029) 1000000), 1), ((mkRat (478777) 1000000), (mkRat (172511) 200000)), ((mkRat (356031) 1000000), (mkRat (380139) 500000))]
theorem bittt_node_rpmpmmpppmmmmmStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage0CutBox3 bittt_node_rpmpmmpppmmmmmStage0CutData4 = some bittt_node_rpmpmmpppmmmmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage0CutData5 : List Cut := (bittt_node_rpmpmmpppmmmmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpppmmmmmStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (900337) 1000000)), ((mkRat (108207) 250000), (mkRat (854323) 1000000)), ((mkRat (103277) 1000000), (mkRat (26213) 100000)), ((mkRat (103277) 1000000), (mkRat (395613) 1000000)), ((mkRat (229667) 1000000), (mkRat (295603) 500000)), ((mkRat (116621) 1000000), (mkRat (5927) 12500)), ((mkRat (121231) 500000), (mkRat (309887) 500000)), ((mkRat (174977) 500000), (mkRat (652597) 1000000)), ((mkRat (35541) 50000), 1), ((mkRat (767411) 1000000), (mkRat (220079) 250000)), ((mkRat (282901) 500000), (mkRat (880317) 1000000)), ((mkRat (887029) 1000000), 1), ((mkRat (478777) 1000000), (mkRat (172511) 200000)), ((mkRat (356031) 1000000), (mkRat (380139) 500000))]
theorem bittt_node_rpmpmmpppmmmmmStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage0CutBox4 bittt_node_rpmpmmpppmmmmmStage0CutData5 = some bittt_node_rpmpmmpppmmmmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage0CutData6 : List Cut := (bittt_node_rpmpmmpppmmmmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpppmmmmmStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (900337) 1000000)), ((mkRat (108207) 250000), (mkRat (854323) 1000000)), ((mkRat (103277) 1000000), (mkRat (26213) 100000)), ((mkRat (103277) 1000000), (mkRat (395613) 1000000)), ((mkRat (229667) 1000000), (mkRat (295603) 500000)), ((mkRat (116621) 1000000), (mkRat (204769) 500000)), ((mkRat (121231) 500000), (mkRat (309887) 500000)), ((mkRat (73367) 200000), (mkRat (652597) 1000000)), ((mkRat (35541) 50000), 1), ((mkRat (767411) 1000000), (mkRat (220079) 250000)), ((mkRat (282901) 500000), (mkRat (880317) 1000000)), ((mkRat (887029) 1000000), 1), ((mkRat (478777) 1000000), (mkRat (172511) 200000)), ((mkRat (378671) 1000000), (mkRat (147163) 200000))]
theorem bittt_node_rpmpmmpppmmmmmStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage0CutBox5 bittt_node_rpmpmmpppmmmmmStage0CutData6 = some bittt_node_rpmpmmpppmmmmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage0CutData7 : List Cut := (bittt_node_rpmpmmpppmmmmmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpppmmmmmStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (900337) 1000000)), ((mkRat (108207) 250000), (mkRat (854323) 1000000)), ((mkRat (54429) 500000), (mkRat (26213) 100000)), ((mkRat (103277) 1000000), (mkRat (395573) 1000000)), ((mkRat (229667) 1000000), (mkRat (295603) 500000)), ((mkRat (116621) 1000000), (mkRat (204769) 500000)), ((mkRat (121231) 500000), (mkRat (309887) 500000)), ((mkRat (73367) 200000), (mkRat (652597) 1000000)), ((mkRat (88859) 125000), 1), ((mkRat (767411) 1000000), (mkRat (220079) 250000)), ((mkRat (282901) 500000), (mkRat (880317) 1000000)), ((mkRat (177419) 200000), 1), ((mkRat (108171) 200000), (mkRat (172511) 200000)), ((mkRat (378671) 1000000), (mkRat (147163) 200000))]
theorem bittt_node_rpmpmmpppmmmmmStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage0CutBox6 bittt_node_rpmpmmpppmmmmmStage0CutData7 = some bittt_node_rpmpmmpppmmmmmStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage0CutData8 : List Cut := (bittt_node_rpmpmmpppmmmmmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpppmmmmmStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (900337) 1000000)), ((mkRat (108207) 250000), (mkRat (427121) 500000)), ((mkRat (54429) 500000), (mkRat (16381) 62500)), ((mkRat (51647) 500000), (mkRat (395573) 1000000)), ((mkRat (229667) 1000000), (mkRat (295603) 500000)), ((mkRat (116621) 1000000), (mkRat (204769) 500000)), ((mkRat (121231) 500000), (mkRat (309887) 500000)), ((mkRat (73367) 200000), (mkRat (652597) 1000000)), ((mkRat (88859) 125000), 1), ((mkRat (96423) 125000), (mkRat (220079) 250000)), ((mkRat (282901) 500000), (mkRat (17589) 20000)), ((mkRat (177419) 200000), 1), ((mkRat (108171) 200000), (mkRat (172511) 200000)), ((mkRat (378671) 1000000), (mkRat (147163) 200000))]
theorem bittt_node_rpmpmmpppmmmmmStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage0CutBox7 bittt_node_rpmpmmpppmmmmmStage0CutData8 = some bittt_node_rpmpmmpppmmmmmStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage0CutData9 : List Cut := (bittt_node_rpmpmmpppmmmmmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpppmmmmmStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (112513) 125000)), ((mkRat (108207) 250000), (mkRat (427121) 500000)), ((mkRat (54429) 500000), (mkRat (16381) 62500)), ((mkRat (51647) 500000), (mkRat (395573) 1000000)), ((mkRat (229667) 1000000), (mkRat (36761) 62500)), ((mkRat (116621) 1000000), (mkRat (204769) 500000)), ((mkRat (121231) 500000), (mkRat (123391) 200000)), ((mkRat (73367) 200000), (mkRat (652597) 1000000)), ((mkRat (88859) 125000), 1), ((mkRat (96423) 125000), (mkRat (880179) 1000000)), ((mkRat (282917) 500000), (mkRat (17589) 20000)), ((mkRat (177419) 200000), 1), ((mkRat (108171) 200000), (mkRat (172511) 200000)), ((mkRat (378671) 1000000), (mkRat (147163) 200000))]
theorem bittt_node_rpmpmmpppmmmmmStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage0CutBox8 bittt_node_rpmpmmpppmmmmmStage0CutData9 = some bittt_node_rpmpmmpppmmmmmStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage0CutData10 : List Cut := (bittt_node_rpmpmmpppmmmmmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpppmmmmmStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (112513) 125000)), ((mkRat (108207) 250000), (mkRat (427121) 500000)), ((mkRat (54429) 500000), (mkRat (16381) 62500)), ((mkRat (51647) 500000), (mkRat (395573) 1000000)), ((mkRat (28853) 125000), (mkRat (36761) 62500)), ((mkRat (118001) 1000000), (mkRat (204769) 500000)), ((mkRat (258269) 1000000), (mkRat (542137) 1000000)), ((mkRat (73367) 200000), (mkRat (652597) 1000000)), ((mkRat (88859) 125000), 1), ((mkRat (96423) 125000), (mkRat (880179) 1000000)), ((mkRat (282917) 500000), (mkRat (17589) 20000)), ((mkRat (177419) 200000), 1), ((mkRat (108171) 200000), (mkRat (859141) 1000000)), ((mkRat (378671) 1000000), (mkRat (147163) 200000))]
theorem bittt_node_rpmpmmpppmmmmmStage0Cut10_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage0CutBox9 bittt_node_rpmpmmpppmmmmmStage0CutData10 = some bittt_node_rpmpmmpppmmmmmStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage0CutData11 : List Cut := (bittt_node_rpmpmmpppmmmmmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpppmmmmmStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (112513) 125000)), ((mkRat (108207) 250000), (mkRat (427121) 500000)), ((mkRat (54429) 500000), (mkRat (16381) 62500)), ((mkRat (51647) 500000), (mkRat (395573) 1000000)), ((mkRat (28853) 125000), (mkRat (36761) 62500)), ((mkRat (118001) 1000000), (mkRat (408613) 1000000)), ((mkRat (258269) 1000000), (mkRat (542137) 1000000)), ((mkRat (369909) 1000000), (mkRat (642327) 1000000)), ((mkRat (88859) 125000), 1), ((mkRat (96423) 125000), (mkRat (880179) 1000000)), ((mkRat (282917) 500000), (mkRat (17589) 20000)), ((mkRat (177419) 200000), 1), ((mkRat (108171) 200000), (mkRat (859141) 1000000)), ((mkRat (388101) 1000000), (mkRat (734391) 1000000))]
theorem bittt_node_rpmpmmpppmmmmmStage0Cut11_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage0CutBox10 bittt_node_rpmpmmpppmmmmmStage0CutData11 = some bittt_node_rpmpmmpppmmmmmStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage0CutData12 : List Cut := (bittt_node_rpmpmmpppmmmmmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpppmmmmmStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (112513) 125000)), ((mkRat (108207) 250000), (mkRat (427121) 500000)), ((mkRat (54429) 500000), (mkRat (16381) 62500)), ((mkRat (51647) 500000), (mkRat (97947) 250000)), ((mkRat (28853) 125000), (mkRat (36761) 62500)), ((mkRat (118001) 1000000), (mkRat (408613) 1000000)), ((mkRat (258269) 1000000), (mkRat (542137) 1000000)), ((mkRat (369909) 1000000), (mkRat (642327) 1000000)), ((mkRat (712441) 1000000), 1), ((mkRat (96423) 125000), (mkRat (880179) 1000000)), ((mkRat (282917) 500000), (mkRat (219857) 250000)), ((mkRat (111401) 125000), 1), ((mkRat (67763) 125000), (mkRat (859141) 1000000)), ((mkRat (388101) 1000000), (mkRat (734391) 1000000))]
theorem bittt_node_rpmpmmpppmmmmmStage0Cut12_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage0CutBox11 bittt_node_rpmpmmpppmmmmmStage0CutData12 = some bittt_node_rpmpmmpppmmmmmStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage0CutData13 : List Cut := (bittt_node_rpmpmmpppmmmmmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmpppmmmmmStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (112513) 125000)), ((mkRat (432901) 1000000), (mkRat (427121) 500000)), ((mkRat (27217) 250000), (mkRat (130663) 500000)), ((mkRat (103321) 1000000), (mkRat (97947) 250000)), ((mkRat (28853) 125000), (mkRat (36761) 62500)), ((mkRat (118001) 1000000), (mkRat (408613) 1000000)), ((mkRat (258269) 1000000), (mkRat (542137) 1000000)), ((mkRat (369909) 1000000), (mkRat (642327) 1000000)), ((mkRat (712441) 1000000), 1), ((mkRat (385781) 500000), (mkRat (880179) 1000000)), ((mkRat (282917) 500000), (mkRat (219857) 250000)), ((mkRat (111401) 125000), 1), ((mkRat (67763) 125000), (mkRat (859141) 1000000)), ((mkRat (388101) 1000000), (mkRat (734391) 1000000))]
theorem bittt_node_rpmpmmpppmmmmmStage0Cut13_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage0CutBox12 bittt_node_rpmpmmpppmmmmmStage0CutData13 = some bittt_node_rpmpmmpppmmmmmStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage0CutData14 : List Cut := (bittt_node_rpmpmmpppmmmmmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmpppmmmmmStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (448347) 500000)), ((mkRat (217179) 500000), (mkRat (853159) 1000000)), ((mkRat (27217) 250000), (mkRat (130663) 500000)), ((mkRat (103321) 1000000), (mkRat (97947) 250000)), ((mkRat (28853) 125000), (mkRat (36761) 62500)), ((mkRat (118001) 1000000), (mkRat (408613) 1000000)), ((mkRat (258269) 1000000), (mkRat (542137) 1000000)), ((mkRat (369909) 1000000), (mkRat (642327) 1000000)), ((mkRat (712441) 1000000), 1), ((mkRat (385781) 500000), (mkRat (880179) 1000000)), ((mkRat (113317) 200000), (mkRat (219857) 250000)), ((mkRat (111401) 125000), 1), ((mkRat (67763) 125000), (mkRat (428929) 500000)), ((mkRat (388101) 1000000), (mkRat (734391) 1000000))]
theorem bittt_node_rpmpmmpppmmmmmStage0Cut14_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage0CutBox13 bittt_node_rpmpmmpppmmmmmStage0CutData14 = some bittt_node_rpmpmmpppmmmmmStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage0CutData15 : List Cut := (bittt_node_rpmpmmpppmmmmmStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmmpppmmmmmStage0CutBox15 : Box := [((mkRat (347) 500), (mkRat (448347) 500000)), ((mkRat (217179) 500000), (mkRat (853159) 1000000)), ((mkRat (27217) 250000), (mkRat (130663) 500000)), ((mkRat (103321) 1000000), (mkRat (97947) 250000)), ((mkRat (115569) 500000), (mkRat (36761) 62500)), ((mkRat (118129) 1000000), (mkRat (408613) 1000000)), ((mkRat (260469) 1000000), (mkRat (132371) 250000)), ((mkRat (369909) 1000000), (mkRat (638201) 1000000)), ((mkRat (712441) 1000000), 1), ((mkRat (385781) 500000), (mkRat (880179) 1000000)), ((mkRat (113317) 200000), (mkRat (219857) 250000)), ((mkRat (111401) 125000), 1), ((mkRat (67763) 125000), (mkRat (428929) 500000)), ((mkRat (388101) 1000000), (mkRat (734391) 1000000))]
theorem bittt_node_rpmpmmpppmmmmmStage0Cut15_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage0CutBox14 bittt_node_rpmpmmpppmmmmmStage0CutData15 = some bittt_node_rpmpmmpppmmmmmStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage0CutData16 : List Cut := (bittt_node_rpmpmmpppmmmmmStage0.coordinate.updates.drop 75).take 5
def bittt_node_rpmpmmpppmmmmmStage0CutBox16 : Box := [((mkRat (347) 500), (mkRat (448347) 500000)), ((mkRat (217179) 500000), (mkRat (853159) 1000000)), ((mkRat (27217) 250000), (mkRat (130663) 500000)), ((mkRat (103321) 1000000), (mkRat (97947) 250000)), ((mkRat (115569) 500000), (mkRat (36761) 62500)), ((mkRat (118129) 1000000), (mkRat (405613) 1000000)), ((mkRat (260469) 1000000), (mkRat (132371) 250000)), ((mkRat (370151) 1000000), (mkRat (638201) 1000000)), ((mkRat (712441) 1000000), 1), ((mkRat (385781) 500000), (mkRat (880179) 1000000)), ((mkRat (113317) 200000), (mkRat (219857) 250000)), ((mkRat (111401) 125000), 1), ((mkRat (542511) 1000000), (mkRat (428929) 500000)), ((mkRat (194121) 500000), (mkRat (146561) 200000))]
theorem bittt_node_rpmpmmpppmmmmmStage0Cut16_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage0CutBox15 bittt_node_rpmpmmpppmmmmmStage0CutData16 = some bittt_node_rpmpmmpppmmmmmStage0CutBox16 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage0CutData17 : List Cut := (bittt_node_rpmpmmpppmmmmmStage0.coordinate.updates.drop 80).take 2
def bittt_node_rpmpmmpppmmmmmStage0CutBox17 : Box := [((mkRat (347) 500), (mkRat (448347) 500000)), ((mkRat (217179) 500000), (mkRat (853159) 1000000)), ((mkRat (27217) 250000), (mkRat (130663) 500000)), ((mkRat (103321) 1000000), (mkRat (97947) 250000)), ((mkRat (115569) 500000), (mkRat (36761) 62500)), ((mkRat (118129) 1000000), (mkRat (405613) 1000000)), ((mkRat (260469) 1000000), (mkRat (132371) 250000)), ((mkRat (370151) 1000000), (mkRat (638201) 1000000)), ((mkRat (35623) 50000), 1), ((mkRat (385781) 500000), (mkRat (880179) 1000000)), ((mkRat (113317) 200000), (mkRat (219857) 250000)), ((mkRat (89139) 100000), 1), ((mkRat (542511) 1000000), (mkRat (428929) 500000)), ((mkRat (194121) 500000), (mkRat (146561) 200000))]
theorem bittt_node_rpmpmmpppmmmmmStage0Cut17_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage0CutBox16 bittt_node_rpmpmmpppmmmmmStage0CutData17 = some bittt_node_rpmpmmpppmmmmmStage0CutBox17 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0.coordinate.updates = some bittt_node_rpmpmmpppmmmmmStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmmmmmStage0CutData1 ++ (bittt_node_rpmpmmpppmmmmmStage0CutData2 ++ (bittt_node_rpmpmmpppmmmmmStage0CutData3 ++ (bittt_node_rpmpmmpppmmmmmStage0CutData4 ++ (bittt_node_rpmpmmpppmmmmmStage0CutData5 ++ (bittt_node_rpmpmmpppmmmmmStage0CutData6 ++ (bittt_node_rpmpmmpppmmmmmStage0CutData7 ++ (bittt_node_rpmpmmpppmmmmmStage0CutData8 ++ (bittt_node_rpmpmmpppmmmmmStage0CutData9 ++ (bittt_node_rpmpmmpppmmmmmStage0CutData10 ++ (bittt_node_rpmpmmpppmmmmmStage0CutData11 ++ (bittt_node_rpmpmmpppmmmmmStage0CutData12 ++ (bittt_node_rpmpmmpppmmmmmStage0CutData13 ++ (bittt_node_rpmpmmpppmmmmmStage0CutData14 ++ (bittt_node_rpmpmmpppmmmmmStage0CutData15 ++ (bittt_node_rpmpmmpppmmmmmStage0CutData16 ++ (bittt_node_rpmpmmpppmmmmmStage0CutData17))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmmmmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmmmmmStage0CutBox17 = bittt_node_rpmpmmpppmmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage0Input updates = some bittt_node_rpmpmmpppmmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage0Cut15_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage0Cut16_checked (bittt_node_rpmpmmpppmmmmmStage0Cut17_checked))))))))))))))))))

theorem bittt_node_rpmpmmpppmmmmmStage0Coordinate_checked :
    bittt_node_rpmpmmpppmmmmmStage0.coordinate.check .bittt bittt_node_rpmpmmpppmmmmmStage0Input bittt_node_rpmpmmpppmmmmmStage0Facts6 bittt_node_rpmpmmpppmmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmmmmStage0Factors_checked bittt_node_rpmpmmpppmmmmmStage0Cuts_checked

theorem bittt_node_rpmpmmpppmmmmmStage0_checked : bittt_node_rpmpmmpppmmmmmStage0.check .bittt bittt_node_rpmpmmpppmmmmmStage0Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmmmmStage0Signs_checked bittt_node_rpmpmmpppmmmmmStage0Area_checked (bittt_node_rpmpmmpppmmmmmStage0Records_eq ▸ bittt_node_rpmpmmpppmmmmmStage0Coordinate_checked)

def bittt_node_rpmpmmpppmmmmmStage1Input : Box := [((mkRat (347) 500), (mkRat (448347) 500000)), ((mkRat (217179) 500000), (mkRat (853159) 1000000)), ((mkRat (27217) 250000), (mkRat (130663) 500000)), ((mkRat (103321) 1000000), (mkRat (97947) 250000)), ((mkRat (115569) 500000), (mkRat (36761) 62500)), ((mkRat (118129) 1000000), (mkRat (405613) 1000000)), ((mkRat (260469) 1000000), (mkRat (132371) 250000)), ((mkRat (370151) 1000000), (mkRat (638201) 1000000)), ((mkRat (35623) 50000), 1), ((mkRat (385781) 500000), (mkRat (880179) 1000000)), ((mkRat (113317) 200000), (mkRat (219857) 250000)), ((mkRat (89139) 100000), 1), ((mkRat (542511) 1000000), (mkRat (428929) 500000)), ((mkRat (194121) 500000), (mkRat (146561) 200000))]

def bittt_node_rpmpmmpppmmmmmStage1Facts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))

def bittt_node_rpmpmmpppmmmmmStage1SignData1 : List SignStep := (bittt_node_rpmpmmpppmmmmmStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmmmStage1Facts1 : List SFact := bittt_node_rpmpmmpppmmmmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmmStage1Facts0
theorem bittt_node_rpmpmmpppmmmmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts0 bittt_node_rpmpmmpppmmmmmStage1SignData1 = some bittt_node_rpmpmmpppmmmmmStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage1SignData2 : List SignStep := (bittt_node_rpmpmmpppmmmmmStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmmmStage1Facts2 : List SFact := bittt_node_rpmpmmpppmmmmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmmStage1Facts1
theorem bittt_node_rpmpmmpppmmmmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts1 bittt_node_rpmpmmpppmmmmmStage1SignData2 = some bittt_node_rpmpmmpppmmmmmStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage1SignData3 : List SignStep := (bittt_node_rpmpmmpppmmmmmStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmmmStage1Facts3 : List SFact := bittt_node_rpmpmmpppmmmmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmmStage1Facts2
theorem bittt_node_rpmpmmpppmmmmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts2 bittt_node_rpmpmmpppmmmmmStage1SignData3 = some bittt_node_rpmpmmpppmmmmmStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage1SignData4 : List SignStep := (bittt_node_rpmpmmpppmmmmmStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmmmStage1Facts4 : List SFact := bittt_node_rpmpmmpppmmmmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmmStage1Facts3
theorem bittt_node_rpmpmmpppmmmmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts3 bittt_node_rpmpmmpppmmmmmStage1SignData4 = some bittt_node_rpmpmmpppmmmmmStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage1SignData5 : List SignStep := (bittt_node_rpmpmmpppmmmmmStage1.signs.drop 32).take 8
def bittt_node_rpmpmmpppmmmmmStage1Facts5 : List SFact := bittt_node_rpmpmmpppmmmmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmmStage1Facts4
theorem bittt_node_rpmpmmpppmmmmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts4 bittt_node_rpmpmmpppmmmmmStage1SignData5 = some bittt_node_rpmpmmpppmmmmmStage1Facts5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage1SignData6 : List SignStep := (bittt_node_rpmpmmpppmmmmmStage1.signs.drop 40).take 1
def bittt_node_rpmpmmpppmmmmmStage1Facts6 : List SFact := bittt_node_rpmpmmpppmmmmmStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmmStage1Facts5
theorem bittt_node_rpmpmmpppmmmmmStage1Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts5 bittt_node_rpmpmmpppmmmmmStage1SignData6 = some bittt_node_rpmpmmpppmmmmmStage1Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts0 bittt_node_rpmpmmpppmmmmmStage1.signs = some bittt_node_rpmpmmpppmmmmmStage1Facts6 := by
  let chunks := bittt_node_rpmpmmpppmmmmmStage1SignData1 ++ (bittt_node_rpmpmmpppmmmmmStage1SignData2 ++ (bittt_node_rpmpmmpppmmmmmStage1SignData3 ++ (bittt_node_rpmpmmpppmmmmmStage1SignData4 ++ (bittt_node_rpmpmmpppmmmmmStage1SignData5 ++ (bittt_node_rpmpmmpppmmmmmStage1SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts0 steps = some bittt_node_rpmpmmpppmmmmmStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmmmStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmmStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmmStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmmStage1Signs4_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmmStage1Signs5_checked (bittt_node_rpmpmmpppmmmmmStage1Signs6_checked))))))

theorem bittt_node_rpmpmmpppmmmmmStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Seeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Seeds7_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Seeds8_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmStage1.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Seeds_checked : bittt_node_rpmpmmpppmmmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmmStage1Seeds0_checked, bittt_node_rpmpmmpppmmmmmStage1Seeds1_checked, bittt_node_rpmpmmpppmmmmmStage1Seeds2_checked, bittt_node_rpmpmmpppmmmmmStage1Seeds3_checked, bittt_node_rpmpmmpppmmmmmStage1Seeds4_checked, bittt_node_rpmpmmpppmmmmmStage1Seeds5_checked, bittt_node_rpmpmmpppmmmmmStage1Seeds6_checked, bittt_node_rpmpmmpppmmmmmStage1Seeds7_checked, bittt_node_rpmpmmpppmmmmmStage1Seeds8_checked]

def bittt_node_rpmpmmpppmmmmmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (40102443) 250000000))⟩,
    ⟨16, true, ((mkRat (90382743) 500000000))⟩,
    ⟨17, true, ((mkRat (12361181) 25000000))⟩,
    ⟨19, true, ((mkRat (188251317) 500000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨28, true, ((mkRat (19359118881) 50000000000))⟩,
    ⟨34, true, ((mkRat (112201951139) 125000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (279) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (91904107487) 250000000000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (132034228799) 250000000000))⟩,
    ⟨129, true, ((mkRat (279) 1000))⟩,
    ⟨134, true, ((mkRat (21119107141) 125000000000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (8867149457) 25000000000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (382511278173) 500000000000))⟩,
    ⟨13, false, ((mkRat (448347) 500000))⟩,
    ⟨18, false, ((mkRat (98572226379) 125000000000))⟩,
    ⟨26, false, ((mkRat (544486926959) 1000000000000))⟩,
    ⟨34, false, ((mkRat (247187912343) 250000000000))⟩,
    ⟨36, false, ((mkRat (152461065227) 250000000000))⟩,
    ⟨37, false, ((mkRat (10032686309) 12500000000))⟩,
    ⟨38, false, ((mkRat (46915851211) 50000000000))⟩,
    ⟨48, false, ((mkRat (78732869381) 100000000000))⟩,
    ⟨49, false, ((mkRat (408872224159) 500000000000))⟩,
    ⟨128, false, ((mkRat (438357127343) 500000000000))⟩,
    ⟨135, false, ((mkRat (39481706951) 62500000000))⟩,
    ⟨137, false, ((mkRat (771311) 1000000))⟩,
    ⟨345, false, ((mkRat (696340111751) 1000000000000))⟩,
    ⟨347, false, ((mkRat (691618376169) 1000000000000))⟩,
    ⟨348, false, ((mkRat (172903445781) 250000000000))⟩,
    ⟨12, true, ((mkRat (346409) 1000000))⟩,
    ⟨39, false, ((mkRat (123323) 200000))⟩,
    ⟨15, true, ((mkRat (10091) 62500))⟩,
    ⟨45, true, ((mkRat (177461) 1000000))⟩,
    ⟨57, true, ((mkRat (59349) 500000))⟩,
    ⟨58, true, ((mkRat (59349) 500000))⟩,
    ⟨345, true, ((mkRat (296809) 1000000))⟩,
    ⟨346, true, ((mkRat (2276) 15625))⟩,
    ⟨139, true, ((mkRat (2259) 20000))⟩,
    ⟨347, true, ((mkRat (7383) 25000))⟩,
    ⟨379, true, ((mkRat (96437) 1000000))⟩,
    ⟨46, true, ((mkRat (157003) 1000000))⟩,
    ⟨78, true, ((mkRat (28659) 200000))⟩,
    ⟨236, true, ((mkRat (160411) 1000000))⟩,
    ⟨356, true, ((mkRat (27799) 200000))⟩,
    ⟨359, true, ((mkRat (101749) 1000000))⟩,
    ⟨67, true, ((mkRat (10797) 100000))⟩,
    ⟨468, true, ((mkRat (29541) 250000))⟩,
    ⟨167, true, ((mkRat (38461) 250000))⟩,
    ⟨168, true, ((mkRat (5701) 40000))⟩,
    ⟨258, true, ((mkRat (81281) 500000))⟩,
    ⟨89, true, ((mkRat (44371) 250000))⟩,
    ⟨467, true, ((mkRat (126597) 1000000))⟩,
    ⟨489, true, ((mkRat (49089) 500000))⟩,
    ⟨156, true, ((mkRat (94241) 1000000))⟩,
    ⟨567, true, ((mkRat (99229) 1000000))⟩,
    ⟨479, true, ((mkRat (145293) 1000000))⟩,
    ⟨18, true, ((mkRat (41629) 100000))⟩,
    ⟨49, true, ((mkRat (187) 500))⟩,
    ⟨36, true, ((mkRat (64999) 200000))⟩,
    ⟨39, true, ((mkRat (287749) 1000000))⟩,
    ⟨39, false, ((mkRat (306589) 500000))⟩,
    ⟨47, true, ((mkRat (39157) 100000))⟩,
    ⟨48, true, ((mkRat (368167) 1000000))⟩,
    ⟨123, true, ((mkRat (346411) 1000000))⟩,
    ⟨135, true, ((mkRat (81559) 250000))⟩,
    ⟨157, true, ((mkRat (173657) 500000))⟩,
    ⟨159, true, ((mkRat (280241) 1000000))⟩,
    ⟨345, true, ((mkRat (377659) 1000000))⟩,
    ⟨347, true, ((mkRat (33473) 100000))⟩,
    ⟨348, true, ((mkRat (142089) 500000))⟩,
    ⟨578, true, ((mkRat (55649) 500000))⟩,
    ⟨346, true, ((mkRat (15433) 100000))⟩,
    ⟨467, true, ((mkRat (21587) 125000))⟩,
    ⟨468, true, ((mkRat (80039) 500000))⟩,
    ⟨567, true, ((mkRat (140469) 1000000))⟩,
    ⟨569, true, ((mkRat (57541) 500000))⟩,
    ⟨359, true, ((mkRat (126263) 1000000))⟩,
    ⟨357, true, ((mkRat (296561) 1000000))⟩,
    ⟨678, true, ((mkRat (2017) 20000))⟩,
    ⟨358, false, ((mkRat (680051) 1000000))⟩,
    ⟨189, true, ((mkRat (81083) 500000))⟩,
    ⟨489, true, ((mkRat (74107) 500000))⟩,
    ⟨689, true, ((mkRat (58683) 500000))⟩,
    ⟨149, true, ((mkRat (53683) 500000))⟩,
    ⟨379, true, ((mkRat (12163) 125000))⟩,
    ⟨15, true, ((mkRat (162361) 1000000))⟩,
    ⟨45, true, ((mkRat (6027) 31250))⟩,
    ⟨58, true, ((mkRat (8261) 62500))⟩,
    ⟨135, false, ((mkRat (303781) 500000))⟩,
    ⟨345, false, ((mkRat (674721) 1000000))⟩,
    ⟨469, true, ((mkRat (124757) 1000000))⟩,
    ⟨16, true, ((mkRat (191703) 1000000))⟩,
    ⟨46, true, ((mkRat (41959) 250000))⟩,
    ⟨169, true, ((mkRat (101181) 1000000))⟩,
    ⟨69, true, ((mkRat (62363) 500000))⟩,
    ⟨19, true, ((mkRat (41761) 100000))⟩,
    ⟨28, true, ((mkRat (193869) 500000))⟩,
    ⟨39, false, ((mkRat (612311) 1000000))⟩,
    ⟨39, true, ((mkRat (312263) 1000000))⟩,
    ⟨47, true, ((mkRat (224251) 500000))⟩,
    ⟨48, true, ((mkRat (210457) 500000))⟩,
    ⟨49, true, ((mkRat (417319) 1000000))⟩,
    ⟨345, true, ((mkRat (15453) 40000))⟩,
    ⟨348, true, ((mkRat (167107) 500000))⟩,
    ⟨368, true, ((mkRat (151683) 500000))⟩,
    ⟨457, true, ((mkRat (81233) 200000))⟩,
    ⟨459, true, ((mkRat (332839) 1000000))⟩,
    ⟨45, true, ((mkRat (199717) 1000000))⟩,
    ⟨57, true, ((mkRat (29883) 250000))⟩,
    ⟨58, true, ((mkRat (33091) 250000))⟩,
    ⟨67, true, ((mkRat (7401) 62500))⟩,
    ⟨139, true, ((mkRat (59317) 500000))⟩,
    ⟨359, true, ((mkRat (65377) 500000))⟩,
    ⟨347, true, ((mkRat (336157) 1000000))⟩,
    ⟨379, true, ((mkRat (49867) 500000))⟩,
    ⟨46, true, ((mkRat (42351) 250000))⟩,
    ⟨78, true, ((mkRat (153629) 1000000))⟩,
    ⟨236, true, ((mkRat (168427) 1000000))⟩,
    ⟨356, true, ((mkRat (76777) 500000))⟩,
    ⟨167, true, ((mkRat (43159) 250000))⟩,
    ⟨168, true, ((mkRat (33933) 200000))⟩,
    ⟨258, true, ((mkRat (83139) 500000))⟩,
    ⟨89, true, ((mkRat (93149) 500000))⟩,
    ⟨156, true, ((mkRat (9561) 100000))⟩,
    ⟨479, true, ((mkRat (16683) 100000))⟩,
    ⟨18, true, ((mkRat (14199) 31250))⟩,
    ⟨36, true, ((mkRat (169777) 500000))⟩,
    ⟨39, true, ((mkRat (158377) 500000))⟩,
    ⟨39, false, ((mkRat (609881) 1000000))⟩,
    ⟨47, true, ((mkRat (115129) 250000))⟩,
    ⟨48, true, ((mkRat (211241) 500000))⟩,
    ⟨49, true, ((mkRat (418887) 1000000))⟩,
    ⟨123, true, ((mkRat (354427) 1000000))⟩,
    ⟨138, true, ((mkRat (1869) 5000))⟩,
    ⟨345, true, ((mkRat (100221) 250000))⟩,
    ⟨347, true, ((mkRat (89891) 250000))⟩,
    ⟨346, true, ((mkRat (157073) 1000000))⟩,
    ⟨467, true, ((mkRat (37621) 200000))⟩,
    ⟨468, true, ((mkRat (8937) 50000))⟩,
    ⟨45, false, ((mkRat (123717) 250000))⟩,
    ⟨357, true, ((mkRat (157599) 500000))⟩,
    ⟨359, true, ((mkRat (137173) 1000000))⟩,
    ⟨578, true, ((mkRat (117581) 1000000))⟩,
    ⟨678, true, ((mkRat (102631) 1000000))⟩,
    ⟨358, false, ((mkRat (169769) 250000))⟩,
    ⟨189, true, ((mkRat (4261) 25000))⟩,
    ⟨489, true, ((mkRat (161891) 1000000))⟩,
    ⟨689, true, ((mkRat (15147) 125000))⟩,
    ⟨149, true, ((mkRat (1351) 12500))⟩,
    ⟨379, true, ((mkRat (100179) 1000000))⟩,
    ⟨15, true, ((mkRat (42377) 250000))⟩,
    ⟨45, true, ((mkRat (200751) 1000000))⟩,
    ⟨57, true, ((mkRat (15001) 125000))⟩,
    ⟨58, true, ((mkRat (26847) 200000))⟩,
    ⟨135, false, ((mkRat (605133) 1000000))⟩,
    ⟨345, false, ((mkRat (10516) 15625))⟩,
    ⟨567, true, ((mkRat (152219) 1000000))⟩,
    ⟨569, true, ((mkRat (12133) 100000))⟩,
    ⟨469, true, ((mkRat (66843) 500000))⟩,
    ⟨16, true, ((mkRat (193903) 1000000))⟩,
    ⟨46, true, ((mkRat (85443) 500000))⟩,
    ⟨368, false, ((mkRat (593119) 1000000))⟩,
    ⟨169, true, ((mkRat (25927) 250000))⟩,
    ⟨69, true, ((mkRat (25353) 200000))⟩,
    ⟨149, true, ((mkRat (108517) 1000000))⟩,
    ⟨36, false, ((mkRat (609791) 1000000))⟩,
    ⟨19, true, ((mkRat (53047) 125000))⟩,
    ⟨28, true, ((mkRat (393513) 1000000))⟩,
    ⟨39, false, ((mkRat (152359) 250000))⟩,
    ⟨39, true, ((mkRat (323173) 1000000))⟩,
    ⟨47, true, ((mkRat (477407) 1000000))⟩,
    ⟨48, true, ((mkRat (221313) 500000))⟩,
    ⟨49, true, ((mkRat (431337) 1000000))⟩,
    ⟨345, true, ((mkRat (403627) 1000000))⟩,
    ⟨347, true, ((mkRat (360009) 1000000))⟩,
    ⟨348, true, ((mkRat (347891) 1000000))⟩,
    ⟨368, true, ((mkRat (38397) 125000))⟩,
    ⟨457, true, ((mkRat (108331) 250000))⟩,
    ⟨459, true, ((mkRat (21751) 62500))⟩,
    ⟨45, true, ((mkRat (101399) 500000))⟩,
    ⟨57, true, ((mkRat (3753) 31250))⟩,
    ⟨58, true, ((mkRat (134333) 1000000))⟩,
    ⟨67, true, ((mkRat (124379) 1000000))⟩,
    ⟨139, true, ((mkRat (60249) 500000))⟩,
    ⟨379, true, ((mkRat (20163) 200000))⟩,
    ⟨46, true, ((mkRat (42841) 250000))⟩,
    ⟨359, true, ((mkRat (28251) 200000))⟩,
    ⟨78, true, ((mkRat (31503) 200000))⟩,
    ⟨236, true, ((mkRat (170053) 1000000))⟩,
    ⟨356, true, ((mkRat (39113) 250000))⟩,
    ⟨167, true, ((mkRat (180781) 1000000))⟩,
    ⟨168, true, ((mkRat (175133) 1000000))⟩,
    ⟨258, true, ((mkRat (83437) 500000))⟩,
    ⟨89, true, ((mkRat (9433) 50000))⟩,
    ⟨156, true, ((mkRat (95883) 1000000))⟩,
    ⟨479, true, ((mkRat (171003) 1000000))⟩,
    ⟨18, true, ((mkRat (115509) 250000))⟩,
    ⟨36, true, ((mkRat (85613) 250000))⟩,
    ⟨39, true, ((mkRat (65451) 200000))⟩,
    ⟨39, false, ((mkRat (761) 1250))⟩,
    ⟨47, true, ((mkRat (60481) 125000))⟩,
    ⟨48, true, ((mkRat (13847) 31250))⟩,
    ⟨49, true, ((mkRat (86363) 200000))⟩,
    ⟨123, true, ((mkRat (356053) 1000000))⟩,
    ⟨138, true, ((mkRat (191969) 500000))⟩,
    ⟨345, true, ((mkRat (16261) 40000))⟩,
    ⟨347, true, ((mkRat (182409) 500000))⟩,
    ⟨346, true, ((mkRat (157619) 1000000))⟩,
    ⟨467, true, ((mkRat (38463) 200000))⟩,
    ⟨468, true, ((mkRat (46107) 250000))⟩,
    ⟨469, true, ((mkRat (26813) 200000))⟩,
    ⟨45, false, ((mkRat (489227) 1000000))⟩,
    ⟨357, true, ((mkRat (319651) 1000000))⟩,
    ⟨359, true, ((mkRat (71649) 500000))⟩,
    ⟨578, true, ((mkRat (4781) 40000))⟩,
    ⟨678, true, ((mkRat (25821) 250000))⟩,
    ⟨358, false, ((mkRat (42401) 62500))⟩,
    ⟨189, true, ((mkRat (34613) 200000))⟩,
    ⟨489, true, ((mkRat (16651) 100000))⟩,
    ⟨689, true, ((mkRat (12201) 100000))⟩,
    ⟨379, true, ((mkRat (5061) 50000))⟩,
    ⟨15, true, ((mkRat (85421) 500000))⟩,
    ⟨45, true, ((mkRat (203083) 1000000))⟩,
    ⟨57, true, ((mkRat (120221) 1000000))⟩,
    ⟨58, true, ((mkRat (67417) 500000))⟩,
    ⟨135, false, ((mkRat (60433) 100000))⟩,
    ⟨345, false, ((mkRat (672463) 1000000))⟩,
    ⟨567, true, ((mkRat (78377) 500000))⟩,
    ⟨569, true, ((mkRat (61561) 500000))⟩,
    ⟨678, true, ((mkRat (12947) 125000))⟩,
    ⟨469, true, ((mkRat (136261) 1000000))⟩,
    ⟨16, true, ((mkRat (97181) 500000))⟩,
    ⟨46, true, ((mkRat (85869) 500000))⟩,
    ⟨368, false, ((mkRat (74109) 125000))⟩,
    ⟨169, true, ((mkRat (104803) 1000000))⟩,
    ⟨69, true, ((mkRat (25439) 200000))⟩,
    ⟨149, true, ((mkRat (10863) 100000))⟩,
    ⟨36, false, ((mkRat (152333) 250000))⟩,
    ⟨19, true, ((mkRat (10659) 25000))⟩,
    ⟨28, true, ((mkRat (98677) 250000))⟩,
    ⟨357, false, ((mkRat (294697) 500000))⟩,
    ⟨39, false, ((mkRat (121679) 200000))⟩,
    ⟨39, true, ((mkRat (164649) 500000))⟩,
    ⟨47, true, ((mkRat (30527) 62500))⟩,
    ⟨48, true, ((mkRat (224583) 500000))⟩,
    ⟨49, true, ((mkRat (217597) 500000))⟩,
    ⟨345, true, ((mkRat (407071) 1000000))⟩,
    ⟨347, true, ((mkRat (365223) 1000000))⟩,
    ⟨348, true, ((mkRat (35251) 100000))⟩,
    ⟨368, true, ((mkRat (30801) 100000))⟩,
    ⟨457, true, ((mkRat (442069) 1000000))⟩,
    ⟨459, true, ((mkRat (352383) 1000000))⟩,
    ⟨45, true, ((mkRat (101867) 500000))⟩,
    ⟨57, true, ((mkRat (120301) 1000000))⟩,
    ⟨58, true, ((mkRat (33731) 250000))⟩,
    ⟨67, true, ((mkRat (1973) 15625))⟩,
    ⟨139, true, ((mkRat (24309) 200000))⟩,
    ⟨379, true, ((mkRat (50711) 500000))⟩,
    ⟨359, true, ((mkRat (144369) 1000000))⟩,
    ⟨78, true, ((mkRat (79499) 500000))⟩,
    ⟨236, true, ((mkRat (85193) 500000))⟩,
    ⟨356, true, ((mkRat (15707) 100000))⟩,
    ⟨167, true, ((mkRat (18301) 100000))⟩,
    ⟨168, true, ((mkRat (176817) 1000000))⟩,
    ⟨258, true, ((mkRat (167127) 1000000))⟩,
    ⟨89, true, ((mkRat (4737) 25000))⟩,
    ⟨46, true, ((mkRat (86011) 500000))⟩,
    ⟨156, true, ((mkRat (95941) 1000000))⟩,
    ⟨479, true, ((mkRat (86227) 500000))⟩,
    ⟨18, true, ((mkRat (464179) 1000000))⟩,
    ⟨36, true, ((mkRat (34307) 100000))⟩,
    ⟨39, true, ((mkRat (330369) 1000000))⟩,
    ⟨39, false, ((mkRat (608193) 1000000))⟩,
    ⟨47, true, ((mkRat (490609) 1000000))⟩,
    ⟨48, true, ((mkRat (8989) 20000))⟩,
    ⟨49, true, ((mkRat (217739) 500000))⟩,
    ⟨123, true, ((mkRat (178193) 500000))⟩,
    ⟨138, true, ((mkRat (38761) 100000))⟩,
    ⟨345, true, ((mkRat (407689) 1000000))⟩,
    ⟨347, true, ((mkRat (91719) 250000))⟩,
    ⟨346, true, ((mkRat (31547) 200000))⟩,
    ⟨467, true, ((mkRat (193601) 1000000))⟩,
    ⟨468, true, ((mkRat (93109) 500000))⟩,
    ⟨357, true, ((mkRat (160331) 500000))⟩,
    ⟨359, true, ((mkRat (144967) 1000000))⟩,
    ⟨578, true, ((mkRat (30053) 250000))⟩,
    ⟨358, false, ((mkRat (678177) 1000000))⟩,
    ⟨189, true, ((mkRat (4351) 25000))⟩,
    ⟨489, true, ((mkRat (10507) 62500))⟩,
    ⟨689, true, ((mkRat (61133) 500000))⟩,
    ⟨379, true, ((mkRat (12691) 125000))⟩,
    ⟨15, true, ((mkRat (42829) 250000))⟩,
    ⟨45, true, ((mkRat (40769) 200000))⟩,
    ⟨57, true, ((mkRat (120341) 1000000))⟩,
    ⟨58, true, ((mkRat (67547) 500000))⟩,
    ⟨135, false, ((mkRat (301939) 500000))⟩,
    ⟨345, false, ((mkRat (672147) 1000000))⟩,
    ⟨567, true, ((mkRat (7913) 50000))⟩,
    ⟨569, true, ((mkRat (61819) 500000))⟩,
    ⟨678, true, ((mkRat (103997) 1000000))⟩,
    ⟨469, true, ((mkRat (137011) 1000000))⟩,
    ⟨16, true, ((mkRat (97267) 500000))⟩,
    ⟨46, true, ((mkRat (172033) 1000000))⟩,
    ⟨368, false, ((mkRat (9262) 15625))⟩,
    ⟨169, true, ((mkRat (105103) 1000000))⟩,
    ⟨69, true, ((mkRat (31823) 250000))⟩,
    ⟨149, true, ((mkRat (54333) 500000))⟩,
    ⟨36, false, ((mkRat (15229) 25000))⟩,
    ⟨19, true, ((mkRat (426929) 1000000))⟩,
    ⟨28, true, ((mkRat (395221) 1000000))⟩,
    ⟨357, false, ((mkRat (294637) 500000))⟩,
    ⟨39, false, ((mkRat (608087) 1000000))⟩,
    ⟨39, true, ((mkRat (330967) 1000000))⟩,
    ⟨47, true, ((mkRat (245953) 500000))⟩,
    ⟨48, true, ((mkRat (451251) 1000000))⟩,
    ⟨49, true, ((mkRat (27271) 62500))⟩,
    ⟨345, true, ((mkRat (81561) 200000))⟩,
    ⟨347, true, ((mkRat (183491) 500000))⟩,
    ⟨348, true, ((mkRat (5533) 15625))⟩,
    ⟨368, true, ((mkRat (154133) 500000))⟩,
    ⟨457, true, ((mkRat (444861) 1000000))⟩,
    ⟨459, true, ((mkRat (353649) 1000000))⟩,
    ⟨45, true, ((mkRat (51003) 250000))⟩,
    ⟨57, true, ((mkRat (60181) 500000))⟩,
    ⟨58, true, ((mkRat (67559) 500000))⟩,
    ⟨67, true, ((mkRat (63459) 500000))⟩,
    ⟨139, true, ((mkRat (12183) 100000))⟩,
    ⟨359, true, ((mkRat (36313) 250000))⟩,
    ⟨379, true, ((mkRat (25397) 250000))⟩,
    ⟨78, true, ((mkRat (31893) 200000))⟩,
    ⟨236, true, ((mkRat (34097) 200000))⟩,
    ⟨356, true, ((mkRat (4913) 31250))⟩,
    ⟨167, true, ((mkRat (91873) 500000))⟩,
    ⟨168, true, ((mkRat (17739) 100000))⟩,
    ⟨258, true, ((mkRat (167213) 1000000))⟩,
    ⟨89, true, ((mkRat (189759) 1000000))⟩,
    ⟨46, true, ((mkRat (1723) 10000))⟩,
    ⟨156, true, ((mkRat (19191) 200000))⟩,
    ⟨479, true, ((mkRat (86459) 500000))⟩,
    ⟨18, true, ((mkRat (116231) 250000))⟩,
    ⟨36, true, ((mkRat (21451) 62500))⟩,
    ⟨39, true, ((mkRat (82813) 250000))⟩,
    ⟨39, false, ((mkRat (608027) 1000000))⟩,
    ⟨47, true, ((mkRat (492819) 1000000))⟩,
    ⟨48, true, ((mkRat (225759) 500000))⟩,
    ⟨123, true, ((mkRat (71297) 200000))⟩,
    ⟨138, true, ((mkRat (38887) 100000))⟩,
    ⟨345, true, ((mkRat (407951) 1000000))⟩,
    ⟨347, true, ((mkRat (183753) 500000))⟩,
    ⟨346, true, ((mkRat (157763) 1000000))⟩,
    ⟨467, true, ((mkRat (194019) 1000000))⟩,
    ⟨468, true, ((mkRat (18683) 100000))⟩,
    ⟨357, true, ((mkRat (64181) 200000))⟩,
    ⟨359, true, ((mkRat (145419) 1000000))⟩,
    ⟨578, true, ((mkRat (60211) 500000))⟩,
    ⟨358, false, ((mkRat (135621) 200000))⟩,
    ⟨189, true, ((mkRat (174357) 1000000))⟩,
    ⟨489, true, ((mkRat (168633) 1000000))⟩,
    ⟨689, true, ((mkRat (122481) 1000000))⟩,
    ⟨379, true, ((mkRat (6351) 62500))⟩,
    ⟨15, true, ((mkRat (3429) 20000))⟩,
    ⟨57, true, ((mkRat (60187) 500000))⟩,
    ⟨58, true, ((mkRat (67587) 500000))⟩,
    ⟨135, false, ((mkRat (120751) 200000))⟩,
    ⟨345, false, ((mkRat (672061) 1000000))⟩,
    ⟨567, true, ((mkRat (158713) 1000000))⟩,
    ⟨569, true, ((mkRat (30947) 250000))⟩,
    ⟨678, true, ((mkRat (13017) 125000))⟩,
    ⟨469, true, ((mkRat (34307) 250000))⟩,
    ⟨16, true, ((mkRat (97291) 500000))⟩,
    ⟨368, false, ((mkRat (592737) 1000000))⟩,
    ⟨169, true, ((mkRat (52601) 500000))⟩,
    ⟨69, true, ((mkRat (31829) 250000))⟩,
    ⟨149, true, ((mkRat (54347) 500000))⟩,
    ⟨36, false, ((mkRat (76139) 125000))⟩,
    ⟨19, true, ((mkRat (4271) 10000))⟩,
    ⟨28, true, ((mkRat (395387) 1000000))⟩,
    ⟨357, false, ((mkRat (589241) 1000000))⟩,
    ⟨39, false, ((mkRat (607999) 1000000))⟩,
    ⟨39, true, ((mkRat (331419) 1000000))⟩,
    ⟨47, true, ((mkRat (493237) 1000000))⟩,
    ⟨48, true, ((mkRat (45213) 100000))⟩,
    ⟨49, true, ((mkRat (109211) 250000))⟩,
    ⟨345, true, ((mkRat (407979) 1000000))⟩,
    ⟨347, true, ((mkRat (183767) 500000))⟩,
    ⟨348, true, ((mkRat (354633) 1000000))⟩,
    ⟨368, true, ((mkRat (308481) 1000000))⟩,
    ⟨457, true, ((mkRat (111433) 250000))⟩,
    ⟨459, true, ((mkRat (11063) 31250))⟩,
    ⟨45, true, ((mkRat (204119) 1000000))⟩,
    ⟨57, true, ((mkRat (6019) 50000))⟩,
    ⟨58, true, ((mkRat (6759) 50000))⟩,
    ⟨67, true, ((mkRat (127113) 1000000))⟩,
    ⟨139, true, ((mkRat (121907) 1000000))⟩,
    ⟨359, true, ((mkRat (145497) 1000000))⟩,
    ⟨379, true, ((mkRat (1588) 15625))⟩,
    ⟨78, true, ((mkRat (39911) 250000))⟩,
    ⟨236, true, ((mkRat (170517) 1000000))⟩,
    ⟨356, true, ((mkRat (157253) 1000000))⟩,
    ⟨167, true, ((mkRat (91999) 500000))⟩,
    ⟨168, true, ((mkRat (22199) 125000))⟩,
    ⟨258, true, ((mkRat (167259) 1000000))⟩,
    ⟨89, true, ((mkRat (189853) 1000000))⟩,
    ⟨46, true, ((mkRat (86193) 500000))⟩,
    ⟨156, true, ((mkRat (47979) 500000))⟩,
    ⟨479, true, ((mkRat (86543) 500000))⟩,
    ⟨18, true, ((mkRat (232587) 500000))⟩,
    ⟨36, true, ((mkRat (343253) 1000000))⟩,
    ⟨39, true, ((mkRat (331497) 1000000))⟩,
    ⟨39, false, ((mkRat (607983) 1000000))⟩,
    ⟨47, true, ((mkRat (246759) 500000))⟩,
    ⟨48, true, ((mkRat (56527) 125000))⟩,
    ⟨123, true, ((mkRat (356517) 1000000))⟩,
    ⟨138, true, ((mkRat (24329) 62500))⟩,
    ⟨345, true, ((mkRat (25501) 62500))⟩,
    ⟨347, true, ((mkRat (183859) 500000))⟩,
    ⟨346, true, ((mkRat (15777) 100000))⟩,
    ⟨467, true, ((mkRat (194153) 1000000))⟩,
    ⟨468, true, ((mkRat (18703) 100000))⟩,
    ⟨357, true, ((mkRat (320971) 1000000))⟩,
    ⟨359, true, ((mkRat (72771) 500000))⟩,
    ⟨578, true, ((mkRat (120501) 1000000))⟩,
    ⟨358, false, ((mkRat (169521) 250000))⟩,
    ⟨189, true, ((mkRat (34891) 200000))⟩,
    ⟨489, true, ((mkRat (168801) 1000000))⟩,
    ⟨689, true, ((mkRat (122567) 1000000))⟩,
    ⟨379, true, ((mkRat (2541) 25000))⟩,
    ⟨15, true, ((mkRat (5359) 31250))⟩,
    ⟨57, true, ((mkRat (120383) 1000000))⟩,
    ⟨58, true, ((mkRat (67599) 500000))⟩,
    ⟨135, false, ((mkRat (301861) 500000))⟩,
    ⟨345, false, ((mkRat (336019) 500000))⟩,
    ⟨567, true, ((mkRat (158839) 1000000))⟩,
    ⟨569, true, ((mkRat (123831) 1000000))⟩,
    ⟨678, true, ((mkRat (104183) 1000000))⟩,
    ⟨469, true, ((mkRat (27459) 200000))⟩,
    ⟨16, true, ((mkRat (38919) 200000))⟩,
    ⟨368, false, ((mkRat (592729) 1000000))⟩,
    ⟨169, true, ((mkRat (26309) 250000))⟩,
    ⟨69, true, ((mkRat (63661) 500000))⟩,
    ⟨149, true, ((mkRat (21741) 200000))⟩,
    ⟨36, false, ((mkRat (609099) 1000000))⟩,
    ⟨19, true, ((mkRat (427153) 1000000))⟩,
    ⟨28, true, ((mkRat (395457) 1000000))⟩,
    ⟨357, false, ((mkRat (36827) 62500))⟩,
    ⟨39, false, ((mkRat (24319) 40000))⟩,
    ⟨39, true, ((mkRat (165771) 500000))⟩,
    ⟨47, true, ((mkRat (123413) 250000))⟩,
    ⟨48, true, ((mkRat (7069) 15625))⟩,
    ⟨49, true, ((mkRat (437003) 1000000))⟩,
    ⟨345, true, ((mkRat (408023) 1000000))⟩,
    ⟨347, true, ((mkRat (183863) 500000))⟩,
    ⟨348, true, ((mkRat (354801) 1000000))⟩,
    ⟨368, true, ((mkRat (308567) 1000000))⟩,
    ⟨457, true, ((mkRat (55749) 125000))⟩,
    ⟨459, true, ((mkRat (177063) 500000))⟩,
    ⟨45, true, ((mkRat (25519) 125000))⟩,
    ⟨57, true, ((mkRat (1881) 15625))⟩,
    ⟨58, true, ((mkRat (169) 1250))⟩,
    ⟨67, true, ((mkRat (25437) 200000))⟩,
    ⟨139, true, ((mkRat (15241) 125000))⟩,
    ⟨359, true, ((mkRat (145563) 1000000))⟩,
    ⟨379, true, ((mkRat (20329) 200000))⟩,
    ⟨78, true, ((mkRat (1597) 10000))⟩,
    ⟨236, true, ((mkRat (170529) 1000000))⟩,
    ⟨356, true, ((mkRat (9829) 62500))⟩,
    ⟨167, true, ((mkRat (184079) 1000000))⟩,
    ⟨168, true, ((mkRat (177657) 1000000))⟩,
    ⟨258, true, ((mkRat (41819) 250000))⟩,
    ⟨89, true, ((mkRat (189883) 1000000))⟩,
    ⟨46, true, ((mkRat (43103) 250000))⟩,
    ⟨156, true, ((mkRat (95959) 1000000))⟩,
    ⟨479, true, ((mkRat (8657) 50000))⟩,
    ⟨18, true, ((mkRat (116313) 250000))⟩,
    ⟨36, true, ((mkRat (10727) 31250))⟩,
    ⟨39, true, ((mkRat (331563) 1000000))⟩,
    ⟨39, false, ((mkRat (60797) 100000))⟩,
    ⟨47, true, ((mkRat (79) 160))⟩,
    ⟨48, true, ((mkRat (226221) 500000))⟩,
    ⟨123, true, ((mkRat (356529) 1000000))⟩,
    ⟨138, true, ((mkRat (389383) 1000000))⟩,
    ⟨345, true, ((mkRat (204017) 500000))⟩,
    ⟨347, true, ((mkRat (73557) 200000))⟩,
    ⟨346, true, ((mkRat (39443) 250000))⟩,
    ⟨467, true, ((mkRat (38839) 200000))⟩,
    ⟨468, true, ((mkRat (187093) 1000000))⟩,
    ⟨357, true, ((mkRat (32099) 100000))⟩,
    ⟨359, true, ((mkRat (5823) 40000))⟩,
    ⟨578, true, ((mkRat (4821) 40000))⟩,
    ⟨358, false, ((mkRat (2119) 3125))⟩,
    ⟨189, true, ((mkRat (34897) 200000))⟩,
    ⟨489, true, ((mkRat (33771) 200000))⟩,
    ⟨689, true, ((mkRat (122597) 1000000))⟩,
    ⟨379, true, ((mkRat (101647) 1000000))⟩,
    ⟨15, true, ((mkRat (343) 2000))⟩,
    ⟨57, true, ((mkRat (24077) 200000))⟩,
    ⟨58, true, ((mkRat (27041) 200000))⟩,
    ⟨135, false, ((mkRat (9433) 15625))⟩,
    ⟨345, false, ((mkRat (672031) 1000000))⟩,
    ⟨567, true, ((mkRat (39719) 250000))⟩,
    ⟨569, true, ((mkRat (30961) 250000))⟩,
    ⟨678, true, ((mkRat (52099) 500000))⟩,
    ⟨469, true, ((mkRat (34329) 250000))⟩,
    ⟨16, true, ((mkRat (194599) 1000000))⟩,
    ⟨368, false, ((mkRat (592727) 1000000))⟩,
    ⟨169, true, ((mkRat (105247) 1000000))⟩,
    ⟨69, true, ((mkRat (31831) 250000))⟩,
    ⟨149, true, ((mkRat (108709) 1000000))⟩,
    ⟨36, false, ((mkRat (121819) 200000))⟩,
    ⟨19, true, ((mkRat (42717) 100000))⟩,
    ⟨28, true, ((mkRat (395481) 1000000))⟩,
    ⟨357, false, ((mkRat (58923) 100000))⟩,
    ⟨39, false, ((mkRat (18999) 31250))⟩,
    ⟨39, true, ((mkRat (13263) 40000))⟩,
    ⟨47, true, ((mkRat (15431) 31250))⟩,
    ⟨48, true, ((mkRat (90501) 200000))⟩,
    ⟨49, true, ((mkRat (109263) 250000))⟩,
    ⟨345, true, ((mkRat (102009) 250000))⟩,
    ⟨348, true, ((mkRat (70971) 200000))⟩,
    ⟨368, true, ((mkRat (308597) 1000000))⟩,
    ⟨457, true, ((mkRat (446071) 1000000))⟩,
    ⟨459, true, ((mkRat (4427) 12500))⟩,
    ⟨45, true, ((mkRat (102081) 500000))⟩,
    ⟨57, true, ((mkRat (60193) 500000))⟩,
    ⟨58, true, ((mkRat (67603) 500000))⟩,
    ⟨67, true, ((mkRat (127207) 1000000))⟩,
    ⟨139, true, ((mkRat (60967) 500000))⟩,
    ⟨359, true, ((mkRat (145581) 1000000))⟩,
    ⟨379, true, ((mkRat (6353) 62500))⟩,
    ⟨78, true, ((mkRat (159719) 1000000))⟩,
    ⟨236, true, ((mkRat (170533) 1000000))⟩,
    ⟨356, true, ((mkRat (157267) 1000000))⟩,
    ⟨168, true, ((mkRat (177677) 1000000))⟩,
    ⟨258, true, ((mkRat (167281) 1000000))⟩,
    ⟨89, true, ((mkRat (189893) 1000000))⟩,
    ⟨46, true, ((mkRat (172421) 1000000))⟩,
    ⟨479, true, ((mkRat (43289) 250000))⟩,
    ⟨18, true, ((mkRat (116319) 250000))⟩,
    ⟨36, true, ((mkRat (343267) 1000000))⟩,
    ⟨357, false, ((mkRat (589229) 1000000))⟩,
    ⟨39, true, ((mkRat (331581) 1000000))⟩,
    ⟨39, false, ((mkRat (607967) 1000000))⟩,
    ⟨47, true, ((mkRat (493823) 1000000))⟩,
    ⟨48, true, ((mkRat (226257) 500000))⟩,
    ⟨123, true, ((mkRat (356533) 1000000))⟩,
    ⟨138, true, ((mkRat (389419) 1000000))⟩,
    ⟨345, true, ((mkRat (408039) 1000000))⟩,
    ⟨347, true, ((mkRat (91951) 250000))⟩,
    ⟨346, true, ((mkRat (157773) 1000000))⟩,
    ⟨467, true, ((mkRat (6069) 31250))⟩,
    ⟨468, true, ((mkRat (93557) 500000))⟩,
    ⟨357, true, ((mkRat (64199) 200000))⟩,
    ⟨359, true, ((mkRat (9099) 62500))⟩,
    ⟨578, true, ((mkRat (120533) 1000000))⟩,
    ⟨358, false, ((mkRat (678077) 1000000))⟩,
    ⟨189, true, ((mkRat (174493) 1000000))⟩,
    ⟨489, true, ((mkRat (21109) 125000))⟩,
    ⟨689, true, ((mkRat (122607) 1000000))⟩,
    ⟨379, true, ((mkRat (101649) 1000000))⟩,
    ⟨15, true, ((mkRat (10719) 62500))⟩,
    ⟨58, true, ((mkRat (16901) 125000))⟩,
    ⟨135, false, ((mkRat (60371) 100000))⟩,
    ⟨345, false, ((mkRat (67203) 100000))⟩,
    ⟨567, true, ((mkRat (19861) 125000))⟩,
    ⟨569, true, ((mkRat (15481) 125000))⟩,
    ⟨678, true, ((mkRat (104203) 1000000))⟩,
    ⟨469, true, ((mkRat (137323) 1000000))⟩,
    ⟨16, true, ((mkRat (973) 5000))⟩,
    ⟨368, false, ((mkRat (296363) 500000))⟩,
    ⟨149, true, ((mkRat (108711) 1000000))⟩,
    ⟨36, false, ((mkRat (304547) 500000))⟩,
    ⟨28, true, ((mkRat (395489) 1000000))⟩,
    ⟨39, false, ((mkRat (303983) 500000))⟩,
    ⟨39, true, ((mkRat (5181) 15625))⟩,
    ⟨47, true, ((mkRat (123459) 250000))⟩,
    ⟨48, true, ((mkRat (90507) 200000))⟩,
    ⟨49, true, ((mkRat (109267) 250000))⟩,
    ⟨345, true, ((mkRat (10201) 25000))⟩,
    ⟨347, true, ((mkRat (73561) 200000))⟩,
    ⟨348, true, ((mkRat (44359) 125000))⟩,
    ⟨368, true, ((mkRat (308607) 1000000))⟩,
    ⟨457, true, ((mkRat (27881) 62500))⟩,
    ⟨459, true, ((mkRat (354171) 1000000))⟩,
    ⟨45, true, ((mkRat (40833) 200000))⟩,
    ⟨139, true, ((mkRat (24387) 200000))⟩,
    ⟨359, true, ((mkRat (72793) 500000))⟩,
    ⟨78, true, ((mkRat (6389) 40000))⟩,
    ⟨236, true, ((mkRat (85267) 500000))⟩,
    ⟨356, true, ((mkRat (39317) 250000))⟩,
    ⟨167, true, ((mkRat (92057) 500000))⟩,
    ⟨168, true, ((mkRat (44421) 250000))⟩,
    ⟨258, true, ((mkRat (167283) 1000000))⟩,
    ⟨46, true, ((mkRat (172423) 1000000))⟩,
    ⟨479, true, ((mkRat (86581) 500000))⟩,
    ⟨18, true, ((mkRat (116321) 250000))⟩,
    ⟨28, true, ((mkRat (395491) 1000000))⟩,
    ⟨36, true, ((mkRat (85817) 250000))⟩,
    ⟨39, true, ((mkRat (165793) 500000))⟩,
    ⟨48, true, ((mkRat (452537) 1000000))⟩,
    ⟨123, true, ((mkRat (178267) 500000))⟩,
    ⟨135, true, ((mkRat (346227) 1000000))⟩,
    ⟨138, true, ((mkRat (97357) 250000))⟩,
    ⟨345, true, ((mkRat (408041) 1000000))⟩,
    ⟨347, true, ((mkRat (367811) 1000000))⟩,
    ⟨468, true, ((mkRat (2339) 12500))⟩,
    ⟨357, true, ((mkRat (320997) 1000000))⟩,
    ⟨359, true, ((mkRat (145587) 1000000))⟩,
    ⟨578, true, ((mkRat (15067) 125000))⟩,
    ⟨189, true, ((mkRat (5453) 31250))⟩,
    ⟨689, true, ((mkRat (12261) 100000))⟩,
    ⟨135, false, ((mkRat (603709) 1000000))⟩,
    ⟨568, true, ((mkRat (13051) 100000))⟩,
    ⟨567, true, ((mkRat (39723) 250000))⟩,
    ⟨569, true, ((mkRat (123849) 1000000))⟩,
    ⟨469, true, ((mkRat (5493) 40000))⟩,
    ⟨39, true, ((mkRat (331587) 1000000))⟩,
    ⟨138, true, ((mkRat (389431) 1000000))⟩,
    ⟨157, true, ((mkRat (87793) 200000))⟩,
    ⟨458, true, ((mkRat (41063) 100000))⟩,
    ⟨459, true, ((mkRat (177087) 500000))⟩,
    ⟨257, true, ((mkRat (4307) 25000))⟩,
    ⟨236, true, ((mkRat (34107) 200000))⟩,
    ⟨179, true, ((mkRat (157787) 1000000))⟩,
    ⟨27, true, ((mkRat (192833) 500000))⟩,
    ⟨123, true, ((mkRat (71307) 200000))⟩]
theorem bittt_node_rpmpmmpppmmmmmStage1Records_eq : bittt_node_rpmpmmpppmmmmmStage1Records = bittt_node_rpmpmmpppmmmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmmmStage1Area0_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area1_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area2_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area3_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area4_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area5_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area6_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area7_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area8_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area9_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area10_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area11_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area12_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area13_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area14_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area15_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area16_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area17_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area18_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area19_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area20_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area21_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area22_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area23_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area24_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area25_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area26_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area27_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area28_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area29_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area30_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area31_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area32_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area33_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area34_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area35_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area36_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area37_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area38_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area39_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area40_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area41_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area42_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (504,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area43_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (516,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area44_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (528,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area45_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (540,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area46_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (552,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area47_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (564,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area48_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (576,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area49_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records (588,8) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Area_checked :
    bittt_node_rpmpmmpppmmmmmStage1.area.check .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 12), (576, 12), (588, 8)] bittt_node_rpmpmmpppmmmmmStage1Records_eq (by decide +kernel) bittt_node_rpmpmmpppmmmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmmStage1Area0_checked, bittt_node_rpmpmmpppmmmmmStage1Area1_checked, bittt_node_rpmpmmpppmmmmmStage1Area2_checked, bittt_node_rpmpmmpppmmmmmStage1Area3_checked, bittt_node_rpmpmmpppmmmmmStage1Area4_checked, bittt_node_rpmpmmpppmmmmmStage1Area5_checked, bittt_node_rpmpmmpppmmmmmStage1Area6_checked, bittt_node_rpmpmmpppmmmmmStage1Area7_checked, bittt_node_rpmpmmpppmmmmmStage1Area8_checked, bittt_node_rpmpmmpppmmmmmStage1Area9_checked, bittt_node_rpmpmmpppmmmmmStage1Area10_checked, bittt_node_rpmpmmpppmmmmmStage1Area11_checked, bittt_node_rpmpmmpppmmmmmStage1Area12_checked, bittt_node_rpmpmmpppmmmmmStage1Area13_checked, bittt_node_rpmpmmpppmmmmmStage1Area14_checked, bittt_node_rpmpmmpppmmmmmStage1Area15_checked, bittt_node_rpmpmmpppmmmmmStage1Area16_checked, bittt_node_rpmpmmpppmmmmmStage1Area17_checked, bittt_node_rpmpmmpppmmmmmStage1Area18_checked, bittt_node_rpmpmmpppmmmmmStage1Area19_checked, bittt_node_rpmpmmpppmmmmmStage1Area20_checked, bittt_node_rpmpmmpppmmmmmStage1Area21_checked, bittt_node_rpmpmmpppmmmmmStage1Area22_checked, bittt_node_rpmpmmpppmmmmmStage1Area23_checked, bittt_node_rpmpmmpppmmmmmStage1Area24_checked, bittt_node_rpmpmmpppmmmmmStage1Area25_checked, bittt_node_rpmpmmpppmmmmmStage1Area26_checked, bittt_node_rpmpmmpppmmmmmStage1Area27_checked, bittt_node_rpmpmmpppmmmmmStage1Area28_checked, bittt_node_rpmpmmpppmmmmmStage1Area29_checked, bittt_node_rpmpmmpppmmmmmStage1Area30_checked, bittt_node_rpmpmmpppmmmmmStage1Area31_checked, bittt_node_rpmpmmpppmmmmmStage1Area32_checked, bittt_node_rpmpmmpppmmmmmStage1Area33_checked, bittt_node_rpmpmmpppmmmmmStage1Area34_checked, bittt_node_rpmpmmpppmmmmmStage1Area35_checked, bittt_node_rpmpmmpppmmmmmStage1Area36_checked, bittt_node_rpmpmmpppmmmmmStage1Area37_checked, bittt_node_rpmpmmpppmmmmmStage1Area38_checked, bittt_node_rpmpmmpppmmmmmStage1Area39_checked, bittt_node_rpmpmmpppmmmmmStage1Area40_checked, bittt_node_rpmpmmpppmmmmmStage1Area41_checked, bittt_node_rpmpmmpppmmmmmStage1Area42_checked, bittt_node_rpmpmmpppmmmmmStage1Area43_checked, bittt_node_rpmpmmpppmmmmmStage1Area44_checked, bittt_node_rpmpmmpppmmmmmStage1Area45_checked, bittt_node_rpmpmmpppmmmmmStage1Area46_checked, bittt_node_rpmpmmpppmmmmmStage1Area47_checked, bittt_node_rpmpmmpppmmmmmStage1Area48_checked, bittt_node_rpmpmmpppmmmmmStage1Area49_checked]

theorem bittt_node_rpmpmmpppmmmmmStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Factors2_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Factors3_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmStage1.coordinate.factors (24,2)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Factors_checked : bittt_node_rpmpmmpppmmmmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmmStage1Factors0_checked, bittt_node_rpmpmmpppmmmmmStage1Factors1_checked, bittt_node_rpmpmmpppmmmmmStage1Factors2_checked, bittt_node_rpmpmmpppmmmmmStage1Factors3_checked]

def bittt_node_rpmpmmpppmmmmmStage1CutData1 : List Cut := (bittt_node_rpmpmmpppmmmmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmmmmmStage1CutBox1 : Box := [((mkRat (347) 500), (mkRat (448347) 500000)), ((mkRat (438167) 1000000), (mkRat (106269) 125000)), ((mkRat (54503) 500000), (mkRat (130663) 500000)), ((mkRat (51857) 500000), (mkRat (97947) 250000)), ((mkRat (115569) 500000), (mkRat (36761) 62500)), ((mkRat (118129) 1000000), (mkRat (405613) 1000000)), ((mkRat (260469) 1000000), (mkRat (132371) 250000)), ((mkRat (370151) 1000000), (mkRat (638201) 1000000)), ((mkRat (35623) 50000), 1), ((mkRat (385831) 500000), (mkRat (880179) 1000000)), ((mkRat (113317) 200000), (mkRat (219857) 250000)), ((mkRat (89139) 100000), 1), ((mkRat (542511) 1000000), (mkRat (428929) 500000)), ((mkRat (194121) 500000), (mkRat (146561) 200000))]
theorem bittt_node_rpmpmmpppmmmmmStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1CutData1 = some bittt_node_rpmpmmpppmmmmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage1CutData2 : List Cut := (bittt_node_rpmpmmpppmmmmmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmmmmmStage1CutBox2 : Box := [((mkRat (347) 500), (mkRat (448271) 500000)), ((mkRat (438167) 1000000), (mkRat (106269) 125000)), ((mkRat (54503) 500000), (mkRat (130663) 500000)), ((mkRat (51857) 500000), (mkRat (97947) 250000)), ((mkRat (115569) 500000), (mkRat (583717) 1000000)), ((mkRat (118129) 1000000), (mkRat (405613) 1000000)), ((mkRat (260469) 1000000), (mkRat (132371) 250000)), ((mkRat (370151) 1000000), (mkRat (638201) 1000000)), ((mkRat (35623) 50000), 1), ((mkRat (385831) 500000), (mkRat (880107) 1000000)), ((mkRat (142337) 250000), (mkRat (175881) 200000)), ((mkRat (89139) 100000), 1), ((mkRat (542511) 1000000), (mkRat (428929) 500000)), ((mkRat (194121) 500000), (mkRat (146561) 200000))]
theorem bittt_node_rpmpmmpppmmmmmStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage1CutBox1 bittt_node_rpmpmmpppmmmmmStage1CutData2 = some bittt_node_rpmpmmpppmmmmmStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage1CutData3 : List Cut := (bittt_node_rpmpmmpppmmmmmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmmmmmStage1CutBox3 : Box := [((mkRat (347) 500), (mkRat (448271) 500000)), ((mkRat (438167) 1000000), (mkRat (106269) 125000)), ((mkRat (54503) 500000), (mkRat (130663) 500000)), ((mkRat (51857) 500000), (mkRat (97947) 250000)), ((mkRat (116233) 500000), (mkRat (583717) 1000000)), ((mkRat (23639) 200000), (mkRat (405613) 1000000)), ((mkRat (32681) 125000), (mkRat (525289) 1000000)), ((mkRat (370151) 1000000), (mkRat (638201) 1000000)), ((mkRat (35623) 50000), 1), ((mkRat (385831) 500000), (mkRat (880107) 1000000)), ((mkRat (142337) 250000), (mkRat (175881) 200000)), ((mkRat (89139) 100000), 1), ((mkRat (542511) 1000000), (mkRat (214457) 250000)), ((mkRat (194121) 500000), (mkRat (146561) 200000))]
theorem bittt_node_rpmpmmpppmmmmmStage1Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage1CutBox2 bittt_node_rpmpmmpppmmmmmStage1CutData3 = some bittt_node_rpmpmmpppmmmmmStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage1CutData4 : List Cut := (bittt_node_rpmpmmpppmmmmmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmmmmmStage1CutBox4 : Box := [((mkRat (347) 500), (mkRat (448271) 500000)), ((mkRat (438167) 1000000), (mkRat (106269) 125000)), ((mkRat (54503) 500000), (mkRat (130663) 500000)), ((mkRat (51857) 500000), (mkRat (97947) 250000)), ((mkRat (116233) 500000), (mkRat (583717) 1000000)), ((mkRat (23639) 200000), (mkRat (402649) 1000000)), ((mkRat (32681) 125000), (mkRat (525289) 1000000)), ((mkRat (371767) 1000000), (mkRat (637467) 1000000)), ((mkRat (35623) 50000), 1), ((mkRat (385831) 500000), (mkRat (880107) 1000000)), ((mkRat (142337) 250000), (mkRat (175881) 200000)), ((mkRat (89139) 100000), 1), ((mkRat (542511) 1000000), (mkRat (214457) 250000)), ((mkRat (390723) 1000000), (mkRat (146561) 200000))]
theorem bittt_node_rpmpmmpppmmmmmStage1Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage1CutBox3 bittt_node_rpmpmmpppmmmmmStage1CutData4 = some bittt_node_rpmpmmpppmmmmmStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage1CutData5 : List Cut := (bittt_node_rpmpmmpppmmmmmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpppmmmmmStage1CutBox5 : Box := [((mkRat (347) 500), (mkRat (448271) 500000)), ((mkRat (438167) 1000000), (mkRat (106269) 125000)), ((mkRat (54503) 500000), (mkRat (130663) 500000)), ((mkRat (51857) 500000), (mkRat (391687) 1000000)), ((mkRat (116233) 500000), (mkRat (583717) 1000000)), ((mkRat (23639) 200000), (mkRat (402649) 1000000)), ((mkRat (32681) 125000), (mkRat (525289) 1000000)), ((mkRat (371767) 1000000), (mkRat (637467) 1000000)), ((mkRat (35623) 50000), 1), ((mkRat (385831) 500000), (mkRat (880107) 1000000)), ((mkRat (142337) 250000), (mkRat (439697) 500000)), ((mkRat (222889) 250000), 1), ((mkRat (272403) 500000), (mkRat (214457) 250000)), ((mkRat (390723) 1000000), (mkRat (729839) 1000000))]
theorem bittt_node_rpmpmmpppmmmmmStage1Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage1CutBox4 bittt_node_rpmpmmpppmmmmmStage1CutData5 = some bittt_node_rpmpmmpppmmmmmStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage1CutData6 : List Cut := (bittt_node_rpmpmmpppmmmmmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpppmmmmmStage1CutBox6 : Box := [((mkRat (347) 500), (mkRat (448271) 500000)), ((mkRat (438203) 1000000), (mkRat (106269) 125000)), ((mkRat (6837) 62500), (mkRat (261117) 1000000)), ((mkRat (51857) 500000), (mkRat (391687) 1000000)), ((mkRat (116233) 500000), (mkRat (583717) 1000000)), ((mkRat (23639) 200000), (mkRat (402649) 1000000)), ((mkRat (32681) 125000), (mkRat (525289) 1000000)), ((mkRat (371767) 1000000), (mkRat (637467) 1000000)), ((mkRat (142547) 200000), 1), ((mkRat (771967) 1000000), (mkRat (880107) 1000000)), ((mkRat (142337) 250000), (mkRat (439697) 500000)), ((mkRat (222889) 250000), 1), ((mkRat (272403) 500000), (mkRat (214457) 250000)), ((mkRat (390723) 1000000), (mkRat (729839) 1000000))]
theorem bittt_node_rpmpmmpppmmmmmStage1Cut6_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage1CutBox5 bittt_node_rpmpmmpppmmmmmStage1CutData6 = some bittt_node_rpmpmmpppmmmmmStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage1CutData7 : List Cut := (bittt_node_rpmpmmpppmmmmmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpppmmmmmStage1CutBox7 : Box := [((mkRat (347) 500), (mkRat (896393) 1000000)), ((mkRat (438203) 1000000), (mkRat (212459) 250000)), ((mkRat (6837) 62500), (mkRat (261117) 1000000)), ((mkRat (103731) 1000000), (mkRat (391687) 1000000)), ((mkRat (116233) 500000), (mkRat (583717) 1000000)), ((mkRat (23639) 200000), (mkRat (402649) 1000000)), ((mkRat (32681) 125000), (mkRat (525289) 1000000)), ((mkRat (371767) 1000000), (mkRat (637467) 1000000)), ((mkRat (142547) 200000), 1), ((mkRat (771967) 1000000), (mkRat (440047) 500000)), ((mkRat (142337) 250000), (mkRat (879333) 1000000)), ((mkRat (222889) 250000), 1), ((mkRat (272403) 500000), (mkRat (214457) 250000)), ((mkRat (390723) 1000000), (mkRat (729839) 1000000))]
theorem bittt_node_rpmpmmpppmmmmmStage1Cut7_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage1CutBox6 bittt_node_rpmpmmpppmmmmmStage1CutData7 = some bittt_node_rpmpmmpppmmmmmStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage1CutData8 : List Cut := (bittt_node_rpmpmmpppmmmmmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpppmmmmmStage1CutBox8 : Box := [((mkRat (347) 500), (mkRat (896393) 1000000)), ((mkRat (438203) 1000000), (mkRat (212459) 250000)), ((mkRat (6837) 62500), (mkRat (261117) 1000000)), ((mkRat (103731) 1000000), (mkRat (391687) 1000000)), ((mkRat (116233) 500000), (mkRat (583501) 1000000)), ((mkRat (23639) 200000), (mkRat (402649) 1000000)), ((mkRat (131061) 500000), (mkRat (525289) 1000000)), ((mkRat (371767) 1000000), (mkRat (637467) 1000000)), ((mkRat (142567) 200000), 1), ((mkRat (771967) 1000000), (mkRat (440047) 500000)), ((mkRat (2847) 5000), (mkRat (879333) 1000000)), ((mkRat (222889) 250000), 1), ((mkRat (272403) 500000), (mkRat (42873) 50000)), ((mkRat (390723) 1000000), (mkRat (729839) 1000000))]
theorem bittt_node_rpmpmmpppmmmmmStage1Cut8_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage1CutBox7 bittt_node_rpmpmmpppmmmmmStage1CutData8 = some bittt_node_rpmpmmpppmmmmmStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage1CutData9 : List Cut := (bittt_node_rpmpmmpppmmmmmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpppmmmmmStage1CutBox9 : Box := [((mkRat (347) 500), (mkRat (896393) 1000000)), ((mkRat (438203) 1000000), (mkRat (212459) 250000)), ((mkRat (6837) 62500), (mkRat (261117) 1000000)), ((mkRat (103731) 1000000), (mkRat (391687) 1000000)), ((mkRat (232709) 1000000), (mkRat (583501) 1000000)), ((mkRat (118429) 1000000), (mkRat (402649) 1000000)), ((mkRat (131061) 500000), (mkRat (8194) 15625)), ((mkRat (185971) 500000), (mkRat (318437) 500000)), ((mkRat (142567) 200000), 1), ((mkRat (771967) 1000000), (mkRat (440047) 500000)), ((mkRat (2847) 5000), (mkRat (879333) 1000000)), ((mkRat (222889) 250000), 1), ((mkRat (272403) 500000), (mkRat (42873) 50000)), ((mkRat (390723) 1000000), (mkRat (729839) 1000000))]
theorem bittt_node_rpmpmmpppmmmmmStage1Cut9_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage1CutBox8 bittt_node_rpmpmmpppmmmmmStage1CutData9 = some bittt_node_rpmpmmpppmmmmmStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage1CutData10 : List Cut := (bittt_node_rpmpmmpppmmmmmStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpppmmmmmStage1CutBox10 : Box := [((mkRat (347) 500), (mkRat (896393) 1000000)), ((mkRat (438203) 1000000), (mkRat (212459) 250000)), ((mkRat (6837) 62500), (mkRat (261117) 1000000)), ((mkRat (103731) 1000000), (mkRat (391423) 1000000)), ((mkRat (232709) 1000000), (mkRat (583501) 1000000)), ((mkRat (118429) 1000000), (mkRat (100583) 250000)), ((mkRat (131061) 500000), (mkRat (8194) 15625)), ((mkRat (185971) 500000), (mkRat (318437) 500000)), ((mkRat (142567) 200000), 1), ((mkRat (771967) 1000000), (mkRat (440047) 500000)), ((mkRat (2847) 5000), (mkRat (879333) 1000000)), ((mkRat (222889) 250000), 1), ((mkRat (272513) 500000), (mkRat (42873) 50000)), ((mkRat (24449) 62500), (mkRat (729727) 1000000))]
theorem bittt_node_rpmpmmpppmmmmmStage1Cut10_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage1CutBox9 bittt_node_rpmpmmpppmmmmmStage1CutData10 = some bittt_node_rpmpmmpppmmmmmStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage1CutData11 : List Cut := (bittt_node_rpmpmmpppmmmmmStage1.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpppmmmmmStage1CutBox11 : Box := [((mkRat (347) 500), (mkRat (896393) 1000000)), ((mkRat (438203) 1000000), (mkRat (212459) 250000)), ((mkRat (13679) 125000), (mkRat (4079) 15625)), ((mkRat (103731) 1000000), (mkRat (391423) 1000000)), ((mkRat (232709) 1000000), (mkRat (583501) 1000000)), ((mkRat (118429) 1000000), (mkRat (100583) 250000)), ((mkRat (131061) 500000), (mkRat (8194) 15625)), ((mkRat (185971) 500000), (mkRat (318437) 500000)), ((mkRat (712853) 1000000), 1), ((mkRat (96501) 125000), (mkRat (440047) 500000)), ((mkRat (2847) 5000), (mkRat (879333) 1000000)), ((mkRat (891873) 1000000), 1), ((mkRat (272513) 500000), (mkRat (42873) 50000)), ((mkRat (24449) 62500), (mkRat (729727) 1000000))]
theorem bittt_node_rpmpmmpppmmmmmStage1Cut11_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage1CutBox10 bittt_node_rpmpmmpppmmmmmStage1CutData11 = some bittt_node_rpmpmmpppmmmmmStage1CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage1CutData12 : List Cut := (bittt_node_rpmpmmpppmmmmmStage1.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpppmmmmmStage1CutBox12 : Box := [((mkRat (347) 500), (mkRat (112017) 125000)), ((mkRat (438203) 1000000), (mkRat (21243) 25000)), ((mkRat (13679) 125000), (mkRat (4079) 15625)), ((mkRat (103749) 1000000), (mkRat (391423) 1000000)), ((mkRat (232709) 1000000), (mkRat (583479) 1000000)), ((mkRat (118429) 1000000), (mkRat (100583) 250000)), ((mkRat (131061) 500000), (mkRat (8194) 15625)), ((mkRat (185971) 500000), (mkRat (318437) 500000)), ((mkRat (712853) 1000000), 1), ((mkRat (96501) 125000), (mkRat (440047) 500000)), ((mkRat (284771) 500000), (mkRat (879333) 1000000)), ((mkRat (891873) 1000000), 1), ((mkRat (272513) 500000), (mkRat (42873) 50000)), ((mkRat (24449) 62500), (mkRat (729727) 1000000))]
theorem bittt_node_rpmpmmpppmmmmmStage1Cut12_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage1CutBox11 bittt_node_rpmpmmpppmmmmmStage1CutData12 = some bittt_node_rpmpmmpppmmmmmStage1CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage1CutData13 : List Cut := (bittt_node_rpmpmmpppmmmmmStage1.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmpppmmmmmStage1CutBox13 : Box := [((mkRat (347) 500), (mkRat (112017) 125000)), ((mkRat (438203) 1000000), (mkRat (21243) 25000)), ((mkRat (13679) 125000), (mkRat (4079) 15625)), ((mkRat (103749) 1000000), (mkRat (391423) 1000000)), ((mkRat (29097) 125000), (mkRat (583479) 1000000)), ((mkRat (23693) 200000), (mkRat (100583) 250000)), ((mkRat (131181) 500000), (mkRat (8194) 15625)), ((mkRat (185971) 500000), (mkRat (318437) 500000)), ((mkRat (178279) 250000), 1), ((mkRat (96501) 125000), (mkRat (440047) 500000)), ((mkRat (284771) 500000), (mkRat (879333) 1000000)), ((mkRat (891873) 1000000), 1), ((mkRat (272513) 500000), (mkRat (857397) 1000000)), ((mkRat (24449) 62500), (mkRat (729727) 1000000))]
theorem bittt_node_rpmpmmpppmmmmmStage1Cut13_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage1CutBox12 bittt_node_rpmpmmpppmmmmmStage1CutData13 = some bittt_node_rpmpmmpppmmmmmStage1CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage1CutData14 : List Cut := (bittt_node_rpmpmmpppmmmmmStage1.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmpppmmmmmStage1CutBox14 : Box := [((mkRat (347) 500), (mkRat (112017) 125000)), ((mkRat (438203) 1000000), (mkRat (21243) 25000)), ((mkRat (13679) 125000), (mkRat (4079) 15625)), ((mkRat (103749) 1000000), (mkRat (391423) 1000000)), ((mkRat (29097) 125000), (mkRat (583479) 1000000)), ((mkRat (23693) 200000), (mkRat (201039) 500000)), ((mkRat (131181) 500000), (mkRat (104729) 200000)), ((mkRat (185989) 500000), (mkRat (159129) 250000)), ((mkRat (178279) 250000), 1), ((mkRat (96501) 125000), (mkRat (440047) 500000)), ((mkRat (284771) 500000), (mkRat (879333) 1000000)), ((mkRat (891873) 1000000), 1), ((mkRat (272513) 500000), (mkRat (857397) 1000000)), ((mkRat (39123) 100000), (mkRat (729727) 1000000))]
theorem bittt_node_rpmpmmpppmmmmmStage1Cut14_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage1CutBox13 bittt_node_rpmpmmpppmmmmmStage1CutData14 = some bittt_node_rpmpmmpppmmmmmStage1CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmStage1CutData15 : List Cut := (bittt_node_rpmpmmpppmmmmmStage1.coordinate.updates.drop 70).take 4
def bittt_node_rpmpmmpppmmmmmStage1CutBox15 : Box := [((mkRat (347) 500), (mkRat (112017) 125000)), ((mkRat (438203) 1000000), (mkRat (21243) 25000)), ((mkRat (13679) 125000), (mkRat (4079) 15625)), ((mkRat (103749) 1000000), (mkRat (97849) 250000)), ((mkRat (29097) 125000), (mkRat (583479) 1000000)), ((mkRat (23693) 200000), (mkRat (201039) 500000)), ((mkRat (131181) 500000), (mkRat (104729) 200000)), ((mkRat (185989) 500000), (mkRat (159129) 250000)), ((mkRat (178279) 250000), 1), ((mkRat (96501) 125000), (mkRat (440047) 500000)), ((mkRat (284771) 500000), (mkRat (879333) 1000000)), ((mkRat (891917) 1000000), 1), ((mkRat (109019) 200000), (mkRat (857397) 1000000)), ((mkRat (39123) 100000), (mkRat (364803) 500000))]
theorem bittt_node_rpmpmmpppmmmmmStage1Cut15_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage1CutBox14 bittt_node_rpmpmmpppmmmmmStage1CutData15 = some bittt_node_rpmpmmpppmmmmmStage1CutBox15 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1.coordinate.updates = some bittt_node_rpmpmmpppmmmmmStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmmmmmStage1CutData1 ++ (bittt_node_rpmpmmpppmmmmmStage1CutData2 ++ (bittt_node_rpmpmmpppmmmmmStage1CutData3 ++ (bittt_node_rpmpmmpppmmmmmStage1CutData4 ++ (bittt_node_rpmpmmpppmmmmmStage1CutData5 ++ (bittt_node_rpmpmmpppmmmmmStage1CutData6 ++ (bittt_node_rpmpmmpppmmmmmStage1CutData7 ++ (bittt_node_rpmpmmpppmmmmmStage1CutData8 ++ (bittt_node_rpmpmmpppmmmmmStage1CutData9 ++ (bittt_node_rpmpmmpppmmmmmStage1CutData10 ++ (bittt_node_rpmpmmpppmmmmmStage1CutData11 ++ (bittt_node_rpmpmmpppmmmmmStage1CutData12 ++ (bittt_node_rpmpmmpppmmmmmStage1CutData13 ++ (bittt_node_rpmpmmpppmmmmmStage1CutData14 ++ (bittt_node_rpmpmmpppmmmmmStage1CutData15))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmmmmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmmmmmStage1CutBox15 = bittt_node_rpmpmmpppmmmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage1Input updates = some bittt_node_rpmpmmpppmmmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage1Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage1Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage1Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage1Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmmStage1Cut14_checked (bittt_node_rpmpmmpppmmmmmStage1Cut15_checked))))))))))))))))

theorem bittt_node_rpmpmmpppmmmmmStage1Coordinate_checked :
    bittt_node_rpmpmmpppmmmmmStage1.coordinate.check .bittt bittt_node_rpmpmmpppmmmmmStage1Input bittt_node_rpmpmmpppmmmmmStage1Facts6 bittt_node_rpmpmmpppmmmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmmmmStage1Factors_checked bittt_node_rpmpmmpppmmmmmStage1Cuts_checked

theorem bittt_node_rpmpmmpppmmmmmStage1_checked : bittt_node_rpmpmmpppmmmmmStage1.check .bittt bittt_node_rpmpmmpppmmmmmStage1Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmmmmStage1Signs_checked bittt_node_rpmpmmpppmmmmmStage1Area_checked (bittt_node_rpmpmmpppmmmmmStage1Records_eq ▸ bittt_node_rpmpmmpppmmmmmStage1Coordinate_checked)

def bittt_node_rpmpmmpppmmmmmEndInput : Box := [((mkRat (347) 500), (mkRat (112017) 125000)), ((mkRat (438203) 1000000), (mkRat (21243) 25000)), ((mkRat (13679) 125000), (mkRat (4079) 15625)), ((mkRat (103749) 1000000), (mkRat (97849) 250000)), ((mkRat (29097) 125000), (mkRat (583479) 1000000)), ((mkRat (23693) 200000), (mkRat (201039) 500000)), ((mkRat (131181) 500000), (mkRat (104729) 200000)), ((mkRat (185989) 500000), (mkRat (159129) 250000)), ((mkRat (178279) 250000), 1), ((mkRat (96501) 125000), (mkRat (440047) 500000)), ((mkRat (284771) 500000), (mkRat (879333) 1000000)), ((mkRat (891917) 1000000), 1), ((mkRat (109019) 200000), (mkRat (857397) 1000000)), ((mkRat (39123) 100000), (mkRat (364803) 500000))]

def bittt_node_rpmpmmpppmmmmmEndFacts0 : List SFact := (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))

def bittt_node_rpmpmmpppmmmmmEndSignData1 : List SignStep := (bittt_node_rpmpmmpppmmmmmEnd.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmmmEndFacts1 : List SFact := bittt_node_rpmpmmpppmmmmmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmmEndFacts0
theorem bittt_node_rpmpmmpppmmmmmEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts0 bittt_node_rpmpmmpppmmmmmEndSignData1 = some bittt_node_rpmpmmpppmmmmmEndFacts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmEndSignData2 : List SignStep := (bittt_node_rpmpmmpppmmmmmEnd.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmmmEndFacts2 : List SFact := bittt_node_rpmpmmpppmmmmmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmmEndFacts1
theorem bittt_node_rpmpmmpppmmmmmEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts1 bittt_node_rpmpmmpppmmmmmEndSignData2 = some bittt_node_rpmpmmpppmmmmmEndFacts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmEndSignData3 : List SignStep := (bittt_node_rpmpmmpppmmmmmEnd.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmmmEndFacts3 : List SFact := bittt_node_rpmpmmpppmmmmmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmmEndFacts2
theorem bittt_node_rpmpmmpppmmmmmEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts2 bittt_node_rpmpmmpppmmmmmEndSignData3 = some bittt_node_rpmpmmpppmmmmmEndFacts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmEndSignData4 : List SignStep := (bittt_node_rpmpmmpppmmmmmEnd.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmmmEndFacts4 : List SFact := bittt_node_rpmpmmpppmmmmmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmmEndFacts3
theorem bittt_node_rpmpmmpppmmmmmEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts3 bittt_node_rpmpmmpppmmmmmEndSignData4 = some bittt_node_rpmpmmpppmmmmmEndFacts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmEndSignData5 : List SignStep := (bittt_node_rpmpmmpppmmmmmEnd.signs.drop 32).take 8
def bittt_node_rpmpmmpppmmmmmEndFacts5 : List SFact := bittt_node_rpmpmmpppmmmmmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmmEndFacts4
theorem bittt_node_rpmpmmpppmmmmmEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts4 bittt_node_rpmpmmpppmmmmmEndSignData5 = some bittt_node_rpmpmmpppmmmmmEndFacts5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmmEndSignData6 : List SignStep := (bittt_node_rpmpmmpppmmmmmEnd.signs.drop 40).take 1
def bittt_node_rpmpmmpppmmmmmEndFacts6 : List SFact := bittt_node_rpmpmmpppmmmmmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmmEndFacts5
theorem bittt_node_rpmpmmpppmmmmmEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts5 bittt_node_rpmpmmpppmmmmmEndSignData6 = some bittt_node_rpmpmmpppmmmmmEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts0 bittt_node_rpmpmmpppmmmmmEnd.signs = some bittt_node_rpmpmmpppmmmmmEndFacts6 := by
  let chunks := bittt_node_rpmpmmpppmmmmmEndSignData1 ++ (bittt_node_rpmpmmpppmmmmmEndSignData2 ++ (bittt_node_rpmpmmpppmmmmmEndSignData3 ++ (bittt_node_rpmpmmpppmmmmmEndSignData4 ++ (bittt_node_rpmpmmpppmmmmmEndSignData5 ++ (bittt_node_rpmpmmpppmmmmmEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmmmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts0 steps = some bittt_node_rpmpmmpppmmmmmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmmmEndSigns1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmmEndSigns2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmmEndSigns3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmmEndSigns4_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmmEndSigns5_checked (bittt_node_rpmpmmpppmmmmmEndSigns6_checked))))))

theorem bittt_node_rpmpmmpppmmmmmEndSeeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndSeeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndSeeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndSeeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndSeeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndSeeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndSeeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndSeeds7_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndSeeds8_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmEnd.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndSeeds9_checked :
    (listSlice bittt_node_rpmpmmpppmmmmmEnd.area.seeds (72,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndSeeds_checked : bittt_node_rpmpmmpppmmmmmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmmEndSeeds0_checked, bittt_node_rpmpmmpppmmmmmEndSeeds1_checked, bittt_node_rpmpmmpppmmmmmEndSeeds2_checked, bittt_node_rpmpmmpppmmmmmEndSeeds3_checked, bittt_node_rpmpmmpppmmmmmEndSeeds4_checked, bittt_node_rpmpmmpppmmmmmEndSeeds5_checked, bittt_node_rpmpmmpppmmmmmEndSeeds6_checked, bittt_node_rpmpmmpppmmmmmEndSeeds7_checked, bittt_node_rpmpmmpppmmmmmEndSeeds8_checked, bittt_node_rpmpmmpppmmmmmEndSeeds9_checked]

def bittt_node_rpmpmmpppmmmmmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (10096659) 62500000))⟩,
    ⟨16, true, ((mkRat (45519807) 250000000))⟩,
    ⟨17, true, ((mkRat (61862813) 125000000))⟩,
    ⟨19, true, ((mkRat (37829593) 100000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨28, true, ((mkRat (390840705151) 1000000000000))⟩,
    ⟨34, true, ((mkRat (3507123929) 3906250000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (279) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (46081341097) 125000000000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (66135730453) 125000000000))⟩,
    ⟨129, true, ((mkRat (279) 1000))⟩,
    ⟨134, true, ((mkRat (4243822873) 25000000000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (4468571667) 12500000000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨458, true, ((mkRat (279) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (2379577131) 3125000000))⟩,
    ⟨13, false, ((mkRat (112017) 125000))⟩,
    ⟨18, false, ((mkRat (98500244661) 125000000000))⟩,
    ⟨26, false, ((mkRat (3380377347) 6250000000))⟩,
    ⟨34, false, ((mkRat (123580817429) 125000000000))⟩,
    ⟨36, false, ((mkRat (37987825101) 62500000000))⟩,
    ⟨37, false, ((mkRat (25064259059) 31250000000))⟩,
    ⟨38, false, ((mkRat (58604617491) 62500000000))⟩,
    ⟨47, false, ((mkRat (114988117751) 125000000000))⟩,
    ⟨48, false, ((mkRat (786797503167) 1000000000000))⟩,
    ⟨49, false, ((mkRat (81680727873) 100000000000))⟩,
    ⟨127, false, ((mkRat (444553173737) 500000000000))⟩,
    ⟨128, false, ((mkRat (109532159421) 125000000000))⟩,
    ⟨135, false, ((mkRat (984124403) 1562500000))⟩,
    ⟨137, false, ((mkRat (385331) 500000))⟩,
    ⟨345, false, ((mkRat (694732897797) 1000000000000))⟩,
    ⟨347, false, ((mkRat (345353294081) 500000000000))⟩,
    ⟨348, false, ((mkRat (2698087077) 3906250000))⟩,
    ⟨12, true, ((mkRat (173773) 500000))⟩,
    ⟨39, false, ((mkRat (616057) 1000000))⟩,
    ⟨45, true, ((mkRat (177653) 1000000))⟩,
    ⟨57, true, ((mkRat (23761) 200000))⟩,
    ⟨58, true, ((mkRat (23761) 200000))⟩,
    ⟨345, true, ((mkRat (148571) 500000))⟩,
    ⟨346, true, ((mkRat (5841) 40000))⟩,
    ⟨139, true, ((mkRat (28297) 250000))⟩,
    ⟨347, true, ((mkRat (295543) 1000000))⟩,
    ⟨379, true, ((mkRat (96503) 1000000))⟩,
    ⟨46, true, ((mkRat (157527) 1000000))⟩,
    ⟨78, true, ((mkRat (143471) 1000000))⟩,
    ⟨236, true, ((mkRat (503) 3125))⟩,
    ⟨356, true, ((mkRat (139203) 1000000))⟩,
    ⟨359, true, ((mkRat (4089) 40000))⟩,
    ⟨67, true, ((mkRat (54133) 500000))⟩,
    ⟨468, true, ((mkRat (59523) 500000))⟩,
    ⟨167, true, ((mkRat (154391) 1000000))⟩,
    ⟨168, true, ((mkRat (142911) 1000000))⟩,
    ⟨89, true, ((mkRat (17777) 100000))⟩,
    ⟨467, true, ((mkRat (127261) 1000000))⟩,
    ⟨489, true, ((mkRat (9827) 100000))⟩,
    ⟨156, true, ((mkRat (47173) 500000))⟩,
    ⟨479, true, ((mkRat (145433) 1000000))⟩,
    ⟨18, true, ((mkRat (41799) 100000))⟩,
    ⟨49, true, ((mkRat (187383) 500000))⟩,
    ⟨36, true, ((mkRat (325203) 1000000))⟩,
    ⟨39, true, ((mkRat (11529) 40000))⟩,
    ⟨39, false, ((mkRat (306277) 500000))⟩,
    ⟨47, true, ((mkRat (196527) 500000))⟩,
    ⟨48, true, ((mkRat (369573) 1000000))⟩,
    ⟨123, true, ((mkRat (4337) 12500))⟩,
    ⟨159, true, ((mkRat (140173) 500000))⟩,
    ⟨345, true, ((mkRat (94557) 250000))⟩,
    ⟨347, true, ((mkRat (41867) 125000))⟩,
    ⟨348, true, ((mkRat (28427) 100000))⟩,
    ⟨346, true, ((mkRat (154777) 1000000))⟩,
    ⟨467, true, ((mkRat (10831) 62500))⟩,
    ⟨468, true, ((mkRat (32113) 200000))⟩,
    ⟨569, true, ((mkRat (11511) 100000))⟩,
    ⟨359, true, ((mkRat (15821) 125000))⟩,
    ⟨357, true, ((mkRat (297011) 1000000))⟩,
    ⟨678, true, ((mkRat (100901) 1000000))⟩,
    ⟨358, false, ((mkRat (84909) 125000))⟩,
    ⟨189, true, ((mkRat (16277) 100000))⟩,
    ⟨489, true, ((mkRat (29691) 200000))⟩,
    ⟨689, true, ((mkRat (58703) 500000))⟩,
    ⟨149, true, ((mkRat (107551) 1000000))⟩,
    ⟨379, true, ((mkRat (48709) 500000))⟩,
    ⟨15, true, ((mkRat (162799) 1000000))⟩,
    ⟨45, true, ((mkRat (24151) 125000))⟩,
    ⟨135, false, ((mkRat (606843) 1000000))⟩,
    ⟨345, false, ((mkRat (84291) 125000))⟩,
    ⟨469, true, ((mkRat (62421) 500000))⟩,
    ⟨16, true, ((mkRat (191907) 1000000))⟩,
    ⟨46, true, ((mkRat (16817) 100000))⟩,
    ⟨169, true, ((mkRat (20253) 200000))⟩,
    ⟨69, true, ((mkRat (124791) 1000000))⟩,
    ⟨19, true, ((mkRat (417963) 1000000))⟩,
    ⟨39, false, ((mkRat (611639) 1000000))⟩,
    ⟨39, true, ((mkRat (39071) 125000))⟩,
    ⟨47, true, ((mkRat (112433) 250000))⟩,
    ⟨48, true, ((mkRat (84347) 200000))⟩,
    ⟨49, true, ((mkRat (417803) 1000000))⟩,
    ⟨345, true, ((mkRat (19349) 50000))⟩,
    ⟨348, true, ((mkRat (66891) 200000))⟩,
    ⟨368, true, ((mkRat (151703) 500000))⟩,
    ⟨459, true, ((mkRat (41619) 125000))⟩,
    ⟨45, true, ((mkRat (200041) 1000000))⟩,
    ⟨57, true, ((mkRat (119663) 1000000))⟩,
    ⟨58, true, ((mkRat (132553) 1000000))⟩,
    ⟨67, true, ((mkRat (11859) 100000))⟩,
    ⟨139, true, ((mkRat (118951) 1000000))⟩,
    ⟨359, true, ((mkRat (65547) 500000))⟩,
    ⟨347, true, ((mkRat (336587) 1000000))⟩,
    ⟨379, true, ((mkRat (99833) 1000000))⟩,
    ⟨46, true, ((mkRat (84869) 500000))⟩,
    ⟨78, true, ((mkRat (153997) 1000000))⟩,
    ⟨236, true, ((mkRat (168981) 1000000))⟩,
    ⟨356, true, ((mkRat (19231) 125000))⟩,
    ⟨167, true, ((mkRat (172923) 1000000))⟩,
    ⟨168, true, ((mkRat (42469) 250000))⟩,
    ⟨258, true, ((mkRat (83421) 500000))⟩,
    ⟨89, true, ((mkRat (93327) 500000))⟩,
    ⟨156, true, ((mkRat (95723) 1000000))⟩,
    ⟨479, true, ((mkRat (2089) 12500))⟩,
    ⟨18, true, ((mkRat (454783) 1000000))⟩,
    ⟨36, true, ((mkRat (42481) 125000))⟩,
    ⟨39, true, ((mkRat (158547) 500000))⟩,
    ⟨39, false, ((mkRat (76153) 125000))⟩,
    ⟨47, true, ((mkRat (57703) 125000))⟩,
    ⟨48, true, ((mkRat (423303) 1000000))⟩,
    ⟨49, true, ((mkRat (419371) 1000000))⟩,
    ⟨123, true, ((mkRat (354981) 1000000))⟩,
    ⟨138, true, ((mkRat (374721) 1000000))⟩,
    ⟨345, true, ((mkRat (3213) 8000))⟩,
    ⟨347, true, ((mkRat (359953) 1000000))⟩,
    ⟨346, true, ((mkRat (157551) 1000000))⟩,
    ⟨467, true, ((mkRat (188423) 1000000))⟩,
    ⟨468, true, ((mkRat (35797) 200000))⟩,
    ⟨45, false, ((mkRat (247011) 500000))⟩,
    ⟨357, true, ((mkRat (78947) 250000))⟩,
    ⟨359, true, ((mkRat (137563) 1000000))⟩,
    ⟨678, true, ((mkRat (321) 3125))⟩,
    ⟨358, false, ((mkRat (678269) 1000000))⟩,
    ⟨189, true, ((mkRat (170697) 1000000))⟩,
    ⟨489, true, ((mkRat (16211) 100000))⟩,
    ⟨689, true, ((mkRat (121239) 1000000))⟩,
    ⟨149, true, ((mkRat (54139) 500000))⟩,
    ⟨379, true, ((mkRat (100281) 1000000))⟩,
    ⟨15, true, ((mkRat (10609) 62500))⟩,
    ⟨45, true, ((mkRat (100537) 500000))⟩,
    ⟨58, true, ((mkRat (67217) 500000))⟩,
    ⟨135, false, ((mkRat (302191) 500000))⟩,
    ⟨345, false, ((mkRat (67261) 100000))⟩,
    ⟨569, true, ((mkRat (60681) 500000))⟩,
    ⟨469, true, ((mkRat (133811) 1000000))⟩,
    ⟨16, true, ((mkRat (7763) 40000))⟩,
    ⟨46, true, ((mkRat (85619) 500000))⟩,
    ⟨368, false, ((mkRat (296147) 500000))⟩,
    ⟨169, true, ((mkRat (103761) 1000000))⟩,
    ⟨69, true, ((mkRat (63423) 500000))⟩,
    ⟨149, true, ((mkRat (10871) 100000))⟩,
    ⟨19, true, ((mkRat (212341) 500000))⟩,
    ⟨28, true, ((mkRat (98569) 250000))⟩,
    ⟨39, false, ((mkRat (76097) 125000))⟩,
    ⟨39, true, ((mkRat (323563) 1000000))⟩,
    ⟨47, true, ((mkRat (478251) 1000000))⟩,
    ⟨48, true, ((mkRat (443223) 1000000))⟩,
    ⟨49, true, ((mkRat (86379) 200000))⟩,
    ⟨345, true, ((mkRat (404399) 1000000))⟩,
    ⟨347, true, ((mkRat (360401) 1000000))⟩,
    ⟨348, true, ((mkRat (34811) 100000))⟩,
    ⟨368, true, ((mkRat (307239) 1000000))⟩,
    ⟨459, true, ((mkRat (348173) 1000000))⟩,
    ⟨45, true, ((mkRat (40627) 200000))⟩,
    ⟨57, true, ((mkRat (60113) 500000))⟩,
    ⟨58, true, ((mkRat (134533) 1000000))⟩,
    ⟨67, true, ((mkRat (62323) 500000))⟩,
    ⟨139, true, ((mkRat (120839) 1000000))⟩,
    ⟨379, true, ((mkRat (100923) 1000000))⟩,
    ⟨46, true, ((mkRat (171721) 1000000))⟩,
    ⟨359, true, ((mkRat (17709) 125000))⟩,
    ⟨78, true, ((mkRat (157837) 1000000))⟩,
    ⟨236, true, ((mkRat (170333) 1000000))⟩,
    ⟨356, true, ((mkRat (15677) 100000))⟩,
    ⟨167, true, ((mkRat (181019) 1000000))⟩,
    ⟨168, true, ((mkRat (175311) 1000000))⟩,
    ⟨258, true, ((mkRat (167429) 1000000))⟩,
    ⟨89, true, ((mkRat (18901) 100000))⟩,
    ⟨156, true, ((mkRat (47999) 500000))⟩,
    ⟨479, true, ((mkRat (85639) 500000))⟩,
    ⟨18, true, ((mkRat (231193) 500000))⟩,
    ⟨36, true, ((mkRat (34277) 100000))⟩,
    ⟨39, true, ((mkRat (40959) 125000))⟩,
    ⟨39, false, ((mkRat (304067) 500000))⟩,
    ⟨47, true, ((mkRat (48479) 100000))⟩,
    ⟨48, true, ((mkRat (221853) 500000))⟩,
    ⟨49, true, ((mkRat (216189) 500000))⟩,
    ⟨123, true, ((mkRat (356333) 1000000))⟩,
    ⟨138, true, ((mkRat (48067) 125000))⟩,
    ⟨345, true, ((mkRat (407321) 1000000))⟩,
    ⟨347, true, ((mkRat (365201) 1000000))⟩,
    ⟨346, true, ((mkRat (31621) 200000))⟩,
    ⟨467, true, ((mkRat (192609) 1000000))⟩,
    ⟨468, true, ((mkRat (46161) 250000))⟩,
    ⟨469, true, ((mkRat (134229) 1000000))⟩,
    ⟨45, false, ((mkRat (244163) 500000))⟩,
    ⟨357, true, ((mkRat (8007) 25000))⟩,
    ⟨359, true, ((mkRat (35937) 250000))⟩,
    ⟨678, true, ((mkRat (12921) 125000))⟩,
    ⟨358, false, ((mkRat (677611) 1000000))⟩,
    ⟨189, true, ((mkRat (43321) 250000))⟩,
    ⟨489, true, ((mkRat (166709) 1000000))⟩,
    ⟨689, true, ((mkRat (122077) 1000000))⟩,
    ⟨379, true, ((mkRat (101331) 1000000))⟩,
    ⟨15, true, ((mkRat (42769) 250000))⟩,
    ⟨45, true, ((mkRat (203423) 1000000))⟩,
    ⟨57, true, ((mkRat (120353) 1000000))⟩,
    ⟨58, true, ((mkRat (27007) 200000))⟩,
    ⟨135, false, ((mkRat (603571) 1000000))⟩,
    ⟨345, false, ((mkRat (168011) 250000))⟩,
    ⟨569, true, ((mkRat (123161) 1000000))⟩,
    ⟨678, true, ((mkRat (51827) 500000))⟩,
    ⟨469, true, ((mkRat (68199) 500000))⟩,
    ⟨16, true, ((mkRat (24317) 125000))⟩,
    ⟨46, true, ((mkRat (172101) 1000000))⟩,
    ⟨368, false, ((mkRat (296023) 500000))⟩,
    ⟨169, true, ((mkRat (104851) 1000000))⟩,
    ⟨69, true, ((mkRat (1591) 12500))⟩,
    ⟨149, true, ((mkRat (54413) 500000))⟩,
    ⟨19, true, ((mkRat (426667) 1000000))⟩,
    ⟨28, true, ((mkRat (49433) 125000))⟩,
    ⟨357, false, ((mkRat (18397) 31250))⟩,
    ⟨39, false, ((mkRat (303863) 500000))⟩,
    ⟨39, true, ((mkRat (82437) 250000))⟩,
    ⟨47, true, ((mkRat (122339) 250000))⟩,
    ⟨48, true, ((mkRat (89949) 200000))⟩,
    ⟨49, true, ((mkRat (435779) 1000000))⟩,
    ⟨345, true, ((mkRat (3263) 8000))⟩,
    ⟨347, true, ((mkRat (365609) 1000000))⟩,
    ⟨348, true, ((mkRat (352709) 1000000))⟩,
    ⟨368, true, ((mkRat (308077) 1000000))⟩,
    ⟨459, true, ((mkRat (352559) 1000000))⟩,
    ⟨45, true, ((mkRat (2551) 12500))⟩,
    ⟨57, true, ((mkRat (60217) 500000))⟩,
    ⟨58, true, ((mkRat (67563) 500000))⟩,
    ⟨67, true, ((mkRat (126529) 1000000))⟩,
    ⟨139, true, ((mkRat (121901) 1000000))⟩,
    ⟨379, true, ((mkRat (3173) 31250))⟩,
    ⟨359, true, ((mkRat (72411) 500000))⟩,
    ⟨78, true, ((mkRat (39833) 250000))⟩,
    ⟨236, true, ((mkRat (21329) 125000))⟩,
    ⟨356, true, ((mkRat (31479) 200000))⟩,
    ⟨167, true, ((mkRat (22907) 125000))⟩,
    ⟨168, true, ((mkRat (5531) 31250))⟩,
    ⟨258, true, ((mkRat (167557) 1000000))⟩,
    ⟨89, true, ((mkRat (18983) 100000))⟩,
    ⟨46, true, ((mkRat (34481) 200000))⟩,
    ⟨156, true, ((mkRat (96057) 1000000))⟩,
    ⟨479, true, ((mkRat (17273) 100000))⟩,
    ⟨18, true, ((mkRat (29033) 62500))⟩,
    ⟨36, true, ((mkRat (68679) 200000))⟩,
    ⟨39, true, ((mkRat (165411) 500000))⟩,
    ⟨39, false, ((mkRat (607521) 1000000))⟩,
    ⟨47, true, ((mkRat (491543) 1000000))⟩,
    ⟨48, true, ((mkRat (450049) 1000000))⟩,
    ⟨123, true, ((mkRat (44579) 125000))⟩,
    ⟨138, true, ((mkRat (77637) 200000))⟩,
    ⟨345, true, ((mkRat (817) 2000))⟩,
    ⟨347, true, ((mkRat (183633) 500000))⟩,
    ⟨346, true, ((mkRat (158223) 1000000))⟩,
    ⟨467, true, ((mkRat (96949) 500000))⟩,
    ⟨468, true, ((mkRat (2913) 15625))⟩,
    ⟨357, true, ((mkRat (160651) 500000))⟩,
    ⟨359, true, ((mkRat (145441) 1000000))⟩,
    ⟨358, false, ((mkRat (84671) 125000))⟩,
    ⟨189, true, ((mkRat (8713) 50000))⟩,
    ⟨489, true, ((mkRat (84157) 500000))⟩,
    ⟨689, true, ((mkRat (122333) 1000000))⟩,
    ⟨379, true, ((mkRat (101643) 1000000))⟩,
    ⟨15, true, ((mkRat (5361) 31250))⟩,
    ⟨57, true, ((mkRat (60237) 500000))⟩,
    ⟨58, true, ((mkRat (135297) 1000000))⟩,
    ⟨135, false, ((mkRat (603113) 1000000))⟩,
    ⟨345, false, ((mkRat (167931) 250000))⟩,
    ⟨569, true, ((mkRat (773) 6250))⟩,
    ⟨678, true, ((mkRat (26019) 250000))⟩,
    ⟨469, true, ((mkRat (68577) 500000))⟩,
    ⟨16, true, ((mkRat (194711) 1000000))⟩,
    ⟨368, false, ((mkRat (591939) 1000000))⟩,
    ⟨169, true, ((mkRat (1643) 15625))⟩,
    ⟨69, true, ((mkRat (63689) 500000))⟩,
    ⟨149, true, ((mkRat (54431) 500000))⟩,
    ⟨19, true, ((mkRat (427241) 1000000))⟩,
    ⟨28, true, ((mkRat (197927) 500000))⟩,
    ⟨357, false, ((mkRat (588583) 1000000))⟩,
    ⟨39, false, ((mkRat (303707) 500000))⟩,
    ⟨39, true, ((mkRat (331441) 1000000))⟩,
    ⟨47, true, ((mkRat (15401) 31250))⟩,
    ⟨48, true, ((mkRat (451837) 1000000))⟩,
    ⟨49, true, ((mkRat (436937) 1000000))⟩,
    ⟨345, true, ((mkRat (204309) 500000))⟩,
    ⟨347, true, ((mkRat (367373) 1000000))⟩,
    ⟨348, true, ((mkRat (177157) 500000))⟩,
    ⟨368, true, ((mkRat (308333) 1000000))⟩,
    ⟨459, true, ((mkRat (176917) 500000))⟩,
    ⟨45, true, ((mkRat (102181) 500000))⟩,
    ⟨57, true, ((mkRat (7531) 62500))⟩,
    ⟨58, true, ((mkRat (135321) 1000000))⟩,
    ⟨67, true, ((mkRat (63591) 500000))⟩,
    ⟨139, true, ((mkRat (7637) 62500))⟩,
    ⟨359, true, ((mkRat (18217) 125000))⟩,
    ⟨379, true, ((mkRat (12713) 125000))⟩,
    ⟨78, true, ((mkRat (799) 5000))⟩,
    ⟨236, true, ((mkRat (85357) 500000))⟩,
    ⟨356, true, ((mkRat (78771) 500000))⟩,
    ⟨167, true, ((mkRat (36799) 200000))⟩,
    ⟨168, true, ((mkRat (177567) 1000000))⟩,
    ⟨258, true, ((mkRat (41899) 250000))⟩,
    ⟨89, true, ((mkRat (190109) 1000000))⟩,
    ⟨46, true, ((mkRat (34537) 200000))⟩,
    ⟨156, true, ((mkRat (96071) 1000000))⟩,
    ⟨479, true, ((mkRat (173197) 1000000))⟩,
    ⟨18, true, ((mkRat (232639) 500000))⟩,
    ⟨36, true, ((mkRat (171771) 500000))⟩,
    ⟨39, true, ((mkRat (41467) 125000))⟩,
    ⟨39, false, ((mkRat (607353) 1000000))⟩,
    ⟨47, true, ((mkRat (98753) 200000))⟩,
    ⟨48, true, ((mkRat (452117) 1000000))⟩,
    ⟨123, true, ((mkRat (178357) 500000))⟩,
    ⟨138, true, ((mkRat (97363) 250000))⟩,
    ⟨345, true, ((mkRat (81753) 200000))⟩,
    ⟨347, true, ((mkRat (367901) 1000000))⟩,
    ⟨346, true, ((mkRat (158251) 1000000))⟩,
    ⟨467, true, ((mkRat (2429) 12500))⟩,
    ⟨468, true, ((mkRat (93523) 500000))⟩,
    ⟨357, true, ((mkRat (80387) 250000))⟩,
    ⟨359, true, ((mkRat (145907) 1000000))⟩,
    ⟨358, false, ((mkRat (135459) 200000))⟩,
    ⟨189, true, ((mkRat (8729) 50000))⟩,
    ⟨489, true, ((mkRat (168837) 1000000))⟩,
    ⟨689, true, ((mkRat (122549) 1000000))⟩,
    ⟨379, true, ((mkRat (50867) 500000))⟩,
    ⟨15, true, ((mkRat (21461) 125000))⟩,
    ⟨57, true, ((mkRat (30127) 250000))⟩,
    ⟨58, true, ((mkRat (135377) 1000000))⟩,
    ⟨135, false, ((mkRat (602987) 1000000))⟩,
    ⟨345, false, ((mkRat (671637) 1000000))⟩,
    ⟨569, true, ((mkRat (12383) 100000))⟩,
    ⟨678, true, ((mkRat (13027) 125000))⟩,
    ⟨469, true, ((mkRat (137373) 1000000))⟩,
    ⟨16, true, ((mkRat (194759) 1000000))⟩,
    ⟨368, false, ((mkRat (591909) 1000000))⟩,
    ⟨169, true, ((mkRat (105251) 1000000))⟩,
    ⟨69, true, ((mkRat (63701) 500000))⟩,
    ⟨149, true, ((mkRat (10889) 100000))⟩,
    ⟨19, true, ((mkRat (106853) 250000))⟩,
    ⟨28, true, ((mkRat (395973) 1000000))⟩,
    ⟨357, false, ((mkRat (588549) 1000000))⟩,
    ⟨39, false, ((mkRat (607323) 1000000))⟩,
    ⟨39, true, ((mkRat (331907) 1000000))⟩,
    ⟨47, true, ((mkRat (494187) 1000000))⟩,
    ⟨48, true, ((mkRat (452731) 1000000))⟩,
    ⟨49, true, ((mkRat (21873) 50000))⟩,
    ⟨345, true, ((mkRat (408793) 1000000))⟩,
    ⟨347, true, ((mkRat (367931) 1000000))⟩,
    ⟨348, true, ((mkRat (354837) 1000000))⟩,
    ⟨368, true, ((mkRat (308549) 1000000))⟩,
    ⟨459, true, ((mkRat (354203) 1000000))⟩,
    ⟨45, true, ((mkRat (204473) 1000000))⟩,
    ⟨57, true, ((mkRat (60257) 500000))⟩,
    ⟨58, true, ((mkRat (16923) 125000))⟩,
    ⟨67, true, ((mkRat (127379) 1000000))⟩,
    ⟨139, true, ((mkRat (3821) 31250))⟩,
    ⟨359, true, ((mkRat (145987) 1000000))⟩,
    ⟨379, true, ((mkRat (101751) 1000000))⟩,
    ⟨78, true, ((mkRat (159983) 1000000))⟩,
    ⟨236, true, ((mkRat (85369) 500000))⟩,
    ⟨356, true, ((mkRat (157581) 1000000))⟩,
    ⟨167, true, ((mkRat (184251) 1000000))⟩,
    ⟨168, true, ((mkRat (44443) 250000))⟩,
    ⟨258, true, ((mkRat (167629) 1000000))⟩,
    ⟨89, true, ((mkRat (38041) 200000))⟩,
    ⟨46, true, ((mkRat (43193) 250000))⟩,
    ⟨156, true, ((mkRat (48037) 500000))⟩,
    ⟨479, true, ((mkRat (21671) 125000))⟩,
    ⟨18, true, ((mkRat (465531) 1000000))⟩,
    ⟨36, true, ((mkRat (343581) 1000000))⟩,
    ⟨39, true, ((mkRat (331987) 1000000))⟩,
    ⟨39, false, ((mkRat (303653) 500000))⟩,
    ⟨47, true, ((mkRat (494471) 1000000))⟩,
    ⟨48, true, ((mkRat (226409) 500000))⟩,
    ⟨123, true, ((mkRat (178369) 500000))⟩,
    ⟨138, true, ((mkRat (97463) 250000))⟩,
    ⟨345, true, ((mkRat (6388) 15625))⟩,
    ⟨347, true, ((mkRat (368119) 1000000))⟩,
    ⟨346, true, ((mkRat (79129) 500000))⟩,
    ⟨467, true, ((mkRat (24307) 125000))⟩,
    ⟨468, true, ((mkRat (187247) 1000000))⟩,
    ⟨357, true, ((mkRat (64323) 200000))⟩,
    ⟨359, true, ((mkRat (146033) 1000000))⟩,
    ⟨358, false, ((mkRat (338637) 500000))⟩,
    ⟨189, true, ((mkRat (4367) 25000))⟩,
    ⟨489, true, ((mkRat (169007) 1000000))⟩,
    ⟨689, true, ((mkRat (24527) 200000))⟩,
    ⟨379, true, ((mkRat (101759) 1000000))⟩,
    ⟨15, true, ((mkRat (171727) 1000000))⟩,
    ⟨57, true, ((mkRat (120517) 1000000))⟩,
    ⟨58, true, ((mkRat (135403) 1000000))⟩,
    ⟨135, false, ((mkRat (75369) 125000))⟩,
    ⟨345, false, ((mkRat (167903) 250000))⟩,
    ⟨569, true, ((mkRat (61937) 500000))⟩,
    ⟨678, true, ((mkRat (20853) 200000))⟩,
    ⟨469, true, ((mkRat (137441) 1000000))⟩,
    ⟨16, true, ((mkRat (194773) 1000000))⟩,
    ⟨368, false, ((mkRat (5919) 10000))⟩,
    ⟨169, true, ((mkRat (52643) 500000))⟩,
    ⟨69, true, ((mkRat (7963) 62500))⟩,
    ⟨149, true, ((mkRat (54451) 500000))⟩,
    ⟨19, true, ((mkRat (427467) 1000000))⟩,
    ⟨28, true, ((mkRat (6188) 15625))⟩,
    ⟨357, false, ((mkRat (29427) 50000))⟩,
    ⟨39, false, ((mkRat (303649) 500000))⟩,
    ⟨39, true, ((mkRat (332033) 1000000))⟩,
    ⟨47, true, ((mkRat (494607) 1000000))⟩,
    ⟨48, true, ((mkRat (453019) 1000000))⟩,
    ⟨49, true, ((mkRat (437621) 1000000))⟩,
    ⟨345, true, ((mkRat (408839) 1000000))⟩,
    ⟨347, true, ((mkRat (368127) 1000000))⟩,
    ⟨348, true, ((mkRat (355007) 1000000))⟩,
    ⟨368, true, ((mkRat (61727) 200000))⟩,
    ⟨459, true, ((mkRat (70863) 200000))⟩,
    ⟨45, true, ((mkRat (102253) 500000))⟩,
    ⟨57, true, ((mkRat (120519) 1000000))⟩,
    ⟨58, true, ((mkRat (33851) 250000))⟩,
    ⟨67, true, ((mkRat (31863) 250000))⟩,
    ⟨139, true, ((mkRat (61147) 500000))⟩,
    ⟨359, true, ((mkRat (29211) 200000))⟩,
    ⟨379, true, ((mkRat (101763) 1000000))⟩,
    ⟨78, true, ((mkRat (160039) 1000000))⟩,
    ⟨236, true, ((mkRat (170747) 1000000))⟩,
    ⟨356, true, ((mkRat (157591) 1000000))⟩,
    ⟨167, true, ((mkRat (92167) 500000))⟩,
    ⟨168, true, ((mkRat (177837) 1000000))⟩,
    ⟨258, true, ((mkRat (83821) 500000))⟩,
    ⟨89, true, ((mkRat (38047) 200000))⟩,
    ⟨46, true, ((mkRat (172799) 1000000))⟩,
    ⟨156, true, ((mkRat (3843) 40000))⟩,
    ⟨479, true, ((mkRat (86711) 500000))⟩,
    ⟨18, true, ((mkRat (46561) 100000))⟩,
    ⟨36, true, ((mkRat (343591) 1000000))⟩,
    ⟨357, false, ((mkRat (294269) 500000))⟩,
    ⟨39, true, ((mkRat (66411) 200000))⟩,
    ⟨39, false, ((mkRat (303647) 500000))⟩,
    ⟨47, true, ((mkRat (494707) 1000000))⟩,
    ⟨48, true, ((mkRat (226523) 500000))⟩,
    ⟨123, true, ((mkRat (356747) 1000000))⟩,
    ⟨138, true, ((mkRat (194987) 500000))⟩,
    ⟨345, true, ((mkRat (408849) 1000000))⟩,
    ⟨347, true, ((mkRat (73637) 200000))⟩,
    ⟨346, true, ((mkRat (7913) 50000))⟩,
    ⟨467, true, ((mkRat (194499) 1000000))⟩,
    ⟨468, true, ((mkRat (187311) 1000000))⟩,
    ⟨357, true, ((mkRat (160817) 500000))⟩,
    ⟨359, true, ((mkRat (146067) 1000000))⟩,
    ⟨358, false, ((mkRat (169317) 250000))⟩,
    ⟨189, true, ((mkRat (17471) 100000))⟩,
    ⟨489, true, ((mkRat (84531) 500000))⟩,
    ⟨689, true, ((mkRat (122667) 1000000))⟩,
    ⟨379, true, ((mkRat (20353) 200000))⟩,
    ⟨15, true, ((mkRat (171739) 1000000))⟩,
    ⟨58, true, ((mkRat (13541) 100000))⟩,
    ⟨135, false, ((mkRat (602943) 1000000))⟩,
    ⟨345, false, ((mkRat (335803) 500000))⟩,
    ⟨569, true, ((mkRat (123887) 1000000))⟩,
    ⟨678, true, ((mkRat (2607) 25000))⟩,
    ⟨469, true, ((mkRat (68731) 500000))⟩,
    ⟨16, true, ((mkRat (194777) 1000000))⟩,
    ⟨368, false, ((mkRat (295949) 500000))⟩,
    ⟨169, true, ((mkRat (105297) 1000000))⟩,
    ⟨69, true, ((mkRat (12741) 100000))⟩,
    ⟨149, true, ((mkRat (54453) 500000))⟩,
    ⟨19, true, ((mkRat (106871) 250000))⟩,
    ⟨28, true, ((mkRat (99013) 250000))⟩,
    ⟨39, false, ((mkRat (151823) 250000))⟩,
    ⟨39, true, ((mkRat (332067) 1000000))⟩,
    ⟨47, true, ((mkRat (1979) 4000))⟩,
    ⟨48, true, ((mkRat (45311) 100000))⟩,
    ⟨49, true, ((mkRat (437671) 1000000))⟩,
    ⟨345, true, ((mkRat (408851) 1000000))⟩,
    ⟨348, true, ((mkRat (177531) 500000))⟩,
    ⟨368, true, ((mkRat (308667) 1000000))⟩,
    ⟨459, true, ((mkRat (354349) 1000000))⟩,
    ⟨45, true, ((mkRat (51129) 250000))⟩,
    ⟨57, true, ((mkRat (3013) 25000))⟩,
    ⟨67, true, ((mkRat (63737) 500000))⟩,
    ⟨139, true, ((mkRat (122299) 1000000))⟩,
    ⟨359, true, ((mkRat (146073) 1000000))⟩,
    ⟨379, true, ((mkRat (50883) 500000))⟩,
    ⟨78, true, ((mkRat (80029) 500000))⟩,
    ⟨236, true, ((mkRat (170751) 1000000))⟩,
    ⟨356, true, ((mkRat (78797) 500000))⟩,
    ⟨168, true, ((mkRat (88929) 500000))⟩,
    ⟨258, true, ((mkRat (167647) 1000000))⟩,
    ⟨89, true, ((mkRat (38049) 200000))⟩,
    ⟨46, true, ((mkRat (172807) 1000000))⟩,
    ⟨156, true, ((mkRat (24019) 250000))⟩,
    ⟨479, true, ((mkRat (173439) 1000000))⟩,
    ⟨18, true, ((mkRat (93127) 200000))⟩,
    ⟨36, true, ((mkRat (171797) 500000))⟩,
    ⟨357, false, ((mkRat (588537) 1000000))⟩,
    ⟨39, true, ((mkRat (332073) 1000000))⟩,
    ⟨39, false, ((mkRat (607291) 1000000))⟩,
    ⟨47, true, ((mkRat (24739) 50000))⟩,
    ⟨48, true, ((mkRat (226559) 500000))⟩,
    ⟨123, true, ((mkRat (356751) 1000000))⟩,
    ⟨138, true, ((mkRat (390009) 1000000))⟩,
    ⟨345, true, ((mkRat (204427) 500000))⟩,
    ⟨347, true, ((mkRat (73641) 200000))⟩,
    ⟨346, true, ((mkRat (158261) 1000000))⟩,
    ⟨467, true, ((mkRat (12157) 62500))⟩,
    ⟨468, true, ((mkRat (46833) 250000))⟩,
    ⟨359, true, ((mkRat (36519) 250000))⟩,
    ⟨189, true, ((mkRat (174719) 1000000))⟩,
    ⟨489, true, ((mkRat (84539) 500000))⟩,
    ⟨689, true, ((mkRat (122677) 1000000))⟩,
    ⟨379, true, ((mkRat (101767) 1000000))⟩,
    ⟨15, true, ((mkRat (171743) 1000000))⟩,
    ⟨58, true, ((mkRat (33853) 250000))⟩,
    ⟨135, false, ((mkRat (602941) 1000000))⟩,
    ⟨345, false, ((mkRat (167901) 250000))⟩,
    ⟨469, true, ((mkRat (34367) 250000))⟩,
    ⟨16, true, ((mkRat (97389) 500000))⟩,
    ⟨28, true, ((mkRat (396059) 1000000))⟩,
    ⟨39, false, ((mkRat (60729) 100000))⟩,
    ⟨39, true, ((mkRat (83019) 250000))⟩,
    ⟨47, true, ((mkRat (494793) 1000000))⟩,
    ⟨48, true, ((mkRat (453139) 1000000))⟩,
    ⟨49, true, ((mkRat (87537) 200000))⟩,
    ⟨345, true, ((mkRat (81771) 200000))⟩,
    ⟨348, true, ((mkRat (177539) 500000))⟩,
    ⟨368, true, ((mkRat (308677) 1000000))⟩,
    ⟨45, true, ((mkRat (102259) 500000))⟩,
    ⟨67, true, ((mkRat (63741) 500000))⟩,
    ⟨139, true, ((mkRat (122301) 1000000))⟩,
    ⟨359, true, ((mkRat (73039) 500000))⟩,
    ⟨78, true, ((mkRat (2501) 15625))⟩,
    ⟨236, true, ((mkRat (2668) 15625))⟩,
    ⟨356, true, ((mkRat (31519) 200000))⟩,
    ⟨168, true, ((mkRat (22233) 125000))⟩,
    ⟨258, true, ((mkRat (167649) 1000000))⟩,
    ⟨89, true, ((mkRat (23781) 125000))⟩,
    ⟨46, true, ((mkRat (17281) 100000))⟩,
    ⟨479, true, ((mkRat (43361) 250000))⟩,
    ⟨18, true, ((mkRat (232821) 500000))⟩,
    ⟨36, true, ((mkRat (68719) 200000))⟩,
    ⟨39, true, ((mkRat (166039) 500000))⟩,
    ⟨47, true, ((mkRat (123701) 250000))⟩,
    ⟨48, true, ((mkRat (226571) 500000))⟩,
    ⟨123, true, ((mkRat (22297) 62500))⟩,
    ⟨138, true, ((mkRat (19501) 50000))⟩,
    ⟨345, true, ((mkRat (51107) 125000))⟩,
    ⟨347, true, ((mkRat (368211) 1000000))⟩,
    ⟨467, true, ((mkRat (48629) 250000))⟩,
    ⟨468, true, ((mkRat (93669) 500000))⟩,
    ⟨359, true, ((mkRat (146079) 1000000))⟩,
    ⟨189, true, ((mkRat (174721) 1000000))⟩,
    ⟨489, true, ((mkRat (42271) 250000))⟩,
    ⟨379, true, ((mkRat (12721) 125000))⟩,
    ⟨58, true, ((mkRat (135413) 1000000))⟩,
    ⟨28, true, ((mkRat (198031) 500000))⟩,
    ⟨39, true, ((mkRat (332079) 1000000))⟩,
    ⟨47, true, ((mkRat (61851) 125000))⟩,
    ⟨48, true, ((mkRat (113287) 250000))⟩,
    ⟨138, true, ((mkRat (195011) 500000))⟩,
    ⟨348, true, ((mkRat (88771) 250000))⟩,
    ⟨359, true, ((mkRat (913) 6250))⟩,
    ⟨78, true, ((mkRat (80033) 500000))⟩,
    ⟨236, true, ((mkRat (170753) 1000000))⟩,
    ⟨168, true, ((mkRat (88933) 500000))⟩,
    ⟨89, true, ((mkRat (190249) 1000000))⟩,
    ⟨479, true, ((mkRat (86723) 500000))⟩,
    ⟨18, true, ((mkRat (116411) 250000))⟩,
    ⟨39, true, ((mkRat (4151) 12500))⟩,
    ⟨123, true, ((mkRat (356753) 1000000))⟩,
    ⟨189, true, ((mkRat (87361) 500000))⟩,
    ⟨489, true, ((mkRat (84543) 500000))⟩]
theorem bittt_node_rpmpmmpppmmmmmEndRecords_eq : bittt_node_rpmpmmpppmmmmmEndRecords = bittt_node_rpmpmmpppmmmmmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmmmEndArea0_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea1_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea2_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea3_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea4_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea5_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea6_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea7_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea8_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea9_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea10_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea11_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea12_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea13_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea14_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea15_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea16_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea17_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea18_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea19_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea20_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea21_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea22_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea23_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea24_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea25_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea26_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea27_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea28_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea29_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea30_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea31_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea32_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea33_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea34_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea35_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea36_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea37_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (444,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea38_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (456,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea39_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (468,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea40_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (480,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea41_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (492,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea42_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (504,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea43_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (516,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea44_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (528,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea45_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 bittt_node_rpmpmmpppmmmmmEndRecords (540,8) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmmEndArea_checked :
    bittt_node_rpmpmmpppmmmmmEnd.area.check .bittt bittt_node_rpmpmmpppmmmmmEndInput bittt_node_rpmpmmpppmmmmmEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmmmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 8)] bittt_node_rpmpmmpppmmmmmEndRecords_eq (by decide +kernel) bittt_node_rpmpmmpppmmmmmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmmEndArea0_checked, bittt_node_rpmpmmpppmmmmmEndArea1_checked, bittt_node_rpmpmmpppmmmmmEndArea2_checked, bittt_node_rpmpmmpppmmmmmEndArea3_checked, bittt_node_rpmpmmpppmmmmmEndArea4_checked, bittt_node_rpmpmmpppmmmmmEndArea5_checked, bittt_node_rpmpmmpppmmmmmEndArea6_checked, bittt_node_rpmpmmpppmmmmmEndArea7_checked, bittt_node_rpmpmmpppmmmmmEndArea8_checked, bittt_node_rpmpmmpppmmmmmEndArea9_checked, bittt_node_rpmpmmpppmmmmmEndArea10_checked, bittt_node_rpmpmmpppmmmmmEndArea11_checked, bittt_node_rpmpmmpppmmmmmEndArea12_checked, bittt_node_rpmpmmpppmmmmmEndArea13_checked, bittt_node_rpmpmmpppmmmmmEndArea14_checked, bittt_node_rpmpmmpppmmmmmEndArea15_checked, bittt_node_rpmpmmpppmmmmmEndArea16_checked, bittt_node_rpmpmmpppmmmmmEndArea17_checked, bittt_node_rpmpmmpppmmmmmEndArea18_checked, bittt_node_rpmpmmpppmmmmmEndArea19_checked, bittt_node_rpmpmmpppmmmmmEndArea20_checked, bittt_node_rpmpmmpppmmmmmEndArea21_checked, bittt_node_rpmpmmpppmmmmmEndArea22_checked, bittt_node_rpmpmmpppmmmmmEndArea23_checked, bittt_node_rpmpmmpppmmmmmEndArea24_checked, bittt_node_rpmpmmpppmmmmmEndArea25_checked, bittt_node_rpmpmmpppmmmmmEndArea26_checked, bittt_node_rpmpmmpppmmmmmEndArea27_checked, bittt_node_rpmpmmpppmmmmmEndArea28_checked, bittt_node_rpmpmmpppmmmmmEndArea29_checked, bittt_node_rpmpmmpppmmmmmEndArea30_checked, bittt_node_rpmpmmpppmmmmmEndArea31_checked, bittt_node_rpmpmmpppmmmmmEndArea32_checked, bittt_node_rpmpmmpppmmmmmEndArea33_checked, bittt_node_rpmpmmpppmmmmmEndArea34_checked, bittt_node_rpmpmmpppmmmmmEndArea35_checked, bittt_node_rpmpmmpppmmmmmEndArea36_checked, bittt_node_rpmpmmpppmmmmmEndArea37_checked, bittt_node_rpmpmmpppmmmmmEndArea38_checked, bittt_node_rpmpmmpppmmmmmEndArea39_checked, bittt_node_rpmpmmpppmmmmmEndArea40_checked, bittt_node_rpmpmmpppmmmmmEndArea41_checked, bittt_node_rpmpmmpppmmmmmEndArea42_checked, bittt_node_rpmpmmpppmmmmmEndArea43_checked, bittt_node_rpmpmmpppmmmmmEndArea44_checked, bittt_node_rpmpmmpppmmmmmEndArea45_checked]

theorem bittt_node_rpmpmmpppmmmmmEnd_checked : bittt_node_rpmpmmpppmmmmmEnd.check .bittt bittt_node_rpmpmmpppmmmmmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  apply WeightedLeaf.check_of_parts bittt_node_rpmpmmpppmmmmmEndSigns_checked bittt_node_rpmpmmpppmmmmmEndArea_checked
  rw [← bittt_node_rpmpmmpppmmmmmEndRecords_eq]
  decide +kernel

def bittt_node_rpmpmmpppmmmmm : Branch :=
  .refine bittt_node_rpmpmmpppmmmmmStage0 (.refine bittt_node_rpmpmmpppmmmmmStage1 (.weighted bittt_node_rpmpmmpppmmmmmEnd))

theorem bittt_node_rpmpmmpppmmmmm_checked : bittt_node_rpmpmmpppmmmmm.check .bittt [((mkRat (83341) 200000), (mkRat (90049) 100000)), ((mkRat (83341) 200000), (mkRat (90049) 100000)), ((mkRat (51609) 500000), (mkRat (262217) 1000000)), ((mkRat (51609) 500000), (mkRat (395613) 1000000)), ((mkRat (2859) 12500), (mkRat (20847) 31250)), ((mkRat (116591) 1000000), (mkRat (142209) 250000)), ((mkRat (225457) 1000000), (mkRat (312571) 500000)), ((mkRat (347379) 1000000), (mkRat (880327) 1000000)), ((mkRat (35541) 50000), 1), ((mkRat (191839) 250000), (mkRat (880327) 1000000)), ((mkRat (50297) 100000), (mkRat (88033) 100000)), ((mkRat (887029) 1000000), 1), ((mkRat (478777) 1000000), (mkRat (86259) 100000)), ((mkRat (356031) 1000000), (mkRat (388497) 500000))] (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  change bittt_node_rpmpmmpppmmmmmStage0.check .bittt bittt_node_rpmpmmpppmmmmmStage0Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) && (bittt_node_rpmpmmpppmmmmmStage1.check .bittt bittt_node_rpmpmmpppmmmmmStage1Input (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) && (bittt_node_rpmpmmpppmmmmmEnd.check .bittt bittt_node_rpmpmmpppmmmmmEndInput (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))) = true
  rw [bittt_node_rpmpmmpppmmmmmStage0_checked, bittt_node_rpmpmmpppmmmmmStage1_checked, bittt_node_rpmpmmpppmmmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
