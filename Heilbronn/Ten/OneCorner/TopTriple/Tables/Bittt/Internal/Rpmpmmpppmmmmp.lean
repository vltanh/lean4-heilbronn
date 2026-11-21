module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rpmpmmpppmmmmp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpppmmmmpStage0 : Stage :=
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
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (85813466851) 125000000000)),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 7, 8, 9⟩ ((6, 8, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (896263545979) 1000000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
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
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (90049) 100000))),
    (.cap (0, 2, 4) true .box, ((mkRat (90049) 100000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247336511119) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (20173939531) 25000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (47404222127) 50000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (394386320339) 500000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (412920596121) 500000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (174908011943) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (348448681619) 500000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (85813466851) 125000000000)))], #[⟨.relation (.fan (0, 3, 7) 9), [41, 29, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (310479) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [3, 12, 4, 10, 48], ⟨areaIndex (0, 4, 5), true, ((mkRat (176017) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [5, 12, 4, 15, 48], ⟨areaIndex (0, 5, 7), true, ((mkRat (117867) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [6, 12, 4, 16, 48], ⟨areaIndex (0, 5, 8), true, ((mkRat (117867) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [24, 5, 28, 3, 42], ⟨areaIndex (3, 4, 7), true, ((mkRat (58429) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [28, 7, 30, 5, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (23861) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [23, 49, 31, 3, 45], ⟨areaIndex (0, 4, 6), true, ((mkRat (28507) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [28, 8, 35, 5, 46], ⟨areaIndex (0, 7, 8), true, ((mkRat (28199) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [22, 13, 31, 6, 23, 51, 43], ⟨areaIndex (3, 5, 6), true, ((mkRat (64309) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [18, 2, 3, 17, 0, 20, 38], ⟨areaIndex (2, 4, 5), true, ((mkRat (65491) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [55, 25, 37, 3, 15, 24, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (43913) 250000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [53, 9, 15, 24, 7, 35, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (97307) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 37, 24, 15, 9, 53, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (143371) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [52, 3, 41], ⟨areaIndex (0, 4, 7), true, ((mkRat (7629) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [25, 3, 48], ⟨areaIndex (0, 4, 9), true, ((mkRat (73661) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [56, 4, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (157309) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [53, 41, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (309257) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [33, 54, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (65707) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 56, 31], ⟨areaIndex (3, 4, 5), true, ((mkRat (157309) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 53, 60], ⟨areaIndex (3, 4, 7), true, ((mkRat (66363) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [25, 30, 59], ⟨areaIndex (3, 4, 8), true, ((mkRat (283307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [39, 57, 49, 2, 7, 21, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (60027) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [40, 66, 49, 4, 5, 67], ⟨areaIndex (3, 5, 7), true, ((mkRat (251887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [40, 23, 54, 63, 55, 28, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (97511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [41, 70, 50, 4, 42, 28], ⟨areaIndex (3, 5, 8), false, ((mkRat (344811) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [41, 53, 15, 7, 65, 68, 35], ⟨areaIndex (4, 8, 9), true, ((mkRat (14279) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [41, 53, 15, 7, 13, 26, 71], ⟨areaIndex (6, 8, 9), true, ((mkRat (23199) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [64, 69, 12, 4, 3, 62], ⟨areaIndex (0, 4, 5), true, ((mkRat (190141) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [64, 69, 12, 4, 5, 15], ⟨areaIndex (0, 5, 7), true, ((mkRat (118333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [64, 69, 12, 4, 6, 58], ⟨areaIndex (0, 5, 8), true, ((mkRat (130761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [64, 69, 12, 4, 40, 25], ⟨areaIndex (3, 4, 5), false, ((mkRat (338923) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [43, 33, 13, 54, 12, 32, 36], ⟨areaIndex (5, 6, 9), true, ((mkRat (11493) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [44, 34, 14, 54, 55, 35, 37], ⟨areaIndex (6, 7, 8), true, ((mkRat (24601) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [78, 31, 56, 23, 3, 75], ⟨areaIndex (0, 4, 6), true, ((mkRat (149053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [72, 36, 30, 69, 63, 11, 13], ⟨areaIndex (0, 6, 9), true, ((mkRat (61443) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [69, 4, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (153027) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [33, 81, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (335053) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 30, 73], ⟨areaIndex (3, 4, 8), true, ((mkRat (32879) 100000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [30, 27, 74], ⟨areaIndex (3, 6, 8), true, ((mkRat (60399) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [31, 34, 79], ⟨areaIndex (4, 5, 9), true, ((mkRat (30093) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [28, 83, 30, 5, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (98097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [28, 61, 35, 5, 46], ⟨areaIndex (0, 7, 8), true, ((mkRat (143517) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [66, 13, 31, 6, 23, 77, 43], ⟨areaIndex (3, 5, 6), true, ((mkRat (67169) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [89, 25, 37, 3, 15, 85, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (182633) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 37, 85, 15, 84, 88, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (38709) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [67, 3, 41], ⟨areaIndex (0, 4, 7), true, ((mkRat (1316) 3125))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [25, 3, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (370749) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [90, 4, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (160169) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [88, 41, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (615861) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 90, 31], ⟨areaIndex (3, 4, 5), true, ((mkRat (160169) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 88, 92], ⟨areaIndex (3, 4, 7), true, ((mkRat (345933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [39, 57, 75, 2, 83, 21, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (12399) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [40, 97, 75, 4, 5, 98], ⟨areaIndex (3, 5, 7), true, ((mkRat (128613) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [41, 100, 76, 4, 42, 28], ⟨areaIndex (3, 5, 8), false, ((mkRat (344537) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [41, 88, 15, 83, 84, 85, 35], ⟨areaIndex (4, 8, 9), true, ((mkRat (149599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [41, 88, 15, 83, 13, 86, 80], ⟨areaIndex (6, 8, 9), true, ((mkRat (23827) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [96, 99, 12, 4, 3, 94], ⟨areaIndex (0, 4, 5), true, ((mkRat (191329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [96, 99, 12, 4, 5, 15], ⟨areaIndex (0, 5, 7), true, ((mkRat (118843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [96, 99, 12, 4, 6, 91], ⟨areaIndex (0, 5, 8), true, ((mkRat (66189) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [96, 99, 12, 4, 40, 25], ⟨areaIndex (3, 4, 5), false, ((mkRat (84563) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [96, 99, 12, 4, 13, 86, 103], ⟨areaIndex (5, 6, 8), true, ((mkRat (64253) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [43, 33, 13, 81, 12, 87, 36], ⟨areaIndex (5, 6, 9), true, ((mkRat (23503) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [44, 34, 82, 81, 89, 35, 37], ⟨areaIndex (6, 7, 8), true, ((mkRat (1542) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [107, 31, 90, 23, 3, 104], ⟨areaIndex (0, 4, 6), true, ((mkRat (18689) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [101, 36, 30, 99, 95, 11, 13], ⟨areaIndex (0, 6, 9), true, ((mkRat (61841) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [47, 108, 33, 31, 3, 4, 6], ⟨areaIndex (0, 3, 6), true, ((mkRat (324777) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [99, 4, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (30999) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [33, 111, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (41939) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 30, 102], ⟨areaIndex (3, 4, 8), true, ((mkRat (335599) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [30, 27, 103], ⟨areaIndex (3, 6, 8), true, ((mkRat (61027) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [31, 34, 109], ⟨areaIndex (4, 5, 9), true, ((mkRat (60703) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [28, 114, 30, 5, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (98483) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [28, 93, 35, 5, 46], ⟨areaIndex (0, 7, 8), true, ((mkRat (148811) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [97, 13, 31, 6, 23, 106, 43], ⟨areaIndex (3, 5, 6), true, ((mkRat (135203) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [120, 25, 37, 3, 15, 116, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (23031) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 37, 116, 15, 115, 119, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (19461) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [98, 3, 41], ⟨areaIndex (0, 4, 7), true, ((mkRat (217619) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [25, 3, 96], ⟨areaIndex (0, 4, 9), true, ((mkRat (186701) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [119, 41, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (24619) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 121, 31], ⟨areaIndex (3, 4, 5), true, ((mkRat (321203) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 119, 123], ⟨areaIndex (3, 4, 7), true, ((mkRat (347171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [39, 57, 104, 2, 114, 21, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (62281) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [40, 127, 104, 4, 5, 128], ⟨areaIndex (3, 5, 7), true, ((mkRat (257949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [41, 130, 105, 4, 42, 28], ⟨areaIndex (3, 5, 8), false, ((mkRat (27539) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [41, 119, 15, 114, 115, 116, 35], ⟨areaIndex (4, 8, 9), true, ((mkRat (30111) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [41, 119, 15, 114, 13, 117, 110], ⟨areaIndex (6, 8, 9), true, ((mkRat (119633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [126, 129, 12, 4, 3, 125], ⟨areaIndex (0, 4, 5), true, ((mkRat (3837) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [126, 129, 12, 4, 5, 15], ⟨areaIndex (0, 5, 7), true, ((mkRat (118917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [126, 129, 12, 4, 6, 122], ⟨areaIndex (0, 5, 8), true, ((mkRat (26541) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [126, 129, 12, 4, 40, 25], ⟨areaIndex (3, 4, 5), false, ((mkRat (169077) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [126, 129, 12, 4, 13, 117, 133], ⟨areaIndex (5, 6, 8), true, ((mkRat (64539) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [43, 33, 13, 111, 12, 118, 36], ⟨areaIndex (5, 6, 9), true, ((mkRat (5891) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [44, 34, 112, 111, 120, 35, 37], ⟨areaIndex (6, 7, 8), true, ((mkRat (19857) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [137, 31, 121, 23, 3, 134], ⟨areaIndex (0, 4, 6), true, ((mkRat (149627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [131, 36, 30, 129, 113, 11, 13], ⟨areaIndex (0, 6, 9), true, ((mkRat (31077) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [47, 138, 33, 31, 3, 4, 6], ⟨areaIndex (0, 3, 6), true, ((mkRat (162723) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [129, 4, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (155281) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [33, 141, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (335627) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 30, 132], ⟨areaIndex (3, 4, 8), true, ((mkRat (67311) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [30, 27, 133], ⟨areaIndex (3, 6, 8), true, ((mkRat (305633) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [31, 34, 139], ⟨areaIndex (4, 5, 9), true, ((mkRat (15191) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [28, 144, 30, 5, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (4927) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [28, 124, 35, 5, 46], ⟨areaIndex (0, 7, 8), true, ((mkRat (30139) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [127, 13, 31, 6, 23, 136, 43], ⟨areaIndex (3, 5, 6), true, ((mkRat (135343) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [150, 25, 37, 3, 15, 146, 46], ⟨areaIndex (0, 8, 9), true, ((mkRat (184627) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 37, 146, 15, 145, 149, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (155813) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [128, 3, 41], ⟨areaIndex (0, 4, 7), true, ((mkRat (109119) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [25, 3, 126], ⟨areaIndex (0, 4, 9), true, ((mkRat (93447) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [149, 41, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (307709) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 151, 31], ⟨areaIndex (3, 4, 5), true, ((mkRat (321343) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 149, 153], ⟨areaIndex (3, 4, 7), true, ((mkRat (347353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [39, 57, 134, 2, 144, 21, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (24929) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [40, 157, 134, 4, 5, 158], ⟨areaIndex (3, 5, 7), true, ((mkRat (51613) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [41, 160, 135, 4, 42, 28], ⟨areaIndex (3, 5, 8), false, ((mkRat (172097) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [41, 149, 15, 144, 145, 146, 35], ⟨areaIndex (4, 8, 9), true, ((mkRat (150697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [41, 149, 15, 144, 13, 147, 140], ⟨areaIndex (6, 8, 9), true, ((mkRat (29981) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [156, 159, 12, 4, 3, 155], ⟨areaIndex (0, 4, 5), true, ((mkRat (95963) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [156, 159, 12, 4, 5, 15], ⟨areaIndex (0, 5, 7), true, ((mkRat (7433) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [156, 159, 12, 4, 6, 152], ⟨areaIndex (0, 5, 8), true, ((mkRat (5311) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [156, 159, 12, 4, 40, 25], ⟨areaIndex (3, 4, 5), false, ((mkRat (676279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [156, 159, 12, 4, 13, 147, 163], ⟨areaIndex (5, 6, 8), true, ((mkRat (129201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [43, 33, 13, 141, 12, 148, 36], ⟨areaIndex (5, 6, 9), true, ((mkRat (3683) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [44, 34, 142, 141, 150, 35, 37], ⟨areaIndex (6, 7, 8), true, ((mkRat (99497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [167, 31, 151, 23, 3, 164], ⟨areaIndex (0, 4, 6), true, ((mkRat (37411) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [161, 36, 30, 159, 143, 11, 13], ⟨areaIndex (0, 6, 9), true, ((mkRat (124403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [47, 168, 33, 31, 3, 4, 6], ⟨areaIndex (0, 3, 6), true, ((mkRat (32559) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [159, 4, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (62129) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [33, 171, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (83911) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 30, 162], ⟨areaIndex (3, 4, 8), true, ((mkRat (336697) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [30, 27, 163], ⟨areaIndex (3, 6, 8), true, ((mkRat (76481) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [31, 34, 169], ⟨areaIndex (4, 5, 9), true, ((mkRat (18991) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [28, 174, 30, 5, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (24637) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [28, 154, 35, 5, 46], ⟨areaIndex (0, 7, 8), true, ((mkRat (7543) 50000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [157, 13, 31, 6, 23, 166, 43], ⟨areaIndex (3, 5, 6), true, ((mkRat (16921) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 37, 176, 15, 175, 179, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (19479) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [158, 3, 41], ⟨areaIndex (0, 4, 7), true, ((mkRat (218329) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [25, 3, 156], ⟨areaIndex (0, 4, 9), true, ((mkRat (74769) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [179, 41, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (61541) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [23, 181, 31], ⟨areaIndex (3, 4, 5), true, ((mkRat (40171) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 179, 182], ⟨areaIndex (3, 4, 7), true, ((mkRat (17369) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [39, 57, 164, 2, 174, 21, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (124657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [40, 186, 164, 4, 5, 187], ⟨areaIndex (3, 5, 7), true, ((mkRat (51617) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [41, 189, 165, 4, 42, 28], ⟨areaIndex (3, 5, 8), false, ((mkRat (5507) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [41, 179, 15, 174, 175, 176, 35], ⟨areaIndex (4, 8, 9), true, ((mkRat (150717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [41, 179, 15, 174, 13, 177, 170], ⟨areaIndex (6, 8, 9), true, ((mkRat (3001) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [185, 188, 12, 4, 3, 184], ⟨areaIndex (0, 4, 5), true, ((mkRat (191937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [185, 188, 12, 4, 5, 15], ⟨areaIndex (0, 5, 7), true, ((mkRat (11893) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [185, 188, 12, 4, 40, 25], ⟨areaIndex (3, 4, 5), false, ((mkRat (27051) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [43, 33, 13, 171, 12, 178, 36], ⟨areaIndex (5, 6, 9), true, ((mkRat (5893) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [43, 33, 13, 171, 15, 182, 37], ⟨areaIndex (6, 7, 9), true, ((mkRat (12551) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [44, 34, 172, 171, 180, 35, 37], ⟨areaIndex (6, 7, 8), true, ((mkRat (19903) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [195, 31, 181, 23, 3, 193], ⟨areaIndex (0, 4, 6), true, ((mkRat (149647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [190, 36, 30, 188, 173, 11, 13], ⟨areaIndex (0, 6, 9), true, ((mkRat (124423) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [188, 4, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (310657) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [33, 199, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (335647) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [25, 30, 191], ⟨areaIndex (3, 4, 8), true, ((mkRat (336717) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [30, 27, 192], ⟨areaIndex (3, 6, 8), true, ((mkRat (7651) 25000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [31, 34, 196], ⟨areaIndex (4, 5, 9), true, ((mkRat (15193) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [28, 201, 30, 5, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (98549) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [28, 183, 35, 5, 46], ⟨areaIndex (0, 7, 8), true, ((mkRat (37721) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [3, 37, 203, 15, 202, 206, 42], ⟨areaIndex (4, 7, 9), true, ((mkRat (31167) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [187, 3, 41], ⟨areaIndex (0, 4, 7), true, ((mkRat (87337) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [206, 41, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (615409) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [25, 206, 208], ⟨areaIndex (3, 4, 7), true, ((mkRat (43423) 125000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [206, 27, 197], ⟨areaIndex (3, 6, 7), true, ((mkRat (291957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [39, 57, 193, 2, 201, 21, 25], ⟨areaIndex (3, 5, 9), true, ((mkRat (124659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [41, 206, 15, 201, 13, 204, 198], ⟨areaIndex (6, 8, 9), true, ((mkRat (6003) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [43, 33, 13, 199, 12, 205, 36], ⟨areaIndex (5, 6, 9), true, ((mkRat (117861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [44, 34, 200, 199, 207, 35, 37], ⟨areaIndex (6, 7, 8), true, ((mkRat (49759) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [213, 4, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (310659) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [30, 27, 214], ⟨areaIndex (3, 6, 8), true, ((mkRat (15303) 50000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [31, 34, 215], ⟨areaIndex (4, 5, 9), true, ((mkRat (303861) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [211, 2, 209, 20, 5, 57, 40], ⟨areaIndex (2, 5, 7), true, ((mkRat (10349) 62500))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [220, 2, 194], ⟨areaIndex (0, 2, 7), true, ((mkRat (188757) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [41, 206, 15, 217, 13, 218, 216], ⟨areaIndex (6, 8, 9), true, ((mkRat (120063) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [210, 213, 12, 4, 13, 218, 222], ⟨areaIndex (5, 6, 8), true, ((mkRat (129287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [47, 223, 33, 31, 3, 4, 6], ⟨areaIndex (0, 3, 6), true, ((mkRat (325691) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 1 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 221 (0, 2, 7) true, [((mkRat (-188757) 500000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 5 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 28 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 35 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 19 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 17 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 212 (3, 6, 7) false, [((mkRat (-291957) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 33 (4, 6, 8) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 208 (4, 7, 9) false, [((mkRat (-31167) 200000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 30 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 31 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 4 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 194 (0, 5, 7) true, [((mkRat (-11893) 100000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 224 (0, 3, 6) true, [((mkRat (-325691) 1000000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 217 (0, 3, 9) true, [((mkRat (-310659) 1000000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 219 (4, 5, 9) true, [((mkRat (-303861) 1000000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (2, 3, 4, 5) [6] false), [((mkRat (551) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 3]), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.top .deficits, [((mkRat (-2029) 250), []), (2, [2]), (3, [2, 3]), (-5, [2, 8]), (2, [3]), (-5, [3, 11]), (5, [8]), (5, [11])]⟩],
    [⟨0, 2, true, ((mkRat (103277) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (428833) 1000000))⟩,
    ⟨2, 2, false, ((mkRat (26213) 100000))⟩,
    ⟨2, 9, true, ((mkRat (767411) 1000000))⟩,
    ⟨3, 3, true, ((mkRat (103277) 1000000))⟩,
    ⟨4, 10, false, ((mkRat (880317) 1000000))⟩,
    ⟨5, 9, false, ((mkRat (220079) 250000))⟩,
    ⟨5, 10, true, ((mkRat (503123) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (900337) 1000000))⟩,
    ⟨7, 5, false, ((mkRat (568379) 1000000))⟩,
    ⟨8, 6, false, ((mkRat (62427) 100000))⟩,
    ⟨9, 7, false, ((mkRat (220079) 250000))⟩,
    ⟨10, 13, false, ((mkRat (7761) 10000))⟩,
    ⟨11, 12, false, ((mkRat (172511) 200000))⟩,
    ⟨12, 6, true, ((mkRat (45109) 200000))⟩,
    ⟨13, 5, true, ((mkRat (116621) 1000000))⟩,
    ⟨14, 4, true, ((mkRat (114633) 500000))⟩,
    ⟨15, 7, true, ((mkRat (43623) 125000))⟩,
    ⟨16, 13, true, ((mkRat (72021) 200000))⟩,
    ⟨17, 12, true, ((mkRat (95837) 200000))⟩,
    ⟨18, 0, true, ((mkRat (428833) 1000000))⟩,
    ⟨18, 1, false, ((mkRat (900337) 1000000))⟩,
    ⟨19, 3, false, ((mkRat (395573) 1000000))⟩,
    ⟨20, 4, false, ((mkRat (33349) 50000))⟩,
    ⟨21, 11, true, ((mkRat (177419) 200000))⟩,
    ⟨22, 8, true, ((mkRat (88859) 125000))⟩,
    ⟨0, 2, true, ((mkRat (51647) 500000))⟩,
    ⟨2, 2, false, ((mkRat (16381) 62500))⟩,
    ⟨2, 9, true, ((mkRat (191857) 250000))⟩,
    ⟨3, 3, true, ((mkRat (51647) 500000))⟩,
    ⟨5, 10, true, ((mkRat (50317) 100000))⟩,
    ⟨6, 0, false, ((mkRat (450141) 500000))⟩,
    ⟨7, 5, false, ((mkRat (70967) 125000))⟩,
    ⟨10, 13, false, ((mkRat (194011) 250000))⟩,
    ⟨11, 12, false, ((mkRat (862011) 1000000))⟩,
    ⟨12, 6, true, ((mkRat (112819) 500000))⟩,
    ⟨13, 5, true, ((mkRat (116681) 1000000))⟩,
    ⟨14, 4, true, ((mkRat (229321) 1000000))⟩,
    ⟨15, 7, true, ((mkRat (174499) 500000))⟩,
    ⟨16, 13, true, ((mkRat (72031) 200000))⟩,
    ⟨17, 12, true, ((mkRat (95849) 200000))⟩,
    ⟨18, 1, false, ((mkRat (450141) 500000))⟩,
    ⟨19, 3, false, ((mkRat (197781) 500000))⟩,
    ⟨20, 4, false, ((mkRat (133379) 200000))⟩,
    ⟨21, 11, true, ((mkRat (177423) 200000))⟩,
    ⟨22, 8, true, ((mkRat (710887) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (450133) 500000))⟩,
    ⟨7, 5, false, ((mkRat (567649) 1000000))⟩,
    ⟨12, 6, true, ((mkRat (112827) 500000))⟩,
    ⟨18, 1, false, ((mkRat (450133) 500000))⟩],
    [((mkRat (428833) 1000000), (mkRat (450133) 500000)), ((mkRat (428833) 1000000), (mkRat (450133) 500000)), ((mkRat (51647) 500000), (mkRat (16381) 62500)), ((mkRat (51647) 500000), (mkRat (197781) 500000)), ((mkRat (229321) 1000000), (mkRat (133379) 200000)), ((mkRat (116681) 1000000), (mkRat (567649) 1000000)), ((mkRat (112827) 500000), (mkRat (62427) 100000)), ((mkRat (174499) 500000), (mkRat (220079) 250000)), ((mkRat (710887) 1000000), 1), ((mkRat (191857) 250000), (mkRat (220079) 250000)), ((mkRat (50317) 100000), (mkRat (880317) 1000000)), ((mkRat (177423) 200000), 1), ((mkRat (95849) 200000), (mkRat (862011) 1000000)), ((mkRat (72031) 200000), (mkRat (194011) 250000))]⟩⟩

def bittt_node_rpmpmmpppmmmmpStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-1158620813) 6250000000)),
    .box (0, 3, 9) true ((mkRat (-8389085309) 62500000000)),
    .box (0, 4, 5) false ((mkRat (-2390313131) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-21533935409) 125000000000)),
    .box (1, 2, 9) true ((mkRat (13698897589) 250000000000)),
    .box (1, 5, 7) true ((mkRat (12233811201) 200000000000)),
    .box (1, 5, 8) true ((mkRat (342167963) 20000000000)),
    .box (1, 8, 9) false ((mkRat (86026388797) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (368050181) 5000000000)),
    .box (3, 5, 8) false ((mkRat (-6077839911) 200000000000)),
    .box (3, 6, 8) false ((mkRat (9154277593) 100000000000)),
    .box (4, 5, 7) true ((mkRat (-73226620599) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (2422263483) 50000000000)),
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
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (686359179337) 1000000000000)),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 7, 8, 9⟩ ((6, 8, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (28010149439) 31250000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (45333430301) 125000000000))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (450133) 500000))),
    (.cap (0, 2, 4) true .box, ((mkRat (450133) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247332587391) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (403442819111) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (47401277901) 50000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (78868334319) 100000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (82480914943) 100000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (349540809903) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (174190072383) 250000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (689470287053) 1000000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (686359179337) 1000000000000)))], #[⟨.relation (.fan (0, 3, 7) 9), [39, 27, 14], ⟨areaIndex (0, 3, 9), false, ((mkRat (310443) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [2, 11, 3, 9, 47], ⟨areaIndex (0, 4, 5), true, ((mkRat (176047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [5, 11, 3, 15, 47], ⟨areaIndex (0, 5, 8), true, ((mkRat (117881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [22, 4, 26, 2, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (292169) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [26, 6, 28, 4, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (95449) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [21, 48, 29, 2, 43], ⟨areaIndex (0, 4, 6), true, ((mkRat (142659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [26, 7, 33, 4, 44], ⟨areaIndex (0, 7, 8), true, ((mkRat (70519) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [20, 12, 29, 5, 21, 49, 41], ⟨areaIndex (3, 5, 6), true, ((mkRat (64317) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [17, 1, 2, 16, 0, 18, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (131021) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [53, 23, 35, 2, 14, 22, 44], ⟨areaIndex (0, 8, 9), true, ((mkRat (175701) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [51, 8, 14, 22, 6, 33, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (97317) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [2, 35, 22, 14, 8, 51, 40], ⟨areaIndex (4, 7, 9), true, ((mkRat (143387) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [50, 2, 39], ⟨areaIndex (0, 4, 7), true, ((mkRat (47701) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [23, 2, 47], ⟨areaIndex (0, 4, 9), true, ((mkRat (184219) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [54, 3, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (157317) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [51, 39, 14], ⟨areaIndex (0, 3, 9), false, ((mkRat (618437) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [31, 52, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (328659) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [21, 54, 29], ⟨areaIndex (3, 4, 5), true, ((mkRat (157317) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 51, 58], ⟨areaIndex (3, 4, 7), true, ((mkRat (82959) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [23, 28, 57], ⟨areaIndex (3, 4, 8), true, ((mkRat (283317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [37, 55, 48, 1, 6, 19, 23], ⟨areaIndex (3, 5, 9), true, ((mkRat (120069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [38, 21, 52, 61, 53, 26, 33], ⟨areaIndex (6, 7, 8), true, ((mkRat (19503) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [39, 51, 14, 6, 63, 66, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (35703) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [39, 51, 14, 6, 12, 24, 68], ⟨areaIndex (6, 8, 9), true, ((mkRat (115999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [62, 67, 11, 3, 2, 60], ⟨areaIndex (0, 4, 5), true, ((mkRat (190193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [62, 67, 11, 3, 4, 14], ⟨areaIndex (0, 5, 7), true, ((mkRat (29587) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [62, 67, 11, 3, 5, 56], ⟨areaIndex (0, 5, 8), true, ((mkRat (4087) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [62, 67, 11, 3, 38, 23], ⟨areaIndex (3, 4, 5), false, ((mkRat (169449) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [41, 31, 12, 52, 11, 30, 34], ⟨areaIndex (5, 6, 9), true, ((mkRat (28733) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [42, 32, 13, 52, 53, 33, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (6151) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [74, 29, 54, 21, 2, 71], ⟨areaIndex (0, 4, 6), true, ((mkRat (3727) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [45, 34, 28, 67, 61, 10, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (24579) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [67, 3, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (306069) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [31, 77, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (8377) 25000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [23, 28, 69], ⟨areaIndex (3, 4, 8), true, ((mkRat (82203) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [28, 25, 70], ⟨areaIndex (3, 6, 8), true, ((mkRat (301999) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [29, 32, 75], ⟨areaIndex (4, 5, 9), true, ((mkRat (75233) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [26, 79, 28, 4, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (19621) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [26, 59, 33, 4, 44], ⟨areaIndex (0, 7, 8), true, ((mkRat (71783) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [64, 12, 29, 5, 21, 73, 41], ⟨areaIndex (3, 5, 6), true, ((mkRat (134357) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [85, 23, 35, 2, 14, 81, 44], ⟨areaIndex (0, 8, 9), true, ((mkRat (182687) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [2, 35, 81, 14, 80, 84, 40], ⟨areaIndex (4, 7, 9), true, ((mkRat (154859) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [65, 2, 39], ⟨areaIndex (0, 4, 7), true, ((mkRat (16851) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [23, 2, 62], ⟨areaIndex (0, 4, 9), true, ((mkRat (370887) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [86, 3, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (320357) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [84, 39, 14], ⟨areaIndex (0, 3, 9), false, ((mkRat (615781) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [21, 86, 29], ⟨areaIndex (3, 4, 5), true, ((mkRat (320357) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 84, 88], ⟨areaIndex (3, 4, 7), true, ((mkRat (86491) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [37, 55, 71, 1, 79, 19, 23], ⟨areaIndex (3, 5, 9), true, ((mkRat (124009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [38, 93, 71, 3, 4, 94], ⟨areaIndex (3, 5, 7), true, ((mkRat (257247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [39, 96, 72, 3, 40, 26], ⟨areaIndex (3, 5, 8), false, ((mkRat (68899) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [39, 84, 14, 79, 80, 81, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (37403) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [39, 84, 14, 79, 12, 82, 76], ⟨areaIndex (6, 8, 9), true, ((mkRat (119143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [92, 95, 11, 3, 2, 90], ⟨areaIndex (0, 4, 5), true, ((mkRat (23923) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [92, 95, 11, 3, 4, 14], ⟨areaIndex (0, 5, 7), true, ((mkRat (59429) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [92, 95, 11, 3, 5, 87], ⟨areaIndex (0, 5, 8), true, ((mkRat (33101) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [92, 95, 11, 3, 38, 23], ⟨areaIndex (3, 4, 5), false, ((mkRat (676453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [92, 95, 11, 3, 12, 82, 99], ⟨areaIndex (5, 6, 8), true, ((mkRat (2008) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [41, 31, 12, 77, 11, 83, 34], ⟨areaIndex (5, 6, 9), true, ((mkRat (58759) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [42, 32, 78, 77, 85, 33, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (98701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [103, 29, 86, 21, 2, 100], ⟨areaIndex (0, 4, 6), true, ((mkRat (7477) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [97, 34, 28, 95, 91, 10, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (15461) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [46, 104, 31, 29, 2, 3, 5], ⟨areaIndex (0, 3, 6), true, ((mkRat (162423) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [95, 3, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (310009) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [31, 107, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (16777) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [23, 28, 98], ⟨areaIndex (3, 4, 8), true, ((mkRat (83903) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [28, 25, 99], ⟨areaIndex (3, 6, 8), true, ((mkRat (305143) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [29, 32, 105], ⟨areaIndex (4, 5, 9), true, ((mkRat (151759) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [26, 110, 28, 4, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (98491) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [26, 89, 33, 4, 44], ⟨areaIndex (0, 7, 8), true, ((mkRat (148861) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [93, 12, 29, 5, 21, 102, 41], ⟨areaIndex (3, 5, 6), true, ((mkRat (135223) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [116, 23, 35, 2, 14, 112, 44], ⟨areaIndex (0, 8, 9), true, ((mkRat (184301) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [2, 35, 112, 14, 111, 115, 40], ⟨areaIndex (4, 7, 9), true, ((mkRat (15571) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [94, 2, 39], ⟨areaIndex (0, 4, 7), true, ((mkRat (435403) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [23, 2, 92], ⟨areaIndex (0, 4, 9), true, ((mkRat (373543) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [115, 39, 14], ⟨areaIndex (0, 3, 9), false, ((mkRat (123079) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [21, 117, 29], ⟨areaIndex (3, 4, 5), true, ((mkRat (321223) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 115, 119], ⟨areaIndex (3, 4, 7), true, ((mkRat (347201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [37, 55, 100, 1, 110, 19, 23], ⟨areaIndex (3, 5, 9), true, ((mkRat (62291) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [38, 123, 100, 3, 4, 124], ⟨areaIndex (3, 5, 7), true, ((mkRat (25797) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [39, 126, 101, 3, 40, 26], ⟨areaIndex (3, 5, 8), false, ((mkRat (688391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [39, 115, 14, 110, 111, 112, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (18821) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [39, 115, 14, 110, 12, 113, 106], ⟨areaIndex (6, 8, 9), true, ((mkRat (119641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [122, 125, 11, 3, 2, 121], ⟨areaIndex (0, 4, 5), true, ((mkRat (38381) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [122, 125, 11, 3, 4, 14], ⟨areaIndex (0, 5, 7), true, ((mkRat (118933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [122, 125, 11, 3, 5, 118], ⟨areaIndex (0, 5, 8), true, ((mkRat (13273) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [122, 125, 11, 3, 38, 23], ⟨areaIndex (3, 4, 5), false, ((mkRat (21133) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [122, 125, 11, 3, 12, 113, 129], ⟨areaIndex (5, 6, 8), true, ((mkRat (25817) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [41, 31, 12, 107, 11, 114, 34], ⟨areaIndex (5, 6, 9), true, ((mkRat (117823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [42, 32, 108, 107, 116, 33, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (49649) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [133, 29, 117, 21, 2, 130], ⟨areaIndex (0, 4, 6), true, ((mkRat (29931) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [127, 34, 28, 125, 109, 10, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (124321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [46, 134, 31, 29, 2, 3, 5], ⟨areaIndex (0, 3, 6), true, ((mkRat (325517) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [125, 3, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (155291) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [31, 137, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (67131) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [23, 28, 128], ⟨areaIndex (3, 4, 8), true, ((mkRat (42071) 125000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [28, 25, 129], ⟨areaIndex (3, 6, 8), true, ((mkRat (305641) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [29, 32, 135], ⟨areaIndex (4, 5, 9), true, ((mkRat (303823) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [26, 140, 28, 4, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (24637) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [26, 120, 33, 4, 44], ⟨areaIndex (0, 7, 8), true, ((mkRat (75373) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [123, 12, 29, 5, 21, 132, 41], ⟨areaIndex (3, 5, 6), true, ((mkRat (33841) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [146, 23, 35, 2, 14, 142, 44], ⟨areaIndex (0, 8, 9), true, ((mkRat (184681) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [2, 35, 142, 14, 141, 145, 40], ⟨areaIndex (4, 7, 9), true, ((mkRat (38959) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [124, 2, 39], ⟨areaIndex (0, 4, 7), true, ((mkRat (2729) 6250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [23, 2, 122], ⟨areaIndex (0, 4, 9), true, ((mkRat (373929) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [145, 39, 14], ⟨areaIndex (0, 3, 9), false, ((mkRat (307669) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [21, 147, 29], ⟨areaIndex (3, 4, 5), true, ((mkRat (80341) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 145, 149], ⟨areaIndex (3, 4, 7), true, ((mkRat (43423) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [37, 55, 130, 1, 140, 19, 23], ⟨areaIndex (3, 5, 9), true, ((mkRat (24933) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [38, 153, 130, 3, 4, 154], ⟨areaIndex (3, 5, 7), true, ((mkRat (258087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [39, 156, 131, 3, 40, 26], ⟨areaIndex (3, 5, 8), false, ((mkRat (688303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [39, 145, 14, 140, 141, 142, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (150709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [39, 145, 14, 140, 12, 143, 136], ⟨areaIndex (6, 8, 9), true, ((mkRat (29983) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [152, 155, 11, 3, 2, 151], ⟨areaIndex (0, 4, 5), true, ((mkRat (191981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [152, 155, 11, 3, 4, 14], ⟨areaIndex (0, 5, 7), true, ((mkRat (3717) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [152, 155, 11, 3, 5, 148], ⟨areaIndex (0, 5, 8), true, ((mkRat (83) 625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [152, 155, 11, 3, 38, 23], ⟨areaIndex (3, 4, 5), false, ((mkRat (676227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [152, 155, 11, 3, 12, 143, 159], ⟨areaIndex (5, 6, 8), true, ((mkRat (16151) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [41, 31, 12, 137, 11, 144, 34], ⟨areaIndex (5, 6, 9), true, ((mkRat (117859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [42, 32, 138, 137, 146, 33, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (99511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [163, 29, 147, 21, 2, 160], ⟨areaIndex (0, 4, 6), true, ((mkRat (18709) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [157, 34, 28, 155, 139, 10, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (1944) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [46, 164, 31, 29, 2, 3, 5], ⟨areaIndex (0, 3, 6), true, ((mkRat (16283) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [155, 3, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (62133) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [31, 167, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (41959) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [23, 28, 158], ⟨areaIndex (3, 4, 8), true, ((mkRat (336709) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [28, 25, 159], ⟨areaIndex (3, 6, 8), true, ((mkRat (76483) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [29, 32, 165], ⟨areaIndex (4, 5, 9), true, ((mkRat (303859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [26, 170, 28, 4, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (24639) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [26, 150, 33, 4, 44], ⟨areaIndex (0, 7, 8), true, ((mkRat (2358) 15625))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [153, 12, 29, 5, 21, 162, 41], ⟨areaIndex (3, 5, 6), true, ((mkRat (135389) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [2, 35, 172, 14, 171, 175, 40], ⟨areaIndex (4, 7, 9), true, ((mkRat (31171) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [154, 2, 39], ⟨areaIndex (0, 4, 7), true, ((mkRat (436823) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [23, 2, 152], ⟨areaIndex (0, 4, 9), true, ((mkRat (186993) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [175, 39, 14], ⟨areaIndex (0, 3, 9), false, ((mkRat (61533) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [21, 177, 29], ⟨areaIndex (3, 4, 5), true, ((mkRat (321389) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 175, 178], ⟨areaIndex (3, 4, 7), true, ((mkRat (347411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [37, 55, 160, 1, 170, 19, 23], ⟨areaIndex (3, 5, 9), true, ((mkRat (62339) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [38, 182, 160, 3, 4, 183], ⟨areaIndex (3, 5, 7), true, ((mkRat (258107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 3, 8, true⟩, [39, 185, 161, 3, 40, 26], ⟨areaIndex (3, 5, 8), false, ((mkRat (68829) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [39, 175, 14, 170, 171, 172, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (15073) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [39, 175, 14, 170, 12, 173, 166], ⟨areaIndex (6, 8, 9), true, ((mkRat (7503) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [181, 184, 11, 3, 2, 180], ⟨areaIndex (0, 4, 5), true, ((mkRat (23999) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [181, 184, 11, 3, 38, 23], ⟨areaIndex (3, 4, 5), false, ((mkRat (676223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [41, 31, 12, 167, 11, 174, 34], ⟨areaIndex (5, 6, 9), true, ((mkRat (14733) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [42, 32, 168, 167, 176, 33, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (99529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [190, 29, 177, 21, 2, 189], ⟨areaIndex (0, 4, 6), true, ((mkRat (74837) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [186, 34, 28, 184, 169, 10, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (31109) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [184, 3, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (155339) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [31, 193, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (167837) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [23, 28, 187], ⟨areaIndex (3, 4, 8), true, ((mkRat (33673) 100000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [28, 25, 188], ⟨areaIndex (3, 6, 8), true, ((mkRat (4782) 15625))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [29, 32, 191], ⟨areaIndex (4, 5, 9), true, ((mkRat (37983) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [26, 195, 28, 4, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (98557) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [26, 179, 33, 4, 44], ⟨areaIndex (0, 7, 8), true, ((mkRat (18867) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [2, 35, 197, 14, 196, 200, 40], ⟨areaIndex (4, 7, 9), true, ((mkRat (155857) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [183, 2, 39], ⟨areaIndex (0, 4, 7), true, ((mkRat (8737) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [23, 2, 181], ⟨areaIndex (0, 4, 9), true, ((mkRat (186997) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [200, 39, 14], ⟨areaIndex (0, 3, 9), false, ((mkRat (615329) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [23, 200, 202], ⟨areaIndex (3, 4, 7), true, ((mkRat (173707) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [37, 55, 189, 1, 195, 19, 23], ⟨areaIndex (3, 5, 9), true, ((mkRat (124679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [39, 200, 14, 195, 196, 197, 33], ⟨areaIndex (4, 8, 9), true, ((mkRat (150733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [39, 200, 14, 195, 12, 198, 192], ⟨areaIndex (6, 8, 9), true, ((mkRat (120069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [205, 207, 11, 3, 2, 204], ⟨areaIndex (0, 4, 5), true, ((mkRat (95997) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [205, 207, 11, 3, 4, 14], ⟨areaIndex (0, 5, 7), true, ((mkRat (59473) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [42, 32, 194, 193, 201, 33, 35], ⟨areaIndex (6, 7, 8), true, ((mkRat (24883) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [207, 3, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (310679) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [23, 28, 208], ⟨areaIndex (3, 4, 8), true, ((mkRat (336733) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [28, 25, 209], ⟨areaIndex (3, 6, 8), true, ((mkRat (306069) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 7), [206, 1, 203, 18, 4, 55, 38], ⟨areaIndex (2, 5, 7), true, ((mkRat (2588) 15625))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [2, 35, 214, 14, 196, 200, 40], ⟨areaIndex (4, 7, 9), true, ((mkRat (77929) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [216, 1, 211], ⟨areaIndex (0, 2, 7), true, ((mkRat (188789) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [37, 55, 210, 1, 213, 19, 23], ⟨areaIndex (3, 5, 9), true, ((mkRat (3117) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [39, 200, 14, 213, 12, 215, 212], ⟨areaIndex (6, 8, 9), true, ((mkRat (15009) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [41, 31, 12, 193, 14, 217, 35], ⟨areaIndex (6, 7, 9), true, ((mkRat (25103) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [219, 3, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (7767) 25000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 9), [200, 25, 221], ⟨areaIndex (3, 6, 7), true, ((mkRat (291969) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [28, 25, 220], ⟨areaIndex (3, 6, 8), true, ((mkRat (38259) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [39, 200, 14, 222, 12, 224, 212], ⟨areaIndex (6, 8, 9), true, ((mkRat (120073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [205, 219, 11, 3, 12, 224, 225], ⟨areaIndex (5, 6, 8), true, ((mkRat (25859) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 3, false⟩, [46, 226, 31, 29, 2, 3, 5], ⟨areaIndex (0, 3, 6), true, ((mkRat (162881) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 218 (0, 2, 7) true, [((mkRat (-188789) 500000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 223 (3, 6, 7) false, [((mkRat (-291969) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 217 (4, 7, 9) false, [((mkRat (-77929) 500000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 211 (0, 5, 7) true, [((mkRat (-59473) 500000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 227 (0, 3, 6) true, [((mkRat (-162881) 500000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 222 (0, 3, 9) true, [((mkRat (-7767) 25000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 199 (4, 5, 9) true, [((mkRat (-37983) 125000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.endpoint 16 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 28 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩],
    [⟨0, 1, true, ((mkRat (428911) 1000000))⟩,
    ⟨1, 6, false, ((mkRat (624247) 1000000))⟩,
    ⟨2, 13, false, ((mkRat (77601) 100000))⟩,
    ⟨3, 4, true, ((mkRat (229341) 1000000))⟩,
    ⟨4, 7, true, ((mkRat (34907) 100000))⟩,
    ⟨5, 13, true, ((mkRat (360183) 1000000))⟩,
    ⟨6, 12, true, ((mkRat (479259) 1000000))⟩,
    ⟨7, 0, true, ((mkRat (428911) 1000000))⟩,
    ⟨8, 5, false, ((mkRat (567623) 1000000))⟩,
    ⟨9, 12, false, ((mkRat (862001) 1000000))⟩],
    [((mkRat (428911) 1000000), (mkRat (450133) 500000)), ((mkRat (428911) 1000000), (mkRat (450133) 500000)), ((mkRat (51647) 500000), (mkRat (16381) 62500)), ((mkRat (51647) 500000), (mkRat (197781) 500000)), ((mkRat (229341) 1000000), (mkRat (133379) 200000)), ((mkRat (116681) 1000000), (mkRat (567623) 1000000)), ((mkRat (112827) 500000), (mkRat (624247) 1000000)), ((mkRat (34907) 100000), (mkRat (220079) 250000)), ((mkRat (710887) 1000000), 1), ((mkRat (191857) 250000), (mkRat (220079) 250000)), ((mkRat (50317) 100000), (mkRat (880317) 1000000)), ((mkRat (177423) 200000), 1), ((mkRat (479259) 1000000), (mkRat (862001) 1000000)), ((mkRat (360183) 1000000), (mkRat (77601) 100000))]⟩⟩

def bittt_node_rpmpmmpppmmmmpStage0Input : Box := [((mkRat (83341) 200000), (mkRat (90049) 100000)), ((mkRat (83341) 200000), (mkRat (90049) 100000)), ((mkRat (51609) 500000), (mkRat (262217) 1000000)), ((mkRat (51609) 500000), (mkRat (395613) 1000000)), ((mkRat (2859) 12500), (mkRat (20847) 31250)), ((mkRat (116591) 1000000), (mkRat (142209) 250000)), ((mkRat (225457) 1000000), (mkRat (312571) 500000)), ((mkRat (347379) 1000000), (mkRat (880327) 1000000)), ((mkRat (35541) 50000), 1), ((mkRat (191839) 250000), (mkRat (880327) 1000000)), ((mkRat (50297) 100000), (mkRat (88033) 100000)), ((mkRat (887029) 1000000), 1), ((mkRat (478777) 1000000), (mkRat (86259) 100000)), ((mkRat (356031) 1000000), (mkRat (388497) 500000))]

def bittt_node_rpmpmmpppmmmmpStage0Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))

def bittt_node_rpmpmmpppmmmmpStage0SignData1 : List SignStep := (bittt_node_rpmpmmpppmmmmpStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmmpStage0Facts1 : List SFact := bittt_node_rpmpmmpppmmmmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpStage0Facts0
theorem bittt_node_rpmpmmpppmmmmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts0 bittt_node_rpmpmmpppmmmmpStage0SignData1 = some bittt_node_rpmpmmpppmmmmpStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpStage0SignData2 : List SignStep := (bittt_node_rpmpmmpppmmmmpStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmmpStage0Facts2 : List SFact := bittt_node_rpmpmmpppmmmmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpStage0Facts1
theorem bittt_node_rpmpmmpppmmmmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts1 bittt_node_rpmpmmpppmmmmpStage0SignData2 = some bittt_node_rpmpmmpppmmmmpStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpStage0SignData3 : List SignStep := (bittt_node_rpmpmmpppmmmmpStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmmpStage0Facts3 : List SFact := bittt_node_rpmpmmpppmmmmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpStage0Facts2
theorem bittt_node_rpmpmmpppmmmmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts2 bittt_node_rpmpmmpppmmmmpStage0SignData3 = some bittt_node_rpmpmmpppmmmmpStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpStage0SignData4 : List SignStep := (bittt_node_rpmpmmpppmmmmpStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmmpStage0Facts4 : List SFact := bittt_node_rpmpmmpppmmmmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpStage0Facts3
theorem bittt_node_rpmpmmpppmmmmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts3 bittt_node_rpmpmmpppmmmmpStage0SignData4 = some bittt_node_rpmpmmpppmmmmpStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpStage0SignData5 : List SignStep := (bittt_node_rpmpmmpppmmmmpStage0.signs.drop 32).take 6
def bittt_node_rpmpmmpppmmmmpStage0Facts5 : List SFact := bittt_node_rpmpmmpppmmmmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpStage0Facts4
theorem bittt_node_rpmpmmpppmmmmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts4 bittt_node_rpmpmmpppmmmmpStage0SignData5 = some bittt_node_rpmpmmpppmmmmpStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts0 bittt_node_rpmpmmpppmmmmpStage0.signs = some bittt_node_rpmpmmpppmmmmpStage0Facts5 := by
  let chunks := bittt_node_rpmpmmpppmmmmpStage0SignData1 ++ (bittt_node_rpmpmmpppmmmmpStage0SignData2 ++ (bittt_node_rpmpmmpppmmmmpStage0SignData3 ++ (bittt_node_rpmpmmpppmmmmpStage0SignData4 ++ (bittt_node_rpmpmmpppmmmmpStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts0 steps = some bittt_node_rpmpmmpppmmmmpStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmmpStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmpStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmpStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmpStage0Signs4_checked (bittt_node_rpmpmmpppmmmmpStage0Signs5_checked)))))

theorem bittt_node_rpmpmmpppmmmmpStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage0Seeds_checked : bittt_node_rpmpmmpppmmmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmpStage0Seeds0_checked, bittt_node_rpmpmmpppmmmmpStage0Seeds1_checked, bittt_node_rpmpmmpppmmmmpStage0Seeds2_checked, bittt_node_rpmpmmpppmmmmpStage0Seeds3_checked, bittt_node_rpmpmmpppmmmmpStage0Seeds4_checked, bittt_node_rpmpmmpppmmmmpStage0Seeds5_checked]

def bittt_node_rpmpmmpppmmmmpStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (896263545979) 1000000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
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
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (90049) 100000))⟩,
    ⟨24, false, ((mkRat (90049) 100000))⟩,
    ⟨34, false, ((mkRat (247336511119) 250000000000))⟩,
    ⟨37, false, ((mkRat (20173939531) 25000000000))⟩,
    ⟨38, false, ((mkRat (47404222127) 50000000000))⟩,
    ⟨48, false, ((mkRat (394386320339) 500000000000))⟩,
    ⟨49, false, ((mkRat (412920596121) 500000000000))⟩,
    ⟨345, false, ((mkRat (174908011943) 250000000000))⟩,
    ⟨347, false, ((mkRat (348448681619) 500000000000))⟩,
    ⟨458, false, ((mkRat (85813466851) 125000000000))⟩,
    ⟨39, false, ((mkRat (310479) 500000))⟩,
    ⟨45, true, ((mkRat (176017) 1000000))⟩,
    ⟨57, true, ((mkRat (117867) 1000000))⟩,
    ⟨58, true, ((mkRat (117867) 1000000))⟩,
    ⟨347, true, ((mkRat (58429) 200000))⟩,
    ⟨379, true, ((mkRat (23861) 250000))⟩,
    ⟨46, true, ((mkRat (28507) 200000))⟩,
    ⟨78, true, ((mkRat (28199) 200000))⟩,
    ⟨356, true, ((mkRat (64309) 500000))⟩,
    ⟨245, true, ((mkRat (65491) 500000))⟩,
    ⟨89, true, ((mkRat (43913) 250000))⟩,
    ⟨489, true, ((mkRat (97307) 1000000))⟩,
    ⟨479, true, ((mkRat (143371) 1000000))⟩,
    ⟨47, true, ((mkRat (7629) 20000))⟩,
    ⟨49, true, ((mkRat (73661) 200000))⟩,
    ⟨36, true, ((mkRat (157309) 500000))⟩,
    ⟨39, false, ((mkRat (309257) 500000))⟩,
    ⟨48, true, ((mkRat (65707) 200000))⟩,
    ⟨345, true, ((mkRat (157309) 500000))⟩,
    ⟨347, true, ((mkRat (66363) 200000))⟩,
    ⟨348, true, ((mkRat (283307) 1000000))⟩,
    ⟨359, true, ((mkRat (60027) 500000))⟩,
    ⟨357, true, ((mkRat (251887) 1000000))⟩,
    ⟨678, true, ((mkRat (97511) 1000000))⟩,
    ⟨358, false, ((mkRat (344811) 500000))⟩,
    ⟨489, true, ((mkRat (14279) 100000))⟩,
    ⟨689, true, ((mkRat (23199) 200000))⟩,
    ⟨45, true, ((mkRat (190141) 1000000))⟩,
    ⟨57, true, ((mkRat (118333) 1000000))⟩,
    ⟨58, true, ((mkRat (130761) 1000000))⟩,
    ⟨345, false, ((mkRat (338923) 500000))⟩,
    ⟨569, true, ((mkRat (11493) 100000))⟩,
    ⟨678, true, ((mkRat (24601) 250000))⟩,
    ⟨46, true, ((mkRat (149053) 1000000))⟩,
    ⟨69, true, ((mkRat (61443) 500000))⟩,
    ⟨39, true, ((mkRat (153027) 500000))⟩,
    ⟨48, true, ((mkRat (335053) 1000000))⟩,
    ⟨348, true, ((mkRat (32879) 100000))⟩,
    ⟨368, true, ((mkRat (60399) 200000))⟩,
    ⟨459, true, ((mkRat (30093) 100000))⟩,
    ⟨379, true, ((mkRat (98097) 1000000))⟩,
    ⟨78, true, ((mkRat (143517) 1000000))⟩,
    ⟨356, true, ((mkRat (67169) 500000))⟩,
    ⟨89, true, ((mkRat (182633) 1000000))⟩,
    ⟨479, true, ((mkRat (38709) 250000))⟩,
    ⟨47, true, ((mkRat (1316) 3125))⟩,
    ⟨49, true, ((mkRat (370749) 1000000))⟩,
    ⟨36, true, ((mkRat (160169) 500000))⟩,
    ⟨39, false, ((mkRat (615861) 1000000))⟩,
    ⟨345, true, ((mkRat (160169) 500000))⟩,
    ⟨347, true, ((mkRat (345933) 1000000))⟩,
    ⟨359, true, ((mkRat (12399) 100000))⟩,
    ⟨357, true, ((mkRat (128613) 500000))⟩,
    ⟨358, false, ((mkRat (344537) 500000))⟩,
    ⟨489, true, ((mkRat (149599) 1000000))⟩,
    ⟨689, true, ((mkRat (23827) 200000))⟩,
    ⟨45, true, ((mkRat (191329) 1000000))⟩,
    ⟨57, true, ((mkRat (118843) 1000000))⟩,
    ⟨58, true, ((mkRat (66189) 500000))⟩,
    ⟨345, false, ((mkRat (84563) 125000))⟩,
    ⟨568, true, ((mkRat (64253) 500000))⟩,
    ⟨569, true, ((mkRat (23503) 200000))⟩,
    ⟨678, true, ((mkRat (1542) 15625))⟩,
    ⟨46, true, ((mkRat (18689) 125000))⟩,
    ⟨69, true, ((mkRat (61841) 500000))⟩,
    ⟨36, true, ((mkRat (324777) 1000000))⟩,
    ⟨39, true, ((mkRat (30999) 100000))⟩,
    ⟨48, true, ((mkRat (41939) 125000))⟩,
    ⟨348, true, ((mkRat (335599) 1000000))⟩,
    ⟨368, true, ((mkRat (61027) 200000))⟩,
    ⟨459, true, ((mkRat (60703) 200000))⟩,
    ⟨379, true, ((mkRat (98483) 1000000))⟩,
    ⟨78, true, ((mkRat (148811) 1000000))⟩,
    ⟨356, true, ((mkRat (135203) 1000000))⟩,
    ⟨89, true, ((mkRat (23031) 125000))⟩,
    ⟨479, true, ((mkRat (19461) 125000))⟩,
    ⟨47, true, ((mkRat (217619) 500000))⟩,
    ⟨49, true, ((mkRat (186701) 500000))⟩,
    ⟨39, false, ((mkRat (24619) 40000))⟩,
    ⟨345, true, ((mkRat (321203) 1000000))⟩,
    ⟨347, true, ((mkRat (347171) 1000000))⟩,
    ⟨359, true, ((mkRat (62281) 500000))⟩,
    ⟨357, true, ((mkRat (257949) 1000000))⟩,
    ⟨358, false, ((mkRat (27539) 40000))⟩,
    ⟨489, true, ((mkRat (30111) 200000))⟩,
    ⟨689, true, ((mkRat (119633) 1000000))⟩,
    ⟨45, true, ((mkRat (3837) 20000))⟩,
    ⟨57, true, ((mkRat (118917) 1000000))⟩,
    ⟨58, true, ((mkRat (26541) 200000))⟩,
    ⟨345, false, ((mkRat (169077) 250000))⟩,
    ⟨568, true, ((mkRat (64539) 500000))⟩,
    ⟨569, true, ((mkRat (5891) 50000))⟩,
    ⟨678, true, ((mkRat (19857) 200000))⟩,
    ⟨46, true, ((mkRat (149627) 1000000))⟩,
    ⟨69, true, ((mkRat (31077) 250000))⟩,
    ⟨36, true, ((mkRat (162723) 500000))⟩,
    ⟨39, true, ((mkRat (155281) 500000))⟩,
    ⟨48, true, ((mkRat (335627) 1000000))⟩,
    ⟨348, true, ((mkRat (67311) 200000))⟩,
    ⟨368, true, ((mkRat (305633) 1000000))⟩,
    ⟨459, true, ((mkRat (15191) 50000))⟩,
    ⟨379, true, ((mkRat (4927) 50000))⟩,
    ⟨78, true, ((mkRat (30139) 200000))⟩,
    ⟨356, true, ((mkRat (135343) 1000000))⟩,
    ⟨89, true, ((mkRat (184627) 1000000))⟩,
    ⟨479, true, ((mkRat (155813) 1000000))⟩,
    ⟨47, true, ((mkRat (109119) 250000))⟩,
    ⟨49, true, ((mkRat (93447) 250000))⟩,
    ⟨39, false, ((mkRat (307709) 500000))⟩,
    ⟨345, true, ((mkRat (321343) 1000000))⟩,
    ⟨347, true, ((mkRat (347353) 1000000))⟩,
    ⟨359, true, ((mkRat (24929) 200000))⟩,
    ⟨357, true, ((mkRat (51613) 200000))⟩,
    ⟨358, false, ((mkRat (172097) 250000))⟩,
    ⟨489, true, ((mkRat (150697) 1000000))⟩,
    ⟨689, true, ((mkRat (29981) 250000))⟩,
    ⟨45, true, ((mkRat (95963) 500000))⟩,
    ⟨57, true, ((mkRat (7433) 62500))⟩,
    ⟨58, true, ((mkRat (5311) 40000))⟩,
    ⟨345, false, ((mkRat (676279) 1000000))⟩,
    ⟨568, true, ((mkRat (129201) 1000000))⟩,
    ⟨569, true, ((mkRat (3683) 31250))⟩,
    ⟨678, true, ((mkRat (99497) 1000000))⟩,
    ⟨46, true, ((mkRat (37411) 250000))⟩,
    ⟨69, true, ((mkRat (124403) 1000000))⟩,
    ⟨36, true, ((mkRat (32559) 100000))⟩,
    ⟨39, true, ((mkRat (62129) 200000))⟩,
    ⟨48, true, ((mkRat (83911) 250000))⟩,
    ⟨348, true, ((mkRat (336697) 1000000))⟩,
    ⟨368, true, ((mkRat (76481) 250000))⟩,
    ⟨459, true, ((mkRat (18991) 62500))⟩,
    ⟨379, true, ((mkRat (24637) 250000))⟩,
    ⟨78, true, ((mkRat (7543) 50000))⟩,
    ⟨356, true, ((mkRat (16921) 125000))⟩,
    ⟨479, true, ((mkRat (19479) 125000))⟩,
    ⟨47, true, ((mkRat (218329) 500000))⟩,
    ⟨49, true, ((mkRat (74769) 200000))⟩,
    ⟨39, false, ((mkRat (61541) 100000))⟩,
    ⟨345, true, ((mkRat (40171) 125000))⟩,
    ⟨347, true, ((mkRat (17369) 50000))⟩,
    ⟨359, true, ((mkRat (124657) 1000000))⟩,
    ⟨357, true, ((mkRat (51617) 200000))⟩,
    ⟨358, false, ((mkRat (5507) 8000))⟩,
    ⟨489, true, ((mkRat (150717) 1000000))⟩,
    ⟨689, true, ((mkRat (3001) 25000))⟩,
    ⟨45, true, ((mkRat (191937) 1000000))⟩,
    ⟨57, true, ((mkRat (11893) 100000))⟩,
    ⟨345, false, ((mkRat (27051) 40000))⟩,
    ⟨569, true, ((mkRat (5893) 50000))⟩,
    ⟨679, true, ((mkRat (12551) 125000))⟩,
    ⟨678, true, ((mkRat (19903) 200000))⟩,
    ⟨46, true, ((mkRat (149647) 1000000))⟩,
    ⟨69, true, ((mkRat (124423) 1000000))⟩,
    ⟨39, true, ((mkRat (310657) 1000000))⟩,
    ⟨48, true, ((mkRat (335647) 1000000))⟩,
    ⟨348, true, ((mkRat (336717) 1000000))⟩,
    ⟨368, true, ((mkRat (7651) 25000))⟩,
    ⟨459, true, ((mkRat (15193) 50000))⟩,
    ⟨379, true, ((mkRat (98549) 1000000))⟩,
    ⟨78, true, ((mkRat (37721) 250000))⟩,
    ⟨479, true, ((mkRat (31167) 200000))⟩,
    ⟨47, true, ((mkRat (87337) 200000))⟩,
    ⟨39, false, ((mkRat (615409) 1000000))⟩,
    ⟨347, true, ((mkRat (43423) 125000))⟩,
    ⟨367, true, ((mkRat (291957) 1000000))⟩,
    ⟨359, true, ((mkRat (124659) 1000000))⟩,
    ⟨689, true, ((mkRat (6003) 50000))⟩,
    ⟨569, true, ((mkRat (117861) 1000000))⟩,
    ⟨678, true, ((mkRat (49759) 500000))⟩,
    ⟨39, true, ((mkRat (310659) 1000000))⟩,
    ⟨368, true, ((mkRat (15303) 50000))⟩,
    ⟨459, true, ((mkRat (303861) 1000000))⟩,
    ⟨257, true, ((mkRat (10349) 62500))⟩,
    ⟨27, true, ((mkRat (188757) 500000))⟩,
    ⟨689, true, ((mkRat (120063) 1000000))⟩,
    ⟨568, true, ((mkRat (129287) 1000000))⟩,
    ⟨36, true, ((mkRat (325691) 1000000))⟩]
theorem bittt_node_rpmpmmpppmmmmpStage0Records_eq : bittt_node_rpmpmmpppmmmmpStage0Records = bittt_node_rpmpmmpppmmmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmmpStage0Area0_checked :
    bittt_node_rpmpmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts5 bittt_node_rpmpmmpppmmmmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage0Area1_checked :
    bittt_node_rpmpmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts5 bittt_node_rpmpmmpppmmmmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage0Area2_checked :
    bittt_node_rpmpmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts5 bittt_node_rpmpmmpppmmmmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage0Area3_checked :
    bittt_node_rpmpmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts5 bittt_node_rpmpmmpppmmmmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage0Area4_checked :
    bittt_node_rpmpmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts5 bittt_node_rpmpmmpppmmmmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage0Area5_checked :
    bittt_node_rpmpmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts5 bittt_node_rpmpmmpppmmmmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage0Area6_checked :
    bittt_node_rpmpmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts5 bittt_node_rpmpmmpppmmmmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage0Area7_checked :
    bittt_node_rpmpmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts5 bittt_node_rpmpmmpppmmmmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage0Area8_checked :
    bittt_node_rpmpmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts5 bittt_node_rpmpmmpppmmmmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage0Area9_checked :
    bittt_node_rpmpmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts5 bittt_node_rpmpmmpppmmmmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage0Area10_checked :
    bittt_node_rpmpmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts5 bittt_node_rpmpmmpppmmmmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage0Area11_checked :
    bittt_node_rpmpmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts5 bittt_node_rpmpmmpppmmmmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage0Area12_checked :
    bittt_node_rpmpmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts5 bittt_node_rpmpmmpppmmmmpStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage0Area13_checked :
    bittt_node_rpmpmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts5 bittt_node_rpmpmmpppmmmmpStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage0Area14_checked :
    bittt_node_rpmpmmpppmmmmpStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts5 bittt_node_rpmpmmpppmmmmpStage0Records (168,9) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage0Area_checked :
    bittt_node_rpmpmmpppmmmmpStage0.area.check .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 9)] bittt_node_rpmpmmpppmmmmpStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpppmmmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmpStage0Area0_checked, bittt_node_rpmpmmpppmmmmpStage0Area1_checked, bittt_node_rpmpmmpppmmmmpStage0Area2_checked, bittt_node_rpmpmmpppmmmmpStage0Area3_checked, bittt_node_rpmpmmpppmmmmpStage0Area4_checked, bittt_node_rpmpmmpppmmmmpStage0Area5_checked, bittt_node_rpmpmmpppmmmmpStage0Area6_checked, bittt_node_rpmpmmpppmmmmpStage0Area7_checked, bittt_node_rpmpmmpppmmmmpStage0Area8_checked, bittt_node_rpmpmmpppmmmmpStage0Area9_checked, bittt_node_rpmpmmpppmmmmpStage0Area10_checked, bittt_node_rpmpmmpppmmmmpStage0Area11_checked, bittt_node_rpmpmmpppmmmmpStage0Area12_checked, bittt_node_rpmpmmpppmmmmpStage0Area13_checked, bittt_node_rpmpmmpppmmmmpStage0Area14_checked]

theorem bittt_node_rpmpmmpppmmmmpStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts5 bittt_node_rpmpmmpppmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts5 bittt_node_rpmpmmpppmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpStage0.coordinate.factors (16,7)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts5 bittt_node_rpmpmmpppmmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage0Factors_checked : bittt_node_rpmpmmpppmmmmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts5 bittt_node_rpmpmmpppmmmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmpStage0Factors0_checked, bittt_node_rpmpmmpppmmmmpStage0Factors1_checked, bittt_node_rpmpmmpppmmmmpStage0Factors2_checked]

def bittt_node_rpmpmmpppmmmmpStage0CutData1 : List Cut := (bittt_node_rpmpmmpppmmmmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmmmmpStage0CutBox1 : Box := [((mkRat (83341) 200000), (mkRat (90049) 100000)), ((mkRat (428833) 1000000), (mkRat (90049) 100000)), ((mkRat (103277) 1000000), (mkRat (26213) 100000)), ((mkRat (103277) 1000000), (mkRat (395613) 1000000)), ((mkRat (2859) 12500), (mkRat (20847) 31250)), ((mkRat (116591) 1000000), (mkRat (142209) 250000)), ((mkRat (225457) 1000000), (mkRat (312571) 500000)), ((mkRat (347379) 1000000), (mkRat (880327) 1000000)), ((mkRat (35541) 50000), 1), ((mkRat (767411) 1000000), (mkRat (880327) 1000000)), ((mkRat (50297) 100000), (mkRat (88033) 100000)), ((mkRat (887029) 1000000), 1), ((mkRat (478777) 1000000), (mkRat (86259) 100000)), ((mkRat (356031) 1000000), (mkRat (388497) 500000))]
theorem bittt_node_rpmpmmpppmmmmpStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0CutData1 = some bittt_node_rpmpmmpppmmmmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpStage0CutData2 : List Cut := (bittt_node_rpmpmmpppmmmmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmmmmpStage0CutBox2 : Box := [((mkRat (83341) 200000), (mkRat (900337) 1000000)), ((mkRat (428833) 1000000), (mkRat (90049) 100000)), ((mkRat (103277) 1000000), (mkRat (26213) 100000)), ((mkRat (103277) 1000000), (mkRat (395613) 1000000)), ((mkRat (2859) 12500), (mkRat (20847) 31250)), ((mkRat (116591) 1000000), (mkRat (568379) 1000000)), ((mkRat (225457) 1000000), (mkRat (312571) 500000)), ((mkRat (347379) 1000000), (mkRat (880327) 1000000)), ((mkRat (35541) 50000), 1), ((mkRat (767411) 1000000), (mkRat (220079) 250000)), ((mkRat (503123) 1000000), (mkRat (880317) 1000000)), ((mkRat (887029) 1000000), 1), ((mkRat (478777) 1000000), (mkRat (86259) 100000)), ((mkRat (356031) 1000000), (mkRat (388497) 500000))]
theorem bittt_node_rpmpmmpppmmmmpStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpStage0CutBox1 bittt_node_rpmpmmpppmmmmpStage0CutData2 = some bittt_node_rpmpmmpppmmmmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpStage0CutData3 : List Cut := (bittt_node_rpmpmmpppmmmmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmmmmpStage0CutBox3 : Box := [((mkRat (83341) 200000), (mkRat (900337) 1000000)), ((mkRat (428833) 1000000), (mkRat (90049) 100000)), ((mkRat (103277) 1000000), (mkRat (26213) 100000)), ((mkRat (103277) 1000000), (mkRat (395613) 1000000)), ((mkRat (2859) 12500), (mkRat (20847) 31250)), ((mkRat (116591) 1000000), (mkRat (568379) 1000000)), ((mkRat (45109) 200000), (mkRat (62427) 100000)), ((mkRat (347379) 1000000), (mkRat (220079) 250000)), ((mkRat (35541) 50000), 1), ((mkRat (767411) 1000000), (mkRat (220079) 250000)), ((mkRat (503123) 1000000), (mkRat (880317) 1000000)), ((mkRat (887029) 1000000), 1), ((mkRat (478777) 1000000), (mkRat (172511) 200000)), ((mkRat (356031) 1000000), (mkRat (7761) 10000))]
theorem bittt_node_rpmpmmpppmmmmpStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpStage0CutBox2 bittt_node_rpmpmmpppmmmmpStage0CutData3 = some bittt_node_rpmpmmpppmmmmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpStage0CutData4 : List Cut := (bittt_node_rpmpmmpppmmmmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmmmmpStage0CutBox4 : Box := [((mkRat (83341) 200000), (mkRat (900337) 1000000)), ((mkRat (428833) 1000000), (mkRat (90049) 100000)), ((mkRat (103277) 1000000), (mkRat (26213) 100000)), ((mkRat (103277) 1000000), (mkRat (395613) 1000000)), ((mkRat (114633) 500000), (mkRat (20847) 31250)), ((mkRat (116621) 1000000), (mkRat (568379) 1000000)), ((mkRat (45109) 200000), (mkRat (62427) 100000)), ((mkRat (43623) 125000), (mkRat (220079) 250000)), ((mkRat (35541) 50000), 1), ((mkRat (767411) 1000000), (mkRat (220079) 250000)), ((mkRat (503123) 1000000), (mkRat (880317) 1000000)), ((mkRat (887029) 1000000), 1), ((mkRat (95837) 200000), (mkRat (172511) 200000)), ((mkRat (72021) 200000), (mkRat (7761) 10000))]
theorem bittt_node_rpmpmmpppmmmmpStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpStage0CutBox3 bittt_node_rpmpmmpppmmmmpStage0CutData4 = some bittt_node_rpmpmmpppmmmmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpStage0CutData5 : List Cut := (bittt_node_rpmpmmpppmmmmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpppmmmmpStage0CutBox5 : Box := [((mkRat (428833) 1000000), (mkRat (900337) 1000000)), ((mkRat (428833) 1000000), (mkRat (900337) 1000000)), ((mkRat (103277) 1000000), (mkRat (26213) 100000)), ((mkRat (103277) 1000000), (mkRat (395573) 1000000)), ((mkRat (114633) 500000), (mkRat (33349) 50000)), ((mkRat (116621) 1000000), (mkRat (568379) 1000000)), ((mkRat (45109) 200000), (mkRat (62427) 100000)), ((mkRat (43623) 125000), (mkRat (220079) 250000)), ((mkRat (35541) 50000), 1), ((mkRat (767411) 1000000), (mkRat (220079) 250000)), ((mkRat (503123) 1000000), (mkRat (880317) 1000000)), ((mkRat (177419) 200000), 1), ((mkRat (95837) 200000), (mkRat (172511) 200000)), ((mkRat (72021) 200000), (mkRat (7761) 10000))]
theorem bittt_node_rpmpmmpppmmmmpStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpStage0CutBox4 bittt_node_rpmpmmpppmmmmpStage0CutData5 = some bittt_node_rpmpmmpppmmmmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpStage0CutData6 : List Cut := (bittt_node_rpmpmmpppmmmmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpppmmmmpStage0CutBox6 : Box := [((mkRat (428833) 1000000), (mkRat (900337) 1000000)), ((mkRat (428833) 1000000), (mkRat (900337) 1000000)), ((mkRat (51647) 500000), (mkRat (16381) 62500)), ((mkRat (51647) 500000), (mkRat (395573) 1000000)), ((mkRat (114633) 500000), (mkRat (33349) 50000)), ((mkRat (116621) 1000000), (mkRat (568379) 1000000)), ((mkRat (45109) 200000), (mkRat (62427) 100000)), ((mkRat (43623) 125000), (mkRat (220079) 250000)), ((mkRat (88859) 125000), 1), ((mkRat (191857) 250000), (mkRat (220079) 250000)), ((mkRat (503123) 1000000), (mkRat (880317) 1000000)), ((mkRat (177419) 200000), 1), ((mkRat (95837) 200000), (mkRat (172511) 200000)), ((mkRat (72021) 200000), (mkRat (7761) 10000))]
theorem bittt_node_rpmpmmpppmmmmpStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpStage0CutBox5 bittt_node_rpmpmmpppmmmmpStage0CutData6 = some bittt_node_rpmpmmpppmmmmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpStage0CutData7 : List Cut := (bittt_node_rpmpmmpppmmmmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpppmmmmpStage0CutBox7 : Box := [((mkRat (428833) 1000000), (mkRat (450141) 500000)), ((mkRat (428833) 1000000), (mkRat (900337) 1000000)), ((mkRat (51647) 500000), (mkRat (16381) 62500)), ((mkRat (51647) 500000), (mkRat (395573) 1000000)), ((mkRat (114633) 500000), (mkRat (33349) 50000)), ((mkRat (116621) 1000000), (mkRat (70967) 125000)), ((mkRat (45109) 200000), (mkRat (62427) 100000)), ((mkRat (43623) 125000), (mkRat (220079) 250000)), ((mkRat (88859) 125000), 1), ((mkRat (191857) 250000), (mkRat (220079) 250000)), ((mkRat (50317) 100000), (mkRat (880317) 1000000)), ((mkRat (177419) 200000), 1), ((mkRat (95837) 200000), (mkRat (862011) 1000000)), ((mkRat (72021) 200000), (mkRat (194011) 250000))]
theorem bittt_node_rpmpmmpppmmmmpStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpStage0CutBox6 bittt_node_rpmpmmpppmmmmpStage0CutData7 = some bittt_node_rpmpmmpppmmmmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpStage0CutData8 : List Cut := (bittt_node_rpmpmmpppmmmmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpppmmmmpStage0CutBox8 : Box := [((mkRat (428833) 1000000), (mkRat (450141) 500000)), ((mkRat (428833) 1000000), (mkRat (900337) 1000000)), ((mkRat (51647) 500000), (mkRat (16381) 62500)), ((mkRat (51647) 500000), (mkRat (395573) 1000000)), ((mkRat (229321) 1000000), (mkRat (33349) 50000)), ((mkRat (116681) 1000000), (mkRat (70967) 125000)), ((mkRat (112819) 500000), (mkRat (62427) 100000)), ((mkRat (174499) 500000), (mkRat (220079) 250000)), ((mkRat (88859) 125000), 1), ((mkRat (191857) 250000), (mkRat (220079) 250000)), ((mkRat (50317) 100000), (mkRat (880317) 1000000)), ((mkRat (177419) 200000), 1), ((mkRat (95837) 200000), (mkRat (862011) 1000000)), ((mkRat (72031) 200000), (mkRat (194011) 250000))]
theorem bittt_node_rpmpmmpppmmmmpStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpStage0CutBox7 bittt_node_rpmpmmpppmmmmpStage0CutData8 = some bittt_node_rpmpmmpppmmmmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpStage0CutData9 : List Cut := (bittt_node_rpmpmmpppmmmmpStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpppmmmmpStage0CutBox9 : Box := [((mkRat (428833) 1000000), (mkRat (450141) 500000)), ((mkRat (428833) 1000000), (mkRat (450141) 500000)), ((mkRat (51647) 500000), (mkRat (16381) 62500)), ((mkRat (51647) 500000), (mkRat (197781) 500000)), ((mkRat (229321) 1000000), (mkRat (133379) 200000)), ((mkRat (116681) 1000000), (mkRat (70967) 125000)), ((mkRat (112819) 500000), (mkRat (62427) 100000)), ((mkRat (174499) 500000), (mkRat (220079) 250000)), ((mkRat (88859) 125000), 1), ((mkRat (191857) 250000), (mkRat (220079) 250000)), ((mkRat (50317) 100000), (mkRat (880317) 1000000)), ((mkRat (177423) 200000), 1), ((mkRat (95849) 200000), (mkRat (862011) 1000000)), ((mkRat (72031) 200000), (mkRat (194011) 250000))]
theorem bittt_node_rpmpmmpppmmmmpStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpStage0CutBox8 bittt_node_rpmpmmpppmmmmpStage0CutData9 = some bittt_node_rpmpmmpppmmmmpStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpStage0CutData10 : List Cut := (bittt_node_rpmpmmpppmmmmpStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpppmmmmpStage0CutBox10 : Box := [((mkRat (428833) 1000000), (mkRat (450133) 500000)), ((mkRat (428833) 1000000), (mkRat (450133) 500000)), ((mkRat (51647) 500000), (mkRat (16381) 62500)), ((mkRat (51647) 500000), (mkRat (197781) 500000)), ((mkRat (229321) 1000000), (mkRat (133379) 200000)), ((mkRat (116681) 1000000), (mkRat (567649) 1000000)), ((mkRat (112827) 500000), (mkRat (62427) 100000)), ((mkRat (174499) 500000), (mkRat (220079) 250000)), ((mkRat (710887) 1000000), 1), ((mkRat (191857) 250000), (mkRat (220079) 250000)), ((mkRat (50317) 100000), (mkRat (880317) 1000000)), ((mkRat (177423) 200000), 1), ((mkRat (95849) 200000), (mkRat (862011) 1000000)), ((mkRat (72031) 200000), (mkRat (194011) 250000))]
theorem bittt_node_rpmpmmpppmmmmpStage0Cut10_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpStage0CutBox9 bittt_node_rpmpmmpppmmmmpStage0CutData10 = some bittt_node_rpmpmmpppmmmmpStage0CutBox10 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0.coordinate.updates = some bittt_node_rpmpmmpppmmmmpStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmmmmpStage0CutData1 ++ (bittt_node_rpmpmmpppmmmmpStage0CutData2 ++ (bittt_node_rpmpmmpppmmmmpStage0CutData3 ++ (bittt_node_rpmpmmpppmmmmpStage0CutData4 ++ (bittt_node_rpmpmmpppmmmmpStage0CutData5 ++ (bittt_node_rpmpmmpppmmmmpStage0CutData6 ++ (bittt_node_rpmpmmpppmmmmpStage0CutData7 ++ (bittt_node_rpmpmmpppmmmmpStage0CutData8 ++ (bittt_node_rpmpmmpppmmmmpStage0CutData9 ++ (bittt_node_rpmpmmpppmmmmpStage0CutData10)))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmmmmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmmmmpStage0CutBox10 = bittt_node_rpmpmmpppmmmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpStage0Input updates = some bittt_node_rpmpmmpppmmmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpStage0Cut9_checked (bittt_node_rpmpmmpppmmmmpStage0Cut10_checked)))))))))))

theorem bittt_node_rpmpmmpppmmmmpStage0Coordinate_checked :
    bittt_node_rpmpmmpppmmmmpStage0.coordinate.check .bittt bittt_node_rpmpmmpppmmmmpStage0Input bittt_node_rpmpmmpppmmmmpStage0Facts5 bittt_node_rpmpmmpppmmmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmmmpStage0Factors_checked bittt_node_rpmpmmpppmmmmpStage0Cuts_checked

theorem bittt_node_rpmpmmpppmmmmpStage0_checked : bittt_node_rpmpmmpppmmmmpStage0.check .bittt bittt_node_rpmpmmpppmmmmpStage0Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmmmpStage0Signs_checked bittt_node_rpmpmmpppmmmmpStage0Area_checked (bittt_node_rpmpmmpppmmmmpStage0Records_eq ▸ bittt_node_rpmpmmpppmmmmpStage0Coordinate_checked)

def bittt_node_rpmpmmpppmmmmpStage1Input : Box := [((mkRat (428833) 1000000), (mkRat (450133) 500000)), ((mkRat (428833) 1000000), (mkRat (450133) 500000)), ((mkRat (51647) 500000), (mkRat (16381) 62500)), ((mkRat (51647) 500000), (mkRat (197781) 500000)), ((mkRat (229321) 1000000), (mkRat (133379) 200000)), ((mkRat (116681) 1000000), (mkRat (567649) 1000000)), ((mkRat (112827) 500000), (mkRat (62427) 100000)), ((mkRat (174499) 500000), (mkRat (220079) 250000)), ((mkRat (710887) 1000000), 1), ((mkRat (191857) 250000), (mkRat (220079) 250000)), ((mkRat (50317) 100000), (mkRat (880317) 1000000)), ((mkRat (177423) 200000), 1), ((mkRat (95849) 200000), (mkRat (862011) 1000000)), ((mkRat (72031) 200000), (mkRat (194011) 250000))]

def bittt_node_rpmpmmpppmmmmpStage1Facts0 : List SFact := (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))

def bittt_node_rpmpmmpppmmmmpStage1SignData1 : List SignStep := (bittt_node_rpmpmmpppmmmmpStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmmpStage1Facts1 : List SFact := bittt_node_rpmpmmpppmmmmpStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpStage1Facts0
theorem bittt_node_rpmpmmpppmmmmpStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts0 bittt_node_rpmpmmpppmmmmpStage1SignData1 = some bittt_node_rpmpmmpppmmmmpStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpStage1SignData2 : List SignStep := (bittt_node_rpmpmmpppmmmmpStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmmpStage1Facts2 : List SFact := bittt_node_rpmpmmpppmmmmpStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpStage1Facts1
theorem bittt_node_rpmpmmpppmmmmpStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts1 bittt_node_rpmpmmpppmmmmpStage1SignData2 = some bittt_node_rpmpmmpppmmmmpStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpStage1SignData3 : List SignStep := (bittt_node_rpmpmmpppmmmmpStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmmpStage1Facts3 : List SFact := bittt_node_rpmpmmpppmmmmpStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpStage1Facts2
theorem bittt_node_rpmpmmpppmmmmpStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts2 bittt_node_rpmpmmpppmmmmpStage1SignData3 = some bittt_node_rpmpmmpppmmmmpStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpStage1SignData4 : List SignStep := (bittt_node_rpmpmmpppmmmmpStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmmpStage1Facts4 : List SFact := bittt_node_rpmpmmpppmmmmpStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpStage1Facts3
theorem bittt_node_rpmpmmpppmmmmpStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts3 bittt_node_rpmpmmpppmmmmpStage1SignData4 = some bittt_node_rpmpmmpppmmmmpStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpStage1SignData5 : List SignStep := (bittt_node_rpmpmmpppmmmmpStage1.signs.drop 32).take 6
def bittt_node_rpmpmmpppmmmmpStage1Facts5 : List SFact := bittt_node_rpmpmmpppmmmmpStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpStage1Facts4
theorem bittt_node_rpmpmmpppmmmmpStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts4 bittt_node_rpmpmmpppmmmmpStage1SignData5 = some bittt_node_rpmpmmpppmmmmpStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts0 bittt_node_rpmpmmpppmmmmpStage1.signs = some bittt_node_rpmpmmpppmmmmpStage1Facts5 := by
  let chunks := bittt_node_rpmpmmpppmmmmpStage1SignData1 ++ (bittt_node_rpmpmmpppmmmmpStage1SignData2 ++ (bittt_node_rpmpmmpppmmmmpStage1SignData3 ++ (bittt_node_rpmpmmpppmmmmpStage1SignData4 ++ (bittt_node_rpmpmmpppmmmmpStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts0 steps = some bittt_node_rpmpmmpppmmmmpStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmmpStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmpStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmpStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmpStage1Signs4_checked (bittt_node_rpmpmmpppmmmmpStage1Signs5_checked)))))

theorem bittt_node_rpmpmmpppmmmmpStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpStage1.area.seeds (40,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage1Seeds_checked : bittt_node_rpmpmmpppmmmmpStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmpStage1Seeds0_checked, bittt_node_rpmpmmpppmmmmpStage1Seeds1_checked, bittt_node_rpmpmmpppmmmmpStage1Seeds2_checked, bittt_node_rpmpmmpppmmmmpStage1Seeds3_checked, bittt_node_rpmpmmpppmmmmpStage1Seeds4_checked, bittt_node_rpmpmmpppmmmmpStage1Seeds5_checked]

def bittt_node_rpmpmmpppmmmmpStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (28010149439) 31250000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (45333430301) 125000000000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (450133) 500000))⟩,
    ⟨24, false, ((mkRat (450133) 500000))⟩,
    ⟨34, false, ((mkRat (247332587391) 250000000000))⟩,
    ⟨37, false, ((mkRat (403442819111) 500000000000))⟩,
    ⟨38, false, ((mkRat (47401277901) 50000000000))⟩,
    ⟨48, false, ((mkRat (78868334319) 100000000000))⟩,
    ⟨49, false, ((mkRat (82480914943) 100000000000))⟩,
    ⟨345, false, ((mkRat (349540809903) 500000000000))⟩,
    ⟨347, false, ((mkRat (174190072383) 250000000000))⟩,
    ⟨358, false, ((mkRat (689470287053) 1000000000000))⟩,
    ⟨458, false, ((mkRat (686359179337) 1000000000000))⟩,
    ⟨39, false, ((mkRat (310443) 500000))⟩,
    ⟨45, true, ((mkRat (176047) 1000000))⟩,
    ⟨58, true, ((mkRat (117881) 1000000))⟩,
    ⟨347, true, ((mkRat (292169) 1000000))⟩,
    ⟨379, true, ((mkRat (95449) 1000000))⟩,
    ⟨46, true, ((mkRat (142659) 1000000))⟩,
    ⟨78, true, ((mkRat (70519) 500000))⟩,
    ⟨356, true, ((mkRat (64317) 500000))⟩,
    ⟨245, true, ((mkRat (131021) 1000000))⟩,
    ⟨89, true, ((mkRat (175701) 1000000))⟩,
    ⟨489, true, ((mkRat (97317) 1000000))⟩,
    ⟨479, true, ((mkRat (143387) 1000000))⟩,
    ⟨47, true, ((mkRat (47701) 125000))⟩,
    ⟨49, true, ((mkRat (184219) 500000))⟩,
    ⟨36, true, ((mkRat (157317) 500000))⟩,
    ⟨39, false, ((mkRat (618437) 1000000))⟩,
    ⟨48, true, ((mkRat (328659) 1000000))⟩,
    ⟨345, true, ((mkRat (157317) 500000))⟩,
    ⟨347, true, ((mkRat (82959) 250000))⟩,
    ⟨348, true, ((mkRat (283317) 1000000))⟩,
    ⟨359, true, ((mkRat (120069) 1000000))⟩,
    ⟨678, true, ((mkRat (19503) 200000))⟩,
    ⟨489, true, ((mkRat (35703) 250000))⟩,
    ⟨689, true, ((mkRat (115999) 1000000))⟩,
    ⟨45, true, ((mkRat (190193) 1000000))⟩,
    ⟨57, true, ((mkRat (29587) 250000))⟩,
    ⟨58, true, ((mkRat (4087) 31250))⟩,
    ⟨345, false, ((mkRat (169449) 250000))⟩,
    ⟨569, true, ((mkRat (28733) 250000))⟩,
    ⟨678, true, ((mkRat (6151) 62500))⟩,
    ⟨46, true, ((mkRat (3727) 25000))⟩,
    ⟨69, true, ((mkRat (24579) 200000))⟩,
    ⟨39, true, ((mkRat (306069) 1000000))⟩,
    ⟨48, true, ((mkRat (8377) 25000))⟩,
    ⟨348, true, ((mkRat (82203) 250000))⟩,
    ⟨368, true, ((mkRat (301999) 1000000))⟩,
    ⟨459, true, ((mkRat (75233) 250000))⟩,
    ⟨379, true, ((mkRat (19621) 200000))⟩,
    ⟨78, true, ((mkRat (71783) 500000))⟩,
    ⟨356, true, ((mkRat (134357) 1000000))⟩,
    ⟨89, true, ((mkRat (182687) 1000000))⟩,
    ⟨479, true, ((mkRat (154859) 1000000))⟩,
    ⟨47, true, ((mkRat (16851) 40000))⟩,
    ⟨49, true, ((mkRat (370887) 1000000))⟩,
    ⟨36, true, ((mkRat (320357) 1000000))⟩,
    ⟨39, false, ((mkRat (615781) 1000000))⟩,
    ⟨345, true, ((mkRat (320357) 1000000))⟩,
    ⟨347, true, ((mkRat (86491) 250000))⟩,
    ⟨359, true, ((mkRat (124009) 1000000))⟩,
    ⟨357, true, ((mkRat (257247) 1000000))⟩,
    ⟨358, false, ((mkRat (68899) 100000))⟩,
    ⟨489, true, ((mkRat (37403) 250000))⟩,
    ⟨689, true, ((mkRat (119143) 1000000))⟩,
    ⟨45, true, ((mkRat (23923) 125000))⟩,
    ⟨57, true, ((mkRat (59429) 500000))⟩,
    ⟨58, true, ((mkRat (33101) 250000))⟩,
    ⟨345, false, ((mkRat (676453) 1000000))⟩,
    ⟨568, true, ((mkRat (2008) 15625))⟩,
    ⟨569, true, ((mkRat (58759) 500000))⟩,
    ⟨678, true, ((mkRat (98701) 1000000))⟩,
    ⟨46, true, ((mkRat (7477) 50000))⟩,
    ⟨69, true, ((mkRat (15461) 125000))⟩,
    ⟨36, true, ((mkRat (162423) 500000))⟩,
    ⟨39, true, ((mkRat (310009) 1000000))⟩,
    ⟨48, true, ((mkRat (16777) 50000))⟩,
    ⟨348, true, ((mkRat (83903) 250000))⟩,
    ⟨368, true, ((mkRat (305143) 1000000))⟩,
    ⟨459, true, ((mkRat (151759) 500000))⟩,
    ⟨379, true, ((mkRat (98491) 1000000))⟩,
    ⟨78, true, ((mkRat (148861) 1000000))⟩,
    ⟨356, true, ((mkRat (135223) 1000000))⟩,
    ⟨89, true, ((mkRat (184301) 1000000))⟩,
    ⟨479, true, ((mkRat (15571) 100000))⟩,
    ⟨47, true, ((mkRat (435403) 1000000))⟩,
    ⟨49, true, ((mkRat (373543) 1000000))⟩,
    ⟨39, false, ((mkRat (123079) 200000))⟩,
    ⟨345, true, ((mkRat (321223) 1000000))⟩,
    ⟨347, true, ((mkRat (347201) 1000000))⟩,
    ⟨359, true, ((mkRat (62291) 500000))⟩,
    ⟨357, true, ((mkRat (25797) 100000))⟩,
    ⟨358, false, ((mkRat (688391) 1000000))⟩,
    ⟨489, true, ((mkRat (18821) 125000))⟩,
    ⟨689, true, ((mkRat (119641) 1000000))⟩,
    ⟨45, true, ((mkRat (38381) 200000))⟩,
    ⟨57, true, ((mkRat (118933) 1000000))⟩,
    ⟨58, true, ((mkRat (13273) 100000))⟩,
    ⟨345, false, ((mkRat (21133) 31250))⟩,
    ⟨568, true, ((mkRat (25817) 200000))⟩,
    ⟨569, true, ((mkRat (117823) 1000000))⟩,
    ⟨678, true, ((mkRat (49649) 500000))⟩,
    ⟨46, true, ((mkRat (29931) 200000))⟩,
    ⟨69, true, ((mkRat (124321) 1000000))⟩,
    ⟨36, true, ((mkRat (325517) 1000000))⟩,
    ⟨39, true, ((mkRat (155291) 500000))⟩,
    ⟨48, true, ((mkRat (67131) 200000))⟩,
    ⟨348, true, ((mkRat (42071) 125000))⟩,
    ⟨368, true, ((mkRat (305641) 1000000))⟩,
    ⟨459, true, ((mkRat (303823) 1000000))⟩,
    ⟨379, true, ((mkRat (24637) 250000))⟩,
    ⟨78, true, ((mkRat (75373) 500000))⟩,
    ⟨356, true, ((mkRat (33841) 250000))⟩,
    ⟨89, true, ((mkRat (184681) 1000000))⟩,
    ⟨479, true, ((mkRat (38959) 250000))⟩,
    ⟨47, true, ((mkRat (2729) 6250))⟩,
    ⟨49, true, ((mkRat (373929) 1000000))⟩,
    ⟨39, false, ((mkRat (307669) 500000))⟩,
    ⟨345, true, ((mkRat (80341) 250000))⟩,
    ⟨347, true, ((mkRat (43423) 125000))⟩,
    ⟨359, true, ((mkRat (24933) 200000))⟩,
    ⟨357, true, ((mkRat (258087) 1000000))⟩,
    ⟨358, false, ((mkRat (688303) 1000000))⟩,
    ⟨489, true, ((mkRat (150709) 1000000))⟩,
    ⟨689, true, ((mkRat (29983) 250000))⟩,
    ⟨45, true, ((mkRat (191981) 1000000))⟩,
    ⟨57, true, ((mkRat (3717) 31250))⟩,
    ⟨58, true, ((mkRat (83) 625))⟩,
    ⟨345, false, ((mkRat (676227) 1000000))⟩,
    ⟨568, true, ((mkRat (16151) 125000))⟩,
    ⟨569, true, ((mkRat (117859) 1000000))⟩,
    ⟨678, true, ((mkRat (99511) 1000000))⟩,
    ⟨46, true, ((mkRat (18709) 125000))⟩,
    ⟨69, true, ((mkRat (1944) 15625))⟩,
    ⟨36, true, ((mkRat (16283) 50000))⟩,
    ⟨39, true, ((mkRat (62133) 200000))⟩,
    ⟨48, true, ((mkRat (41959) 125000))⟩,
    ⟨348, true, ((mkRat (336709) 1000000))⟩,
    ⟨368, true, ((mkRat (76483) 250000))⟩,
    ⟨459, true, ((mkRat (303859) 1000000))⟩,
    ⟨379, true, ((mkRat (24639) 250000))⟩,
    ⟨78, true, ((mkRat (2358) 15625))⟩,
    ⟨356, true, ((mkRat (135389) 1000000))⟩,
    ⟨479, true, ((mkRat (31171) 200000))⟩,
    ⟨47, true, ((mkRat (436823) 1000000))⟩,
    ⟨49, true, ((mkRat (186993) 500000))⟩,
    ⟨39, false, ((mkRat (61533) 100000))⟩,
    ⟨345, true, ((mkRat (321389) 1000000))⟩,
    ⟨347, true, ((mkRat (347411) 1000000))⟩,
    ⟨359, true, ((mkRat (62339) 500000))⟩,
    ⟨357, true, ((mkRat (258107) 1000000))⟩,
    ⟨358, false, ((mkRat (68829) 100000))⟩,
    ⟨489, true, ((mkRat (15073) 100000))⟩,
    ⟨689, true, ((mkRat (7503) 62500))⟩,
    ⟨45, true, ((mkRat (23999) 125000))⟩,
    ⟨345, false, ((mkRat (676223) 1000000))⟩,
    ⟨569, true, ((mkRat (14733) 125000))⟩,
    ⟨678, true, ((mkRat (99529) 1000000))⟩,
    ⟨46, true, ((mkRat (74837) 500000))⟩,
    ⟨69, true, ((mkRat (31109) 250000))⟩,
    ⟨39, true, ((mkRat (155339) 500000))⟩,
    ⟨48, true, ((mkRat (167837) 500000))⟩,
    ⟨348, true, ((mkRat (33673) 100000))⟩,
    ⟨368, true, ((mkRat (4782) 15625))⟩,
    ⟨459, true, ((mkRat (37983) 125000))⟩,
    ⟨379, true, ((mkRat (98557) 1000000))⟩,
    ⟨78, true, ((mkRat (18867) 125000))⟩,
    ⟨479, true, ((mkRat (155857) 1000000))⟩,
    ⟨47, true, ((mkRat (8737) 20000))⟩,
    ⟨49, true, ((mkRat (186997) 500000))⟩,
    ⟨39, false, ((mkRat (615329) 1000000))⟩,
    ⟨347, true, ((mkRat (173707) 500000))⟩,
    ⟨359, true, ((mkRat (124679) 1000000))⟩,
    ⟨489, true, ((mkRat (150733) 1000000))⟩,
    ⟨689, true, ((mkRat (120069) 1000000))⟩,
    ⟨45, true, ((mkRat (95997) 500000))⟩,
    ⟨57, true, ((mkRat (59473) 500000))⟩,
    ⟨678, true, ((mkRat (24883) 250000))⟩,
    ⟨39, true, ((mkRat (310679) 1000000))⟩,
    ⟨348, true, ((mkRat (336733) 1000000))⟩,
    ⟨368, true, ((mkRat (306069) 1000000))⟩,
    ⟨257, true, ((mkRat (2588) 15625))⟩,
    ⟨479, true, ((mkRat (77929) 500000))⟩,
    ⟨27, true, ((mkRat (188789) 500000))⟩,
    ⟨359, true, ((mkRat (3117) 25000))⟩,
    ⟨689, true, ((mkRat (15009) 125000))⟩,
    ⟨679, true, ((mkRat (25103) 250000))⟩,
    ⟨39, true, ((mkRat (7767) 25000))⟩,
    ⟨367, true, ((mkRat (291969) 1000000))⟩,
    ⟨368, true, ((mkRat (38259) 125000))⟩,
    ⟨689, true, ((mkRat (120073) 1000000))⟩,
    ⟨568, true, ((mkRat (25859) 200000))⟩,
    ⟨36, true, ((mkRat (162881) 500000))⟩]
theorem bittt_node_rpmpmmpppmmmmpStage1Records_eq : bittt_node_rpmpmmpppmmmmpStage1Records = bittt_node_rpmpmmpppmmmmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmmpStage1Area0_checked :
    bittt_node_rpmpmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts5 bittt_node_rpmpmmpppmmmmpStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage1Area1_checked :
    bittt_node_rpmpmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts5 bittt_node_rpmpmmpppmmmmpStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage1Area2_checked :
    bittt_node_rpmpmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts5 bittt_node_rpmpmmpppmmmmpStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage1Area3_checked :
    bittt_node_rpmpmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts5 bittt_node_rpmpmmpppmmmmpStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage1Area4_checked :
    bittt_node_rpmpmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts5 bittt_node_rpmpmmpppmmmmpStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage1Area5_checked :
    bittt_node_rpmpmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts5 bittt_node_rpmpmmpppmmmmpStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage1Area6_checked :
    bittt_node_rpmpmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts5 bittt_node_rpmpmmpppmmmmpStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage1Area7_checked :
    bittt_node_rpmpmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts5 bittt_node_rpmpmmpppmmmmpStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage1Area8_checked :
    bittt_node_rpmpmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts5 bittt_node_rpmpmmpppmmmmpStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage1Area9_checked :
    bittt_node_rpmpmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts5 bittt_node_rpmpmmpppmmmmpStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage1Area10_checked :
    bittt_node_rpmpmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts5 bittt_node_rpmpmmpppmmmmpStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage1Area11_checked :
    bittt_node_rpmpmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts5 bittt_node_rpmpmmpppmmmmpStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage1Area12_checked :
    bittt_node_rpmpmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts5 bittt_node_rpmpmmpppmmmmpStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage1Area13_checked :
    bittt_node_rpmpmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts5 bittt_node_rpmpmmpppmmmmpStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage1Area14_checked :
    bittt_node_rpmpmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts5 bittt_node_rpmpmmpppmmmmpStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage1Area15_checked :
    bittt_node_rpmpmmpppmmmmpStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts5 bittt_node_rpmpmmpppmmmmpStage1Records (180,1) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage1Area_checked :
    bittt_node_rpmpmmpppmmmmpStage1.area.check .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 1)] bittt_node_rpmpmmpppmmmmpStage1Records_eq (by decide +kernel) bittt_node_rpmpmmpppmmmmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmpStage1Area0_checked, bittt_node_rpmpmmpppmmmmpStage1Area1_checked, bittt_node_rpmpmmpppmmmmpStage1Area2_checked, bittt_node_rpmpmmpppmmmmpStage1Area3_checked, bittt_node_rpmpmmpppmmmmpStage1Area4_checked, bittt_node_rpmpmmpppmmmmpStage1Area5_checked, bittt_node_rpmpmmpppmmmmpStage1Area6_checked, bittt_node_rpmpmmpppmmmmpStage1Area7_checked, bittt_node_rpmpmmpppmmmmpStage1Area8_checked, bittt_node_rpmpmmpppmmmmpStage1Area9_checked, bittt_node_rpmpmmpppmmmmpStage1Area10_checked, bittt_node_rpmpmmpppmmmmpStage1Area11_checked, bittt_node_rpmpmmpppmmmmpStage1Area12_checked, bittt_node_rpmpmmpppmmmmpStage1Area13_checked, bittt_node_rpmpmmpppmmmmpStage1Area14_checked, bittt_node_rpmpmmpppmmmmpStage1Area15_checked]

theorem bittt_node_rpmpmmpppmmmmpStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts5 bittt_node_rpmpmmpppmmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage1Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpStage1.coordinate.factors (8,2)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts5 bittt_node_rpmpmmpppmmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage1Factors_checked : bittt_node_rpmpmmpppmmmmpStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts5 bittt_node_rpmpmmpppmmmmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmpStage1Factors0_checked, bittt_node_rpmpmmpppmmmmpStage1Factors1_checked]

def bittt_node_rpmpmmpppmmmmpStage1CutData1 : List Cut := (bittt_node_rpmpmmpppmmmmpStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmmmmpStage1CutBox1 : Box := [((mkRat (428833) 1000000), (mkRat (450133) 500000)), ((mkRat (428911) 1000000), (mkRat (450133) 500000)), ((mkRat (51647) 500000), (mkRat (16381) 62500)), ((mkRat (51647) 500000), (mkRat (197781) 500000)), ((mkRat (229341) 1000000), (mkRat (133379) 200000)), ((mkRat (116681) 1000000), (mkRat (567649) 1000000)), ((mkRat (112827) 500000), (mkRat (624247) 1000000)), ((mkRat (34907) 100000), (mkRat (220079) 250000)), ((mkRat (710887) 1000000), 1), ((mkRat (191857) 250000), (mkRat (220079) 250000)), ((mkRat (50317) 100000), (mkRat (880317) 1000000)), ((mkRat (177423) 200000), 1), ((mkRat (95849) 200000), (mkRat (862011) 1000000)), ((mkRat (72031) 200000), (mkRat (77601) 100000))]
theorem bittt_node_rpmpmmpppmmmmpStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1CutData1 = some bittt_node_rpmpmmpppmmmmpStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpStage1CutData2 : List Cut := (bittt_node_rpmpmmpppmmmmpStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmmmmpStage1CutBox2 : Box := [((mkRat (428911) 1000000), (mkRat (450133) 500000)), ((mkRat (428911) 1000000), (mkRat (450133) 500000)), ((mkRat (51647) 500000), (mkRat (16381) 62500)), ((mkRat (51647) 500000), (mkRat (197781) 500000)), ((mkRat (229341) 1000000), (mkRat (133379) 200000)), ((mkRat (116681) 1000000), (mkRat (567623) 1000000)), ((mkRat (112827) 500000), (mkRat (624247) 1000000)), ((mkRat (34907) 100000), (mkRat (220079) 250000)), ((mkRat (710887) 1000000), 1), ((mkRat (191857) 250000), (mkRat (220079) 250000)), ((mkRat (50317) 100000), (mkRat (880317) 1000000)), ((mkRat (177423) 200000), 1), ((mkRat (479259) 1000000), (mkRat (862001) 1000000)), ((mkRat (360183) 1000000), (mkRat (77601) 100000))]
theorem bittt_node_rpmpmmpppmmmmpStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpStage1CutBox1 bittt_node_rpmpmmpppmmmmpStage1CutData2 = some bittt_node_rpmpmmpppmmmmpStage1CutBox2 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1.coordinate.updates = some bittt_node_rpmpmmpppmmmmpStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmmmmpStage1CutData1 ++ (bittt_node_rpmpmmpppmmmmpStage1CutData2)
  have hUpdates : chunks = bittt_node_rpmpmmpppmmmmpStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmmmmpStage1CutBox2 = bittt_node_rpmpmmpppmmmmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpStage1Input updates = some bittt_node_rpmpmmpppmmmmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpStage1Cut1_checked (bittt_node_rpmpmmpppmmmmpStage1Cut2_checked)))

theorem bittt_node_rpmpmmpppmmmmpStage1Coordinate_checked :
    bittt_node_rpmpmmpppmmmmpStage1.coordinate.check .bittt bittt_node_rpmpmmpppmmmmpStage1Input bittt_node_rpmpmmpppmmmmpStage1Facts5 bittt_node_rpmpmmpppmmmmpStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmmmpStage1Factors_checked bittt_node_rpmpmmpppmmmmpStage1Cuts_checked

theorem bittt_node_rpmpmmpppmmmmpStage1_checked : bittt_node_rpmpmmpppmmmmpStage1.check .bittt bittt_node_rpmpmmpppmmmmpStage1Input (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmmmpStage1Signs_checked bittt_node_rpmpmmpppmmmmpStage1Area_checked (bittt_node_rpmpmmpppmmmmpStage1Records_eq ▸ bittt_node_rpmpmmpppmmmmpStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
