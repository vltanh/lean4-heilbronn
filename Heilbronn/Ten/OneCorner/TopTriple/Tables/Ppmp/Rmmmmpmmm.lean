module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmmpmmm of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmmmmpmmmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-47150107227) 250000000000)),
    .box (0, 3, 9) true ((mkRat (-261024887987) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (3770066789) 50000000000)),
    .box (0, 4, 9) false ((mkRat (-48717934803) 250000000000)),
    .box (1, 2, 9) true ((mkRat (12122511767) 250000000000)),
    .box (2, 6, 7) false ((mkRat (-51242633) 100000000000)),
    .box (2, 7, 9) true ((mkRat (7730296537) 100000000000)),
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 8, ((6, 8, 9), false)⟩ 7 8 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(6, 8, 9), [], 2, ((2, 6, 9), false)⟩ 0 2 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .capacity ⟨(1, 7, 8), [9], 6, ((1, 6, 8), false)⟩ true ((mkRat (343697944041) 500000000000)),
    .plucker ⟨1, 0, 6, 8, 9⟩ ((1, 6, 9), false)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (21074238653) 125000000000))),
    (.floor (0, 1, 3) false, ((mkRat (103051) 250000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (3251362101) 10000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (204503) 500000))),
    (.floor (0, 2, 7) true, ((mkRat (5930382497) 50000000000))),
    (.floor (0, 2, 8) true, ((mkRat (140503581647) 500000000000))),
    (.floor (0, 3, 4) true, ((mkRat (948735756037) 1000000000000))),
    (.floor (0, 3, 8) true, ((mkRat (501767976913) 1000000000000))),
    (.floor (0, 4, 7) false, ((mkRat (65168566861) 100000000000))),
    (.floor (1, 2, 8) true, ((mkRat (51734828983) 200000000000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989109943763) 1000000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (189535495567) 200000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (97004896283) 100000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (744002518133) 1000000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (7688417971) 10000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (17121936247) 20000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (131393503911) 200000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (307676834109) 500000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (450645175413) 1000000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (660499818327) 1000000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (581796661469) 1000000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (2224) 3125))),
    (.cap (2, 7, 8) true .box, ((mkRat (56569846229) 100000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (124343979) 195312500))),
    (.cap (4, 7, 8) true .box, ((mkRat (9869139) 19531250)))], #[⟨.relation (.fan (2, 3, 8) 9), [50, 24, 32], ⟨areaIndex (2, 3, 9), false, ((mkRat (395797) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [12, 2, 14, 1, 46], ⟨areaIndex (0, 1, 8), true, ((mkRat (214549) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 8, 26, 4, 49], ⟨areaIndex (0, 3, 7), true, ((mkRat (73339) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [19, 8, 27, 4, 41], ⟨areaIndex (2, 3, 4), true, ((mkRat (306691) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [27, 57, 30, 8, 41], ⟨areaIndex (3, 4, 7), true, ((mkRat (68143) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [27, 2, 14, 8, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (390649) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [27, 2, 14, 8, 46], ⟨areaIndex (0, 4, 8), true, ((mkRat (221201) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [28, 2, 15, 8, 46], ⟨areaIndex (0, 4, 9), true, ((mkRat (52009) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [20, 8, 25, 5, 49], ⟨areaIndex (0, 4, 6), true, ((mkRat (191173) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [59, 61, 35, 8, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (20939) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [59, 62, 36, 8, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (37353) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 6, 7, 8⟩), [35, 63, 33, 61, 42], ⟨areaIndex (4, 6, 8), true, ((mkRat (97397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [64, 56, 14, 9, 43], ⟨areaIndex (1, 3, 8), true, ((mkRat (284773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 2, 3, 4, 8⟩), [22, 32, 24, 65, 55], ⟨areaIndex (4, 8, 9), true, ((mkRat (100663) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 6 8), [13, 9, 66, 1, 16, 8, 48], ⟨areaIndex (0, 3, 6), true, ((mkRat (38843) 100000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 7 8), [35, 4, 23, 8, 21, 57, 41], ⟨areaIndex (2, 4, 7), true, ((mkRat (349873) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [29, 2, 16, 8, 67, 63, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (226639) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 6 7 8), [37, 2, 17, 63, 16, 10, 43], ⟨areaIndex (1, 6, 7), true, ((mkRat (23503) 125000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [8, 17, 59, 56, 57, 14, 42], ⟨areaIndex (1, 3, 8), true, ((mkRat (345199) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 2 3 4 6), [58, 16, 25, 11, 20, 73, 48], ⟨areaIndex (2, 3, 6), true, ((mkRat (187913) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 2 4 6 7), [20, 17, 33, 11, 70, 16, 48], ⟨areaIndex (2, 6, 7), true, ((mkRat (183163) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 0 1 3 4), [1, 70, 60, 6, 2, 18, 40], ⟨areaIndex (1, 2, 7), true, ((mkRat (40279) 200000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 8), [8, 23, 64, 6, 61, 18, 41], ⟨areaIndex (2, 4, 7), true, ((mkRat (22791) 62500))⟩⟩,
    ⟨.relation (.six 3 8 2 4 7 9), [77, 32, 36, 19, 22, 30, 53], ⟨areaIndex (2, 7, 9), true, ((mkRat (6739) 50000))⟩⟩,
    ⟨.relation (.six 4 7 2 3 8 9), [19, 36, 32, 77, 24, 59, 54], ⟨areaIndex (2, 3, 9), true, ((mkRat (143547) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 66, 8, 16, 2, 29, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (234907) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 4 7), [5, 37, 77, 80, 6, 66, 42], ⟨areaIndex (2, 6, 8), true, ((mkRat (217849) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [8, 37, 59, 80, 57, 66, 42], ⟨areaIndex (3, 6, 8), true, ((mkRat (1603) 5000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 39, 61, 31, 9, 36, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (138257) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [4, 68, 8, 24, 5, 32, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (102673) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [65, 8, 44], ⟨areaIndex (0, 3, 9), true, ((mkRat (65861) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [32, 85, 84], ⟨areaIndex (0, 3, 8), true, ((mkRat (627651) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [66, 63, 80], ⟨areaIndex (0, 4, 8), true, ((mkRat (523477) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [83, 84, 39], ⟨areaIndex (0, 7, 8), true, ((mkRat (28743) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [25, 71, 13], ⟨areaIndex (1, 3, 4), true, ((mkRat (412639) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [33, 13, 72], ⟨areaIndex (1, 4, 7), true, ((mkRat (46753) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [74, 20, 25], ⟨areaIndex (2, 3, 4), true, ((mkRat (373913) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [79, 24, 32], ⟨areaIndex (2, 3, 8), true, ((mkRat (329547) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [20, 75, 33], ⟨areaIndex (2, 4, 7), true, ((mkRat (369163) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [78, 24, 39], ⟨areaIndex (2, 7, 8), true, ((mkRat (16039) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [65, 32, 68], ⟨areaIndex (3, 4, 8), true, ((mkRat (13723) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 1, 3, true⟩, [40, 25, 63, 69, 1, 46], ⟨areaIndex (1, 3, 6), false, ((mkRat (429463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [40, 25, 63, 69, 87, 95], ⟨areaIndex (4, 6, 8), true, ((mkRat (14441) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [40, 25, 63, 69, 83, 31, 36], ⟨areaIndex (6, 7, 9), true, ((mkRat (55127) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [41, 32, 84, 85, 87, 95], ⟨areaIndex (4, 8, 9), true, ((mkRat (125709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [43, 97, 80, 63, 4, 91, 92], ⟨areaIndex (2, 3, 6), true, ((mkRat (9699) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 7, false⟩, [43, 97, 80, 63, 57, 59, 30], ⟨areaIndex (3, 6, 7), true, ((mkRat (115001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 2, 3, false⟩, [45, 39, 84, 83, 4, 18, 92], ⟨areaIndex (2, 3, 9), true, ((mkRat (169403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 2, false⟩, [48, 97, 16, 13, 0, 5, 7], ⟨areaIndex (0, 2, 6), true, ((mkRat (120703) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [48, 97, 16, 13, 1, 8, 86], ⟨areaIndex (0, 3, 6), true, ((mkRat (56739) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 7, false⟩, [48, 97, 16, 13, 3, 10, 88], ⟨areaIndex (0, 6, 7), true, ((mkRat (222031) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 7, false⟩, [48, 97, 16, 13, 76, 93, 94], ⟨areaIndex (2, 6, 7), true, ((mkRat (130327) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [49, 25, 20, 100, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (37147) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 3, true⟩, [49, 25, 20, 100, 4, 40], ⟨areaIndex (0, 3, 6), false, ((mkRat (348739) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 7, true⟩, [49, 25, 20, 100, 6, 57, 42], ⟨areaIndex (0, 6, 7), false, ((mkRat (329763) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 3, 8, true⟩, [49, 25, 20, 100, 50, 53], ⟨areaIndex (3, 6, 8), false, ((mkRat (539279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 3, true⟩, [50, 32, 24, 102, 4, 41], ⟨areaIndex (0, 3, 9), false, ((mkRat (7873) 12500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 6, true⟩, [50, 32, 24, 102, 103, 104, 80], ⟨areaIndex (0, 6, 9), true, ((mkRat (289093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [54, 39, 99, 36, 8, 57, 86], ⟨areaIndex (0, 3, 9), true, ((mkRat (191409) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 4, false⟩, [54, 39, 99, 36, 42, 43], ⟨areaIndex (0, 4, 9), false, ((mkRat (749909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [54, 39, 99, 36, 91, 18, 92], ⟨areaIndex (2, 3, 9), true, ((mkRat (94119) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [54, 39, 99, 36, 25, 101, 82], ⟨areaIndex (3, 6, 9), true, ((mkRat (140363) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [32, 113, 84], ⟨areaIndex (0, 3, 8), true, ((mkRat (170291) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [33, 63, 105], ⟨areaIndex (0, 4, 7), true, ((mkRat (145647) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [97, 63, 80], ⟨areaIndex (0, 4, 8), true, ((mkRat (67701) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [34, 63, 112], ⟨areaIndex (0, 4, 9), true, ((mkRat (286633) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [97, 13, 16], ⟨areaIndex (1, 4, 8), true, ((mkRat (37691) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [100, 20, 25], ⟨areaIndex (2, 3, 4), true, ((mkRat (17139) 40000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [115, 24, 32], ⟨areaIndex (2, 3, 8), true, ((mkRat (187119) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [20, 106, 33], ⟨areaIndex (2, 4, 7), true, ((mkRat (223327) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [20, 81, 97], ⟨areaIndex (2, 4, 8), true, ((mkRat (426377) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [32, 116, 38], ⟨areaIndex (3, 6, 8), true, ((mkRat (326363) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [36, 99, 39], ⟨areaIndex (4, 7, 8), true, ((mkRat (311709) 1000000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [39, 98, 38], ⟨areaIndex (6, 7, 8), true, ((mkRat (148127) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [117, 2, 119, 1, 40], ⟨areaIndex (0, 1, 8), true, ((mkRat (72439) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 118, 5, 57, 40], ⟨areaIndex (0, 2, 7), true, ((mkRat (32281) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 119, 5, 117, 40], ⟨areaIndex (0, 2, 8), true, ((mkRat (332591) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [122, 1, 89, 4, 40], ⟨areaIndex (1, 2, 3), true, ((mkRat (217361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 8, 59, 4, 49], ⟨areaIndex (0, 3, 7), true, ((mkRat (152773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [65, 133, 31, 8, 111], ⟨areaIndex (3, 4, 7), true, ((mkRat (22041) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [125, 2, 121, 5, 43], ⟨areaIndex (1, 2, 4), true, ((mkRat (109529) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [134, 63, 25, 118, 40], ⟨areaIndex (4, 6, 7), true, ((mkRat (102551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [134, 119, 127, 8, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (403309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [134, 120, 36, 8, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (4879) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 8⟩), [126, 107, 16, 104, 96], ⟨areaIndex (0, 6, 8), true, ((mkRat (29473) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 7, 8⟩), [136, 139, 63, 128, 109], ⟨areaIndex (4, 6, 8), true, ((mkRat (24507) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 6, 7, 9⟩), [84, 128, 139, 39, 45], ⟨areaIndex (6, 8, 9), true, ((mkRat (48337) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [138, 84, 32, 120, 111], ⟨areaIndex (4, 8, 9), true, ((mkRat (74137) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 7), [135, 133, 124, 1, 90, 4, 40], ⟨areaIndex (1, 2, 7), true, ((mkRat (255141) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 6), [122, 139, 25, 131, 20, 117, 43], ⟨areaIndex (2, 3, 6), true, ((mkRat (65627) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [8, 16, 137, 107, 117, 13, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (284283) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [118, 16, 127, 107, 88, 13, 43], ⟨areaIndex (1, 6, 7), true, ((mkRat (225139) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 8), [126, 5, 139, 122, 117, 20, 108], ⟨areaIndex (2, 4, 8), true, ((mkRat (427053) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 8), [107, 137, 16, 8, 129, 25, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (266537) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 4 7), [5, 128, 124, 148, 130, 140, 42], ⟨areaIndex (2, 6, 8), true, ((mkRat (263947) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [8, 98, 134, 112, 133, 34, 42], ⟨areaIndex (3, 6, 9), true, ((mkRat (175027) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 39, 119, 31, 117, 36, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (79303) 250000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [122, 39, 147, 31, 123, 36, 53], ⟨areaIndex (2, 7, 9), true, ((mkRat (179643) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [4, 142, 8, 24, 5, 32, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (4241) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [134, 8, 42], ⟨areaIndex (0, 3, 7), true, ((mkRat (77507) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [138, 8, 114], ⟨areaIndex (0, 3, 9), true, ((mkRat (196993) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [32, 155, 153], ⟨areaIndex (0, 3, 8), true, ((mkRat (174759) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [136, 63, 105], ⟨areaIndex (0, 4, 7), true, ((mkRat (368893) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [140, 63, 148], ⟨areaIndex (0, 4, 8), true, ((mkRat (116049) 200000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [151, 153, 39], ⟨areaIndex (0, 7, 8), true, ((mkRat (311131) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [25, 145, 13], ⟨areaIndex (1, 3, 4), true, ((mkRat (470283) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [144, 20, 25], ⟨areaIndex (2, 3, 4), true, ((mkRat (112127) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [20, 106, 136], ⟨areaIndex (2, 4, 7), true, ((mkRat (91241) 200000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [152, 24, 39], ⟨areaIndex (2, 7, 8), true, ((mkRat (365643) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [138, 32, 142], ⟨areaIndex (3, 4, 8), true, ((mkRat (218217) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [32, 150, 141], ⟨areaIndex (3, 6, 8), true, ((mkRat (364701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 1, 4, true⟩, [40, 25, 63, 104, 2, 160], ⟨areaIndex (1, 4, 6), true, ((mkRat (99639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [40, 25, 63, 104, 157, 134], ⟨areaIndex (4, 6, 7), true, ((mkRat (103449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [40, 25, 63, 104, 158, 164], ⟨areaIndex (4, 6, 8), true, ((mkRat (138909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [40, 25, 63, 104, 151, 31, 36], ⟨areaIndex (6, 7, 9), true, ((mkRat (114081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [41, 32, 153, 155, 158, 164], ⟨areaIndex (4, 8, 9), true, ((mkRat (154597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [41, 32, 153, 155, 148, 165], ⟨areaIndex (6, 8, 9), true, ((mkRat (107761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 2, 3, false⟩, [45, 39, 153, 151, 4, 18, 123], ⟨areaIndex (2, 3, 9), true, ((mkRat (197207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 2, false⟩, [48, 168, 16, 166, 0, 5, 131], ⟨areaIndex (0, 2, 6), true, ((mkRat (63617) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [48, 168, 16, 166, 1, 8, 156], ⟨areaIndex (0, 3, 6), true, ((mkRat (586347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 7, false⟩, [48, 168, 16, 166, 3, 157, 159], ⟨areaIndex (0, 6, 7), true, ((mkRat (47599) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 3, false⟩, [48, 168, 16, 166, 132, 161, 123], ⟨areaIndex (2, 3, 6), true, ((mkRat (74937) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 7, false⟩, [48, 168, 16, 166, 143, 162, 163], ⟨areaIndex (2, 6, 7), true, ((mkRat (321067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 7, true⟩, [49, 25, 20, 176, 130, 154, 42], ⟨areaIndex (0, 6, 7), false, ((mkRat (82109) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 8, true⟩, [49, 25, 20, 176, 131, 156, 43], ⟨areaIndex (0, 6, 8), false, ((mkRat (389233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 6, true⟩, [50, 32, 24, 172, 173, 174, 148], ⟨areaIndex (0, 6, 9), true, ((mkRat (311609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 6, 7, 8, true⟩, [51, 168, 149, 20, 52, 54], ⟨areaIndex (6, 7, 8), false, ((mkRat (751) 1600))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [54, 39, 170, 36, 8, 154, 156], ⟨areaIndex (0, 3, 9), true, ((mkRat (50153) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [54, 39, 170, 36, 161, 18, 123], ⟨areaIndex (2, 3, 9), true, ((mkRat (13137) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [32, 182, 153], ⟨areaIndex (0, 3, 8), true, ((mkRat (353137) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [167, 63, 175], ⟨areaIndex (0, 4, 7), true, ((mkRat (192653) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [168, 63, 148], ⟨areaIndex (0, 4, 8), true, ((mkRat (596619) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [34, 63, 180], ⟨areaIndex (0, 4, 9), true, ((mkRat (297891) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [25, 145, 166], ⟨areaIndex (1, 3, 4), true, ((mkRat (238461) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [167, 166, 146], ⟨areaIndex (1, 4, 7), true, ((mkRat (428227) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [168, 166, 16], ⟨areaIndex (1, 4, 8), true, ((mkRat (82887) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [176, 20, 25], ⟨areaIndex (2, 3, 4), true, ((mkRat (121437) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [183, 24, 32], ⟨areaIndex (2, 3, 8), true, ((mkRat (12381) 31250))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [20, 177, 167], ⟨areaIndex (2, 4, 7), true, ((mkRat (129379) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [20, 149, 168], ⟨areaIndex (2, 4, 8), true, ((mkRat (30991) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [138, 32, 170], ⟨areaIndex (3, 4, 8), true, ((mkRat (442757) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [32, 150, 171], ⟨areaIndex (3, 6, 8), true, ((mkRat (93947) 250000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [36, 170, 39], ⟨areaIndex (4, 7, 8), true, ((mkRat (340597) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [154, 2, 185, 1, 40], ⟨areaIndex (0, 1, 7), true, ((mkRat (335721) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [184, 2, 186, 1, 40], ⟨areaIndex (0, 1, 8), true, ((mkRat (315043) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [4, 63, 5, 174, 40], ⟨areaIndex (0, 2, 6), true, ((mkRat (130217) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 186, 5, 184, 40], ⟨areaIndex (0, 2, 8), true, ((mkRat (348147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [191, 1, 188, 4, 40], ⟨areaIndex (1, 2, 3), true, ((mkRat (247273) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 8, 134, 4, 49], ⟨areaIndex (0, 3, 7), true, ((mkRat (158411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [138, 203, 31, 8, 111], ⟨areaIndex (3, 4, 7), true, ((mkRat (189171) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [194, 2, 190, 5, 43], ⟨areaIndex (1, 2, 4), true, ((mkRat (122123) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 6, 8⟩), [168, 2, 190, 63, 43], ⟨areaIndex (1, 4, 6), true, ((mkRat (20511) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [204, 63, 25, 185, 40], ⟨areaIndex (4, 6, 7), true, ((mkRat (54509) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [195, 63, 25, 186, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (141671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 9⟩), [138, 63, 25, 187, 40], ⟨areaIndex (4, 6, 9), true, ((mkRat (93737) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [204, 186, 197, 8, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (449461) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [204, 187, 36, 8, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (207141) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [210, 153, 32, 186, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (159119) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [32, 148, 196, 153, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (110241) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 7), [205, 203, 193, 1, 189, 4, 40], ⟨areaIndex (1, 2, 7), true, ((mkRat (295051) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 6), [191, 148, 25, 201, 20, 184, 43], ⟨areaIndex (2, 3, 6), true, ((mkRat (15291) 50000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [8, 16, 210, 107, 184, 206, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (305709) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [185, 16, 197, 107, 159, 206, 43], ⟨areaIndex (1, 6, 7), true, ((mkRat (125061) 500000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 8), [196, 5, 148, 191, 184, 20, 108], ⟨areaIndex (2, 4, 8), true, ((mkRat (500163) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 8), [107, 210, 16, 8, 199, 25, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (56111) 200000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [4, 208, 191, 219, 5, 196, 40], ⟨areaIndex (2, 6, 8), true, ((mkRat (306491) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [8, 169, 204, 180, 203, 209, 42], ⟨areaIndex (3, 6, 9), true, ((mkRat (187649) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 6 8), [107, 39, 16, 151, 199, 169, 179], ⟨areaIndex (1, 7, 9), true, ((mkRat (20363) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 39, 186, 31, 184, 36, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (82229) 250000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [191, 39, 218, 31, 192, 36, 53], ⟨areaIndex (2, 7, 9), true, ((mkRat (25237) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 6), [1, 213, 216, 153, 107, 32, 108], ⟨areaIndex (1, 8, 9), true, ((mkRat (88953) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [4, 212, 8, 24, 5, 32, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (213577) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [204, 8, 42], ⟨areaIndex (0, 3, 7), true, ((mkRat (167857) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [211, 8, 114], ⟨areaIndex (0, 3, 9), true, ((mkRat (405967) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [32, 228, 226], ⟨areaIndex (0, 3, 8), true, ((mkRat (22267) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [207, 63, 175], ⟨areaIndex (0, 4, 7), true, ((mkRat (776181) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [208, 63, 219], ⟨areaIndex (0, 4, 8), true, ((mkRat (613399) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [209, 63, 180], ⟨areaIndex (0, 4, 9), true, ((mkRat (596519) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 8)), [178, 219, 181], ⟨areaIndex (0, 7, 8), false, ((mkRat (211423) 250000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [223, 226, 39], ⟨areaIndex (0, 7, 8), true, ((mkRat (635493) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [25, 216, 206], ⟨areaIndex (1, 3, 4), true, ((mkRat (31329) 62500))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [222, 225, 39], ⟨areaIndex (1, 7, 8), true, ((mkRat (59317) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [215, 20, 25], ⟨areaIndex (2, 3, 4), true, ((mkRat (24591) 50000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [20, 177, 207], ⟨areaIndex (2, 4, 7), true, ((mkRat (104617) 200000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [224, 24, 39], ⟨areaIndex (2, 7, 8), true, ((mkRat (48487) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [211, 32, 212], ⟨areaIndex (3, 4, 8), true, ((mkRat (22963) 50000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [32, 221, 213], ⟨areaIndex (3, 6, 8), true, ((mkRat (39089) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 1, 4, true⟩, [40, 25, 63, 174, 2, 235], ⟨areaIndex (1, 4, 6), true, ((mkRat (105627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [40, 25, 63, 174, 230, 204], ⟨areaIndex (4, 6, 7), true, ((mkRat (54771) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [40, 25, 63, 174, 231, 240], ⟨areaIndex (4, 6, 8), true, ((mkRat (73219) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 25, 63, 174, 232, 211], ⟨areaIndex (4, 6, 9), true, ((mkRat (48061) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [40, 25, 63, 174, 223, 31, 36], ⟨areaIndex (6, 7, 9), true, ((mkRat (115181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [41, 32, 226, 228, 107, 216, 16], ⟨areaIndex (1, 6, 9), true, ((mkRat (146393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [41, 32, 226, 228, 231, 240], ⟨areaIndex (4, 8, 9), true, ((mkRat (81849) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [41, 32, 226, 228, 219, 241], ⟨areaIndex (6, 8, 9), true, ((mkRat (57813) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 2, 3, false⟩, [233, 39, 226, 223, 4, 18, 192], ⟨areaIndex (2, 3, 9), true, ((mkRat (5273) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [48, 244, 16, 242, 1, 8, 229], ⟨areaIndex (0, 3, 6), true, ((mkRat (23733) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 7, false⟩, [48, 244, 16, 242, 198, 230, 234], ⟨areaIndex (0, 6, 7), true, ((mkRat (248441) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 3, false⟩, [48, 244, 16, 242, 202, 237, 192], ⟨areaIndex (2, 3, 6), true, ((mkRat (66529) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 7, false⟩, [48, 244, 16, 242, 214, 238, 239], ⟨areaIndex (2, 6, 7), true, ((mkRat (11371) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 8, true⟩, [49, 25, 20, 253, 201, 229, 43], ⟨areaIndex (0, 6, 8), false, ((mkRat (19257) 50000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 6, true⟩, [50, 32, 24, 250, 200, 251, 219], ⟨areaIndex (0, 6, 9), true, ((mkRat (320941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [54, 39, 248, 36, 8, 227, 229], ⟨areaIndex (0, 3, 9), true, ((mkRat (205913) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [54, 39, 248, 36, 237, 18, 192], ⟨areaIndex (2, 3, 9), true, ((mkRat (55551) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [32, 257, 226], ⟨areaIndex (0, 3, 8), true, ((mkRat (718403) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [243, 63, 252], ⟨areaIndex (0, 4, 7), true, ((mkRat (797597) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [244, 63, 219], ⟨areaIndex (0, 4, 8), true, ((mkRat (309083) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [245, 63, 256], ⟨areaIndex (0, 4, 9), true, ((mkRat (152059) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [25, 216, 242], ⟨areaIndex (1, 3, 4), true, ((mkRat (31521) 62500))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [243, 242, 217], ⟨areaIndex (1, 4, 7), true, ((mkRat (465291) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [244, 242, 16], ⟨areaIndex (1, 4, 8), true, ((mkRat (69013) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [245, 242, 247], ⟨areaIndex (1, 4, 9), true, ((mkRat (174071) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [253, 20, 25], ⟨areaIndex (2, 3, 4), true, ((mkRat (103729) 200000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [258, 24, 32], ⟨areaIndex (2, 3, 8), true, ((mkRat (102051) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [20, 254, 243], ⟨areaIndex (2, 4, 7), true, ((mkRat (283207) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [20, 220, 244], ⟨areaIndex (2, 4, 8), true, ((mkRat (545929) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [211, 32, 248], ⟨areaIndex (3, 4, 8), true, ((mkRat (463839) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [32, 221, 249], ⟨areaIndex (3, 6, 8), true, ((mkRat (15851) 40000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [36, 248, 39], ⟨areaIndex (4, 7, 8), true, ((mkRat (174849) 500000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [39, 246, 249], ⟨areaIndex (6, 7, 8), true, ((mkRat (323807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [227, 2, 260, 1, 40], ⟨areaIndex (0, 1, 7), true, ((mkRat (13927) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [259, 2, 261, 1, 40], ⟨areaIndex (0, 1, 8), true, ((mkRat (325163) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [257, 2, 262, 1, 40], ⟨areaIndex (0, 1, 9), true, ((mkRat (292199) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 260, 5, 227, 40], ⟨areaIndex (0, 2, 7), true, ((mkRat (144403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 7, 8⟩), [5, 234, 278, 261, 42], ⟨areaIndex (0, 2, 8), true, ((mkRat (179983) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [8, 234, 227, 261, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (728497) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [8, 223, 227, 262, 42], ⟨areaIndex (0, 3, 9), true, ((mkRat (213469) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [267, 1, 263, 4, 40], ⟨areaIndex (1, 2, 3), true, ((mkRat (6589) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [211, 227, 31, 8, 111], ⟨areaIndex (3, 4, 7), true, ((mkRat (195291) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 8⟩), [270, 2, 265, 5, 43], ⟨areaIndex (1, 2, 4), true, ((mkRat (16121) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [283, 63, 25, 260, 40], ⟨areaIndex (4, 6, 7), true, ((mkRat (56369) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [271, 63, 25, 261, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (36943) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 9⟩), [211, 63, 25, 262, 40], ⟨areaIndex (4, 6, 9), true, ((mkRat (12153) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [283, 261, 273, 8, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (14577) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [283, 262, 36, 8, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (213407) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 6⟩), [20, 263, 25, 284, 49], ⟨areaIndex (1, 4, 6), true, ((mkRat (107329) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [288, 226, 32, 261, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (165789) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [32, 219, 272, 226, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (2921) 25000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 7), [284, 227, 269, 1, 264, 4, 40], ⟨areaIndex (1, 2, 7), true, ((mkRat (32357) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 6 7 8), [274, 2, 236, 63, 16, 260, 43], ⟨areaIndex (1, 6, 7), true, ((mkRat (65527) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [8, 16, 288, 107, 280, 290, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (316843) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [8, 222, 283, 277, 227, 266, 42], ⟨areaIndex (1, 3, 9), true, ((mkRat (19889) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 8), [107, 288, 16, 8, 276, 25, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (285833) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 3 4), [4, 286, 267, 297, 5, 272, 40], ⟨areaIndex (2, 6, 8), true, ((mkRat (65527) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [8, 246, 283, 256, 227, 287, 42], ⟨areaIndex (3, 6, 9), true, ((mkRat (97043) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 6 8), [107, 39, 16, 223, 276, 246, 255], ⟨areaIndex (1, 7, 9), true, ((mkRat (212547) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 39, 261, 31, 280, 36, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (335309) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [267, 39, 270, 31, 268, 36, 53], ⟨areaIndex (2, 7, 9), true, ((mkRat (107571) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 291, 263, 226, 2, 32, 40], ⟨areaIndex (1, 8, 9), true, ((mkRat (11671) 62500))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [4, 291, 8, 24, 5, 32, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (53629) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [283, 8, 42], ⟨areaIndex (0, 3, 7), true, ((mkRat (173977) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [32, 281, 304], ⟨areaIndex (0, 3, 8), true, ((mkRat (367227) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [285, 63, 252], ⟨areaIndex (0, 4, 7), true, ((mkRat (800793) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [286, 63, 297], ⟨areaIndex (0, 4, 8), true, ((mkRat (312389) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [287, 63, 256], ⟨areaIndex (0, 4, 9), true, ((mkRat (304669) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [301, 304, 39], ⟨areaIndex (0, 7, 8), true, ((mkRat (25713) 40000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [25, 295, 290], ⟨areaIndex (1, 3, 4), true, ((mkRat (129293) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [32, 296, 303], ⟨areaIndex (1, 3, 8), true, ((mkRat (14949) 25000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [300, 303, 39], ⟨areaIndex (1, 7, 8), true, ((mkRat (492283) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [20, 254, 285], ⟨areaIndex (2, 4, 7), true, ((mkRat (56961) 100000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [302, 24, 39], ⟨areaIndex (2, 7, 8), true, ((mkRat (200571) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [289, 32, 291], ⟨areaIndex (3, 4, 8), true, ((mkRat (118049) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [32, 299, 292], ⟨areaIndex (3, 6, 8), true, ((mkRat (201963) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 1, 4, true⟩, [40, 25, 63, 251, 2, 311], ⟨areaIndex (1, 4, 6), true, ((mkRat (54351) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [40, 25, 63, 251, 307, 283], ⟨areaIndex (4, 6, 7), true, ((mkRat (113039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [40, 25, 63, 251, 308, 316], ⟨areaIndex (4, 6, 8), true, ((mkRat (150009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 25, 63, 251, 309, 289], ⟨areaIndex (4, 6, 9), true, ((mkRat (98539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [40, 25, 63, 251, 301, 31, 36], ⟨areaIndex (6, 7, 9), true, ((mkRat (57891) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 6, true⟩, [41, 32, 304, 281, 107, 295, 16], ⟨areaIndex (1, 6, 9), true, ((mkRat (37281) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [41, 32, 304, 281, 308, 316], ⟨areaIndex (4, 8, 9), true, ((mkRat (84099) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [41, 32, 304, 281, 297, 317], ⟨areaIndex (6, 8, 9), true, ((mkRat (59741) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 2, false⟩, [48, 320, 16, 318, 0, 5, 279], ⟨areaIndex (0, 2, 6), true, ((mkRat (264369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [48, 320, 16, 318, 1, 8, 306], ⟨areaIndex (0, 3, 6), true, ((mkRat (600659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 7, false⟩, [48, 320, 16, 318, 275, 307, 310], ⟨areaIndex (0, 6, 7), true, ((mkRat (102531) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 3, false⟩, [48, 320, 16, 318, 282, 267, 268], ⟨areaIndex (2, 3, 6), true, ((mkRat (87773) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 7, false⟩, [48, 320, 16, 318, 293, 314, 315], ⟨areaIndex (2, 6, 7), true, ((mkRat (12283) 31250))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 8, true⟩, [49, 25, 20, 329, 279, 306, 43], ⟨areaIndex (0, 6, 8), false, ((mkRat (380391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 4, true⟩, [49, 25, 20, 329, 284, 311], ⟨areaIndex (1, 4, 6), true, ((mkRat (109137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 6, true⟩, [50, 32, 24, 258, 326, 327, 297], ⟨areaIndex (0, 6, 9), true, ((mkRat (163161) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [54, 39, 324, 36, 267, 18, 268], ⟨areaIndex (2, 3, 9), true, ((mkRat (28669) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [319, 63, 328], ⟨areaIndex (0, 4, 7), true, ((mkRat (816867) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [320, 63, 297], ⟨areaIndex (0, 4, 8), true, ((mkRat (125403) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [321, 63, 333], ⟨areaIndex (0, 4, 9), true, ((mkRat (308017) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [25, 295, 332], ⟨areaIndex (1, 3, 4), true, ((mkRat (25949) 50000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [319, 332, 294], ⟨areaIndex (1, 4, 7), true, ((mkRat (121071) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [321, 332, 323], ⟨areaIndex (1, 4, 9), true, ((mkRat (223) 625))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [329, 20, 25], ⟨areaIndex (2, 3, 4), true, ((mkRat (134273) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [334, 24, 32], ⟨areaIndex (2, 3, 8), true, ((mkRat (51919) 125000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [20, 330, 319], ⟨areaIndex (2, 4, 7), true, ((mkRat (119819) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [20, 298, 320], ⟨areaIndex (2, 4, 8), true, ((mkRat (142661) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [289, 32, 324], ⟨areaIndex (3, 4, 8), true, ((mkRat (94921) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [32, 299, 325], ⟨areaIndex (3, 6, 8), true, ((mkRat (50821) 125000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [36, 324, 39], ⟨areaIndex (4, 7, 8), true, ((mkRat (177099) 500000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [39, 322, 325], ⟨areaIndex (6, 7, 8), true, ((mkRat (41033) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [305, 2, 335, 1, 40], ⟨areaIndex (0, 1, 7), true, ((mkRat (356781) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [306, 2, 336, 1, 40], ⟨areaIndex (0, 1, 8), true, ((mkRat (330359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [281, 2, 337, 1, 40], ⟨areaIndex (0, 1, 9), true, ((mkRat (296869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 335, 5, 305, 40], ⟨areaIndex (0, 2, 7), true, ((mkRat (74373) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 7, 8⟩), [5, 310, 352, 336, 42], ⟨areaIndex (0, 2, 8), true, ((mkRat (183591) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [8, 310, 305, 336, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (148231) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [8, 301, 305, 337, 42], ⟨areaIndex (0, 3, 9), true, ((mkRat (219213) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [341, 1, 338, 4, 40], ⟨areaIndex (1, 2, 3), true, ((mkRat (2181) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [289, 305, 31, 8, 111], ⟨areaIndex (3, 4, 7), true, ((mkRat (39807) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [341, 2, 338, 5, 40], ⟨areaIndex (1, 2, 4), true, ((mkRat (132551) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [357, 63, 25, 335, 40], ⟨areaIndex (4, 6, 7), true, ((mkRat (57637) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [345, 63, 25, 336, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (30137) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 9⟩), [289, 63, 25, 337, 40], ⟨areaIndex (4, 6, 9), true, ((mkRat (3099) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [357, 336, 347, 8, 42], ⟨areaIndex (3, 4, 8), true, ((mkRat (237533) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [357, 337, 36, 8, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (108677) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 6⟩), [20, 338, 25, 358, 49], ⟨areaIndex (1, 4, 6), true, ((mkRat (69) 625))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [362, 304, 32, 336, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (169067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [32, 297, 346, 304, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (1501) 12500))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 7), [358, 305, 343, 1, 339, 4, 40], ⟨areaIndex (1, 2, 7), true, ((mkRat (341831) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [346, 2, 16, 8, 312, 63, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (323059) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 6 7 8), [348, 2, 313, 63, 16, 335, 43], ⟨areaIndex (1, 6, 7), true, ((mkRat (134817) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [4, 364, 341, 107, 5, 368, 40], ⟨areaIndex (1, 2, 6), true, ((mkRat (56163) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [8, 16, 362, 107, 354, 364, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (161723) 500000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [8, 300, 357, 351, 305, 340, 42], ⟨areaIndex (1, 3, 9), true, ((mkRat (16639) 50000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [348, 5, 310, 20, 297, 343, 51], ⟨areaIndex (0, 6, 7), true, ((mkRat (64159) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 8), [107, 362, 16, 8, 350, 25, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (144257) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 4 7), [5, 348, 343, 374, 352, 360, 42], ⟨areaIndex (2, 6, 8), true, ((mkRat (339697) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [8, 322, 357, 333, 305, 361, 42], ⟨areaIndex (3, 6, 9), true, ((mkRat (98989) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 6 8), [107, 39, 16, 301, 350, 322, 331], ⟨areaIndex (1, 7, 9), true, ((mkRat (218859) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 39, 336, 31, 354, 36, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (338451) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [341, 39, 344, 31, 342, 36, 53], ⟨areaIndex (2, 7, 9), true, ((mkRat (222491) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 365, 338, 304, 2, 32, 40], ⟨areaIndex (1, 8, 9), true, ((mkRat (47939) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [4, 365, 8, 24, 5, 32, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (107489) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [357, 8, 42], ⟨areaIndex (0, 3, 7), true, ((mkRat (177721) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [32, 355, 381], ⟨areaIndex (0, 3, 8), true, ((mkRat (186601) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [359, 63, 373], ⟨areaIndex (0, 4, 7), true, ((mkRat (819719) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [360, 63, 374], ⟨areaIndex (0, 4, 8), true, ((mkRat (157593) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [361, 63, 333], ⟨areaIndex (0, 4, 9), true, ((mkRat (616663) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [378, 381, 39], ⟨areaIndex (0, 7, 8), true, ((mkRat (646429) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [25, 371, 364], ⟨areaIndex (1, 3, 4), true, ((mkRat (263423) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [32, 372, 380], ⟨areaIndex (1, 3, 8), true, ((mkRat (9649) 15625))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [377, 380, 39], ⟨areaIndex (1, 7, 8), true, ((mkRat (100723) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [20, 330, 359], ⟨areaIndex (2, 4, 7), true, ((mkRat (60133) 100000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [379, 24, 39], ⟨areaIndex (2, 7, 8), true, ((mkRat (408491) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [363, 32, 365], ⟨areaIndex (3, 4, 8), true, ((mkRat (479421) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [32, 376, 366], ⟨areaIndex (3, 6, 8), true, ((mkRat (205529) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 1, 4, true⟩, [40, 25, 63, 327, 2, 388], ⟨areaIndex (1, 4, 6), true, ((mkRat (110571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [40, 25, 63, 327, 384, 357], ⟨areaIndex (4, 6, 7), true, ((mkRat (57771) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [40, 25, 63, 327, 385, 393], ⟨areaIndex (4, 6, 8), true, ((mkRat (151931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 25, 63, 327, 386, 363], ⟨areaIndex (4, 6, 9), true, ((mkRat (9999) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [40, 25, 63, 327, 378, 31, 36], ⟨areaIndex (6, 7, 9), true, ((mkRat (58039) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [41, 32, 381, 355, 385, 393], ⟨areaIndex (4, 8, 9), true, ((mkRat (21327) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [41, 32, 381, 355, 374, 394], ⟨areaIndex (6, 8, 9), true, ((mkRat (3039) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 2, false⟩, [48, 397, 16, 395, 0, 5, 353], ⟨areaIndex (0, 2, 6), true, ((mkRat (266933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [48, 397, 16, 395, 1, 8, 383], ⟨areaIndex (0, 3, 6), true, ((mkRat (9452) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 7, false⟩, [48, 397, 16, 395, 349, 384, 387], ⟨areaIndex (0, 6, 7), true, ((mkRat (261693) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 3, false⟩, [48, 397, 16, 395, 356, 341, 342], ⟨areaIndex (2, 3, 6), true, ((mkRat (181111) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 7, false⟩, [48, 397, 16, 395, 367, 391, 392], ⟨areaIndex (2, 6, 7), true, ((mkRat (411739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 8, true⟩, [49, 25, 20, 405, 353, 383, 43], ⟨areaIndex (0, 6, 8), false, ((mkRat (377693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 4, true⟩, [49, 25, 20, 405, 358, 388], ⟨areaIndex (1, 4, 6), true, ((mkRat (27877) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 6, true⟩, [50, 32, 24, 334, 402, 403, 374], ⟨areaIndex (0, 6, 9), true, ((mkRat (82367) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 6, true⟩, [50, 32, 24, 334, 370, 371, 16], ⟨areaIndex (1, 6, 9), true, ((mkRat (150881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [54, 39, 400, 36, 341, 18, 342], ⟨areaIndex (2, 3, 9), true, ((mkRat (234063) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [396, 63, 404], ⟨areaIndex (0, 4, 7), true, ((mkRat (830101) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [397, 63, 374], ⟨areaIndex (0, 4, 8), true, ((mkRat (315809) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [398, 63, 409], ⟨areaIndex (0, 4, 9), true, ((mkRat (620631) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [25, 371, 408], ⟨areaIndex (1, 3, 4), true, ((mkRat (263977) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [396, 408, 369], ⟨areaIndex (1, 4, 7), true, ((mkRat (124171) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [398, 408, 410], ⟨areaIndex (1, 4, 9), true, ((mkRat (362379) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [405, 20, 25], ⟨areaIndex (2, 3, 4), true, ((mkRat (274111) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [411, 24, 32], ⟨areaIndex (2, 3, 8), true, ((mkRat (420063) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [20, 406, 396], ⟨areaIndex (2, 4, 7), true, ((mkRat (620281) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [20, 375, 397], ⟨areaIndex (2, 4, 8), true, ((mkRat (146157) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [363, 32, 400], ⟨areaIndex (3, 4, 8), true, ((mkRat (48097) 100000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [32, 376, 401], ⟨areaIndex (3, 6, 8), true, ((mkRat (206269) 500000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [39, 399, 401], ⟨areaIndex (6, 7, 8), true, ((mkRat (165319) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [382, 2, 412, 1, 40], ⟨areaIndex (0, 1, 7), true, ((mkRat (45331) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [383, 2, 413, 1, 40], ⟨areaIndex (0, 1, 8), true, ((mkRat (333401) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [355, 2, 414, 1, 40], ⟨areaIndex (0, 1, 9), true, ((mkRat (59973) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 412, 5, 382, 40], ⟨areaIndex (0, 2, 7), true, ((mkRat (75769) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 7, 8⟩), [5, 387, 428, 413, 42], ⟨areaIndex (0, 2, 8), true, ((mkRat (185613) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [8, 387, 382, 413, 42], ⟨areaIndex (0, 3, 8), true, ((mkRat (747943) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [8, 378, 382, 414, 42], ⟨areaIndex (0, 3, 9), true, ((mkRat (444719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [418, 1, 415, 4, 40], ⟨areaIndex (1, 2, 3), true, ((mkRat (278107) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [363, 382, 31, 8, 111], ⟨areaIndex (3, 4, 7), true, ((mkRat (201417) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [418, 2, 415, 5, 40], ⟨areaIndex (1, 2, 4), true, ((mkRat (269859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [433, 63, 25, 412, 40], ⟨areaIndex (4, 6, 7), true, ((mkRat (58489) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [422, 63, 25, 413, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (38087) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 9⟩), [363, 63, 25, 414, 40], ⟨areaIndex (4, 6, 9), true, ((mkRat (100363) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [433, 414, 36, 8, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (219821) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 6⟩), [20, 415, 25, 434, 49], ⟨areaIndex (1, 4, 6), true, ((mkRat (56167) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [422, 381, 32, 413, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (17109) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [32, 374, 423, 381, 41], ⟨areaIndex (6, 8, 9), true, ((mkRat (15237) 125000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 7), [434, 382, 420, 1, 416, 4, 40], ⟨areaIndex (1, 2, 7), true, ((mkRat (70737) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [423, 2, 16, 8, 389, 63, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (65767) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 6 7 8), [424, 2, 390, 63, 16, 412, 43], ⟨areaIndex (1, 6, 7), true, ((mkRat (4289) 15625))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [4, 439, 418, 107, 5, 443, 40], ⟨areaIndex (1, 2, 6), true, ((mkRat (114447) 500000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [8, 377, 433, 427, 382, 417, 42], ⟨areaIndex (1, 3, 9), true, ((mkRat (342703) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [424, 5, 387, 20, 374, 420, 51], ⟨areaIndex (0, 6, 7), true, ((mkRat (525953) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 8), [107, 422, 16, 8, 426, 25, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (7257) 25000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 4 7), [5, 424, 420, 448, 428, 436, 42], ⟨areaIndex (2, 6, 8), true, ((mkRat (174411) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [8, 399, 433, 409, 382, 437, 42], ⟨areaIndex (3, 6, 9), true, ((mkRat (50081) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 6 8), [107, 39, 16, 378, 426, 399, 407], ⟨areaIndex (1, 7, 9), true, ((mkRat (22239) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 39, 413, 31, 430, 36, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (68023) 200000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [418, 39, 421, 31, 419, 36, 53], ⟨areaIndex (2, 7, 9), true, ((mkRat (7089) 31250))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 440, 415, 381, 2, 32, 40], ⟨areaIndex (1, 8, 9), true, ((mkRat (24349) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [4, 440, 8, 24, 5, 32, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (215263) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [433, 8, 42], ⟨areaIndex (0, 3, 7), true, ((mkRat (180103) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [110, 108, 448], ⟨areaIndex (0, 3, 8), false, ((mkRat (946477) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [32, 431, 455], ⟨areaIndex (0, 3, 8), true, ((mkRat (376491) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [435, 63, 447], ⟨areaIndex (0, 4, 7), true, ((mkRat (104263) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [436, 63, 448], ⟨areaIndex (0, 4, 8), true, ((mkRat (633801) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [437, 63, 409], ⟨areaIndex (0, 4, 9), true, ((mkRat (155251) 250000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [452, 455, 39], ⟨areaIndex (0, 7, 8), true, ((mkRat (324189) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [25, 443, 439], ⟨areaIndex (1, 3, 4), true, ((mkRat (534169) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [32, 446, 454], ⟨areaIndex (1, 3, 8), true, ((mkRat (126099) 200000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [451, 454, 39], ⟨areaIndex (1, 7, 8), true, ((mkRat (255091) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [20, 406, 435], ⟨areaIndex (2, 4, 7), true, ((mkRat (621717) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [453, 24, 39], ⟨areaIndex (2, 7, 8), true, ((mkRat (25803) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [438, 32, 440], ⟨areaIndex (3, 4, 8), true, ((mkRat (483911) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [32, 450, 441], ⟨areaIndex (3, 6, 8), true, ((mkRat (20761) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [40, 25, 63, 403, 459, 433], ⟨areaIndex (4, 6, 7), true, ((mkRat (23471) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [40, 25, 63, 403, 460, 468], ⟨areaIndex (4, 6, 8), true, ((mkRat (153121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 25, 63, 403, 461, 438], ⟨areaIndex (4, 6, 9), true, ((mkRat (807) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [40, 25, 63, 403, 452, 31, 36], ⟨areaIndex (6, 7, 9), true, ((mkRat (58117) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [457, 32, 455, 431, 460, 468], ⟨areaIndex (4, 8, 9), true, ((mkRat (34467) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [457, 32, 455, 431, 448, 469], ⟨areaIndex (6, 8, 9), true, ((mkRat (61479) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 2, false⟩, [47, 470, 444, 439, 0, 5, 428], ⟨areaIndex (0, 2, 6), true, ((mkRat (269641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [48, 471, 16, 439, 1, 8, 458], ⟨areaIndex (0, 3, 6), true, ((mkRat (4863) 8000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 7, false⟩, [48, 471, 16, 439, 425, 459, 462], ⟨areaIndex (0, 6, 7), true, ((mkRat (531167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 3, false⟩, [48, 471, 16, 439, 432, 418, 419], ⟨areaIndex (2, 3, 6), true, ((mkRat (92309) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 7, false⟩, [48, 471, 16, 439, 442, 466, 467], ⟨areaIndex (2, 6, 7), true, ((mkRat (211873) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 8, true⟩, [49, 25, 20, 479, 429, 458, 43], ⟨areaIndex (0, 6, 8), false, ((mkRat (376197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 4, true⟩, [49, 25, 20, 479, 434, 463], ⟨areaIndex (1, 4, 6), true, ((mkRat (113209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 3, true⟩, [50, 32, 24, 411, 4, 457], ⟨areaIndex (0, 3, 9), false, ((mkRat (629023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 6, true⟩, [50, 32, 24, 411, 476, 477, 448], ⟨areaIndex (0, 6, 9), true, ((mkRat (33201) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 6, true⟩, [50, 32, 24, 411, 445, 443, 16], ⟨areaIndex (1, 6, 9), true, ((mkRat (7621) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [54, 39, 474, 36, 418, 18, 419], ⟨areaIndex (2, 3, 9), true, ((mkRat (118489) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [470, 63, 478], ⟨areaIndex (0, 4, 7), true, ((mkRat (167939) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [471, 63, 448], ⟨areaIndex (0, 4, 8), true, ((mkRat (317287) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [472, 63, 484], ⟨areaIndex (0, 4, 9), true, ((mkRat (312029) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [25, 443, 482], ⟨areaIndex (1, 3, 4), true, ((mkRat (133761) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [470, 482, 444], ⟨areaIndex (1, 4, 7), true, ((mkRat (25253) 50000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [472, 482, 485], ⟨areaIndex (1, 4, 9), true, ((mkRat (45813) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [479, 20, 25], ⟨areaIndex (2, 3, 4), true, ((mkRat (138809) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [486, 24, 32], ⟨areaIndex (2, 3, 8), true, ((mkRat (211489) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [20, 480, 470], ⟨areaIndex (2, 4, 7), true, ((mkRat (634101) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [20, 449, 471], ⟨areaIndex (2, 4, 8), true, ((mkRat (594943) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [438, 32, 474], ⟨areaIndex (3, 4, 8), true, ((mkRat (121289) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [32, 450, 475], ⟨areaIndex (3, 6, 8), true, ((mkRat (208141) 500000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [39, 473, 475], ⟨areaIndex (6, 7, 8), true, ((mkRat (10381) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [456, 2, 487, 1, 40], ⟨areaIndex (0, 1, 7), true, ((mkRat (36687) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [458, 2, 488, 1, 40], ⟨areaIndex (0, 1, 8), true, ((mkRat (83813) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [431, 2, 489, 1, 40], ⟨areaIndex (0, 1, 9), true, ((mkRat (60377) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 487, 5, 456, 40], ⟨areaIndex (0, 2, 7), true, ((mkRat (6137) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 7, 8⟩), [5, 462, 503, 488, 42], ⟨areaIndex (0, 2, 8), true, ((mkRat (23359) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [8, 452, 456, 489, 42], ⟨areaIndex (0, 3, 9), true, ((mkRat (448507) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [493, 1, 490, 4, 40], ⟨areaIndex (1, 2, 3), true, ((mkRat (281697) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [438, 456, 31, 8, 483], ⟨areaIndex (3, 4, 7), true, ((mkRat (25401) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [495, 2, 491, 5, 42], ⟨areaIndex (1, 2, 4), true, ((mkRat (136871) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [507, 63, 25, 487, 40], ⟨areaIndex (4, 6, 7), true, ((mkRat (118227) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [497, 63, 25, 488, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (30687) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 9⟩), [438, 63, 25, 489, 40], ⟨areaIndex (4, 6, 9), true, ((mkRat (50581) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [507, 489, 36, 8, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (44337) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 6⟩), [20, 490, 25, 508, 49], ⟨areaIndex (1, 4, 6), true, ((mkRat (113879) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [497, 455, 32, 488, 457], ⟨areaIndex (4, 8, 9), true, ((mkRat (86347) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [32, 448, 498, 455, 457], ⟨areaIndex (6, 8, 9), true, ((mkRat (77) 625))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 7), [508, 456, 495, 1, 491, 4, 40], ⟨areaIndex (1, 2, 7), true, ((mkRat (361589) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [498, 2, 16, 8, 464, 63, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (332633) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 6 7 8), [499, 2, 465, 63, 16, 487, 43], ⟨areaIndex (1, 6, 7), true, ((mkRat (277577) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 4 7), [5, 518, 495, 107, 503, 513, 42], ⟨areaIndex (1, 2, 6), true, ((mkRat (14511) 62500))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [8, 451, 507, 502, 456, 492, 42], ⟨areaIndex (1, 3, 9), true, ((mkRat (348789) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [499, 5, 462, 20, 448, 495, 51], ⟨areaIndex (0, 6, 7), true, ((mkRat (534277) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 8), [107, 497, 16, 8, 501, 25, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (291489) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 4 7), [5, 499, 495, 522, 503, 510, 42], ⟨areaIndex (2, 6, 8), true, ((mkRat (354871) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [8, 473, 507, 484, 456, 511, 42], ⟨areaIndex (3, 6, 9), true, ((mkRat (50503) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 6 8), [107, 39, 16, 452, 501, 473, 481], ⟨areaIndex (1, 7, 9), true, ((mkRat (44879) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 39, 488, 31, 458, 36, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (341283) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [493, 39, 496, 31, 494, 36, 53], ⟨areaIndex (2, 7, 9), true, ((mkRat (45961) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 514, 490, 455, 2, 32, 40], ⟨areaIndex (1, 8, 9), true, ((mkRat (49289) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [4, 514, 8, 24, 5, 32, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (215489) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [507, 8, 42], ⟨areaIndex (0, 3, 7), true, ((mkRat (90947) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [110, 108, 522], ⟨areaIndex (0, 3, 8), false, ((mkRat (236317) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [32, 505, 529], ⟨areaIndex (0, 3, 8), true, ((mkRat (189249) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [509, 63, 521], ⟨areaIndex (0, 4, 7), true, ((mkRat (843677) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [510, 63, 522], ⟨areaIndex (0, 4, 8), true, ((mkRat (636097) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [511, 63, 484], ⟨areaIndex (0, 4, 9), true, ((mkRat (124869) 200000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [526, 529, 39], ⟨areaIndex (0, 7, 8), true, ((mkRat (162443) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [25, 517, 513], ⟨areaIndex (1, 3, 4), true, ((mkRat (67439) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [32, 520, 528], ⟨areaIndex (1, 3, 8), true, ((mkRat (127789) 200000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [525, 528, 39], ⟨areaIndex (1, 7, 8), true, ((mkRat (514551) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [20, 480, 509], ⟨areaIndex (2, 4, 7), true, ((mkRat (634973) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [20, 523, 510], ⟨areaIndex (2, 4, 8), true, ((mkRat (300653) 500000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [527, 24, 39], ⟨areaIndex (2, 7, 8), true, ((mkRat (83161) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [512, 32, 514], ⟨areaIndex (3, 4, 8), true, ((mkRat (487379) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [32, 524, 515], ⟨areaIndex (3, 6, 8), true, ((mkRat (104553) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [40, 25, 63, 477, 533, 507], ⟨areaIndex (4, 6, 7), true, ((mkRat (118601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [40, 25, 63, 477, 534, 543], ⟨areaIndex (4, 6, 8), true, ((mkRat (154007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 25, 63, 477, 535, 512], ⟨areaIndex (4, 6, 9), true, ((mkRat (2031) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [40, 25, 63, 477, 526, 31, 36], ⟨areaIndex (6, 7, 9), true, ((mkRat (14543) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [531, 32, 529, 505, 522, 544], ⟨areaIndex (6, 8, 9), true, ((mkRat (7751) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 2, false⟩, [47, 545, 518, 513, 0, 5, 503], ⟨areaIndex (0, 2, 6), true, ((mkRat (271637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [48, 546, 16, 513, 1, 8, 532], ⟨areaIndex (0, 3, 6), true, ((mkRat (305029) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 7, false⟩, [48, 546, 16, 513, 500, 533, 536], ⟨areaIndex (0, 6, 7), true, ((mkRat (268379) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 3, false⟩, [48, 546, 16, 513, 506, 493, 494], ⟨areaIndex (2, 3, 6), true, ((mkRat (373849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 7, false⟩, [48, 546, 16, 513, 516, 540, 542], ⟨areaIndex (2, 6, 7), true, ((mkRat (431707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 8, true⟩, [49, 25, 20, 553, 504, 532, 43], ⟨areaIndex (0, 6, 8), false, ((mkRat (375277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 4, true⟩, [49, 25, 20, 553, 508, 537], ⟨areaIndex (1, 4, 6), true, ((mkRat (28627) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 3, true⟩, [50, 32, 24, 486, 4, 531], ⟨areaIndex (0, 3, 9), false, ((mkRat (628201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 6, true⟩, [50, 32, 24, 486, 550, 551, 522], ⟨areaIndex (0, 6, 9), true, ((mkRat (333819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 6, true⟩, [50, 32, 24, 486, 519, 517, 16], ⟨areaIndex (1, 6, 9), true, ((mkRat (9597) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 4, 8, true⟩, [50, 32, 24, 486, 541, 543], ⟨areaIndex (4, 8, 9), true, ((mkRat (6961) 40000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [54, 39, 560, 36, 493, 18, 494], ⟨areaIndex (2, 3, 9), true, ((mkRat (119403) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [545, 63, 552], ⟨areaIndex (0, 4, 7), true, ((mkRat (211633) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [546, 63, 522], ⟨areaIndex (0, 4, 8), true, ((mkRat (636669) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [547, 63, 558], ⟨areaIndex (0, 4, 9), true, ((mkRat (313271) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [25, 517, 556], ⟨areaIndex (1, 3, 4), true, ((mkRat (540141) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [545, 556, 518], ⟨areaIndex (1, 4, 7), true, ((mkRat (255343) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [547, 556, 559], ⟨areaIndex (1, 4, 9), true, ((mkRat (36961) 100000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [553, 20, 25], ⟨areaIndex (2, 3, 4), true, ((mkRat (559849) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [561, 24, 32], ⟨areaIndex (2, 3, 8), true, ((mkRat (212403) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [20, 554, 545], ⟨areaIndex (2, 4, 7), true, ((mkRat (160827) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [20, 523, 546], ⟨areaIndex (2, 4, 8), true, ((mkRat (300939) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [512, 32, 560], ⟨areaIndex (3, 4, 8), true, ((mkRat (48871) 100000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [32, 524, 549], ⟨areaIndex (3, 6, 8), true, ((mkRat (104757) 250000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [39, 548, 549], ⟨areaIndex (6, 7, 8), true, ((mkRat (4167) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 7⟩), [530, 2, 562, 1, 40], ⟨areaIndex (0, 1, 7), true, ((mkRat (11559) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [532, 2, 563, 1, 40], ⟨areaIndex (0, 1, 8), true, ((mkRat (168251) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [505, 2, 564, 1, 40], ⟨areaIndex (0, 1, 9), true, ((mkRat (75819) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 562, 5, 530, 40], ⟨areaIndex (0, 2, 7), true, ((mkRat (154809) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [8, 526, 530, 564, 42], ⟨areaIndex (0, 3, 9), true, ((mkRat (451267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [568, 1, 565, 4, 40], ⟨areaIndex (1, 2, 3), true, ((mkRat (142049) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [512, 530, 31, 8, 557], ⟨areaIndex (3, 4, 7), true, ((mkRat (1279) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [570, 2, 566, 5, 42], ⟨areaIndex (1, 2, 4), true, ((mkRat (276997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [572, 63, 25, 563, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (77159) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 9⟩), [512, 63, 25, 564, 40], ⟨areaIndex (4, 6, 9), true, ((mkRat (25439) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [581, 564, 36, 8, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (22313) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 6⟩), [20, 565, 25, 582, 49], ⟨areaIndex (1, 4, 6), true, ((mkRat (23011) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 6, 7⟩), [570, 25, 20, 581, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (119393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [32, 522, 573, 529, 531], ⟨areaIndex (6, 8, 9), true, ((mkRat (62101) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 9⟩), [571, 32, 24, 572, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (17433) 100000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 7), [582, 530, 570, 1, 566, 4, 40], ⟨areaIndex (1, 2, 7), true, ((mkRat (367049) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [573, 2, 16, 8, 538, 63, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (83787) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 6 7 8), [574, 2, 539, 63, 16, 562, 43], ⟨areaIndex (1, 6, 7), true, ((mkRat (2797) 10000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 4 7), [5, 592, 570, 107, 578, 586, 42], ⟨areaIndex (1, 2, 6), true, ((mkRat (234831) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [8, 525, 581, 577, 530, 567, 42], ⟨areaIndex (1, 3, 9), true, ((mkRat (352749) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [574, 5, 536, 20, 522, 570, 51], ⟨areaIndex (0, 6, 7), true, ((mkRat (269989) 500000))⟩⟩,
    ⟨.relation (.six 2 4 1 6 7 8), [574, 582, 539, 20, 16, 570, 51], ⟨areaIndex (1, 6, 7), true, ((mkRat (140527) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 8), [107, 572, 16, 8, 576, 25, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (29247) 100000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 4 7), [5, 574, 570, 597, 578, 583, 42], ⟨areaIndex (2, 6, 8), true, ((mkRat (17957) 50000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [8, 548, 581, 558, 530, 584, 42], ⟨areaIndex (3, 6, 9), true, ((mkRat (203289) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 6 8), [107, 39, 16, 526, 576, 548, 555], ⟨areaIndex (1, 7, 9), true, ((mkRat (225721) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 39, 563, 31, 532, 36, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (13687) 40000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [568, 39, 571, 31, 569, 36, 53], ⟨areaIndex (2, 7, 9), true, ((mkRat (231759) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 589, 565, 529, 2, 32, 40], ⟨areaIndex (1, 8, 9), true, ((mkRat (19907) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [4, 589, 8, 24, 5, 32, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (215719) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [581, 8, 42], ⟨areaIndex (0, 3, 7), true, ((mkRat (91663) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [110, 108, 597], ⟨areaIndex (0, 3, 8), false, ((mkRat (944287) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [32, 579, 604], ⟨areaIndex (0, 3, 8), true, ((mkRat (379993) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [587, 63, 595], ⟨areaIndex (0, 4, 7), true, ((mkRat (53159) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [583, 63, 597], ⟨areaIndex (0, 4, 8), true, ((mkRat (637961) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [584, 63, 558], ⟨areaIndex (0, 4, 9), true, ((mkRat (156687) 250000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [601, 604, 39], ⟨areaIndex (0, 7, 8), true, ((mkRat (325447) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [25, 591, 586], ⟨areaIndex (1, 3, 4), true, ((mkRat (543203) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [32, 594, 603], ⟨areaIndex (1, 3, 8), true, ((mkRat (644819) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [600, 603, 39], ⟨areaIndex (1, 7, 8), true, ((mkRat (517791) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [20, 554, 587], ⟨areaIndex (2, 4, 7), true, ((mkRat (6441) 10000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [20, 598, 583], ⟨areaIndex (2, 4, 8), true, ((mkRat (303229) 500000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [602, 24, 39], ⟨areaIndex (2, 7, 8), true, ((mkRat (417759) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [585, 32, 589], ⟨areaIndex (3, 4, 8), true, ((mkRat (24523) 50000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [32, 599, 588], ⟨areaIndex (3, 6, 8), true, ((mkRat (420491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [40, 25, 63, 551, 608, 581], ⟨areaIndex (4, 6, 7), true, ((mkRat (119523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [40, 25, 63, 551, 609, 618], ⟨areaIndex (4, 6, 8), true, ((mkRat (77389) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 25, 63, 551, 610, 585], ⟨areaIndex (4, 6, 9), true, ((mkRat (20411) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [40, 25, 63, 551, 601, 31, 36], ⟨areaIndex (6, 7, 9), true, ((mkRat (29107) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [606, 32, 604, 579, 597, 619], ⟨areaIndex (6, 8, 9), true, ((mkRat (1951) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 2, false⟩, [47, 620, 596, 586, 0, 5, 578], ⟨areaIndex (0, 2, 6), true, ((mkRat (273587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [48, 621, 16, 586, 1, 8, 607], ⟨areaIndex (0, 3, 6), true, ((mkRat (611721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 7, false⟩, [48, 621, 16, 586, 575, 608, 611], ⟨areaIndex (0, 6, 7), true, ((mkRat (21633) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 3, false⟩, [48, 621, 16, 586, 580, 568, 569], ⟨areaIndex (2, 3, 6), true, ((mkRat (376929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 7, false⟩, [48, 621, 16, 586, 590, 615, 617], ⟨areaIndex (2, 6, 7), true, ((mkRat (437171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 4, true⟩, [49, 25, 20, 628, 582, 612], ⟨areaIndex (1, 4, 6), true, ((mkRat (57743) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 3, true⟩, [50, 32, 24, 561, 4, 606], ⟨areaIndex (0, 3, 9), false, ((mkRat (313767) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 6, true⟩, [50, 32, 24, 561, 625, 626, 597], ⟨areaIndex (0, 6, 9), true, ((mkRat (83847) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 6, true⟩, [50, 32, 24, 561, 593, 591, 16], ⟨areaIndex (1, 6, 9), true, ((mkRat (77189) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 4, 8, true⟩, [50, 32, 24, 561, 616, 618], ⟨areaIndex (4, 8, 9), true, ((mkRat (175341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [54, 39, 634, 36, 568, 18, 569], ⟨areaIndex (2, 3, 9), true, ((mkRat (239991) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [620, 63, 627], ⟨areaIndex (0, 4, 7), true, ((mkRat (851521) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [621, 63, 597], ⟨areaIndex (0, 4, 8), true, ((mkRat (638421) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [622, 63, 632], ⟨areaIndex (0, 4, 9), true, ((mkRat (78577) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [25, 591, 630], ⟨areaIndex (1, 3, 4), true, ((mkRat (271817) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [620, 630, 596], ⟨areaIndex (1, 4, 7), true, ((mkRat (516063) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [622, 630, 633], ⟨areaIndex (1, 4, 9), true, ((mkRat (371919) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [628, 20, 25], ⟨areaIndex (2, 3, 4), true, ((mkRat (562929) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [635, 24, 32], ⟨areaIndex (2, 3, 8), true, ((mkRat (425991) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [20, 629, 620], ⟨areaIndex (2, 4, 7), true, ((mkRat (324847) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [20, 598, 621], ⟨areaIndex (2, 4, 8), true, ((mkRat (303459) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [585, 32, 634], ⟨areaIndex (3, 4, 8), true, ((mkRat (491471) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [32, 599, 624], ⟨areaIndex (3, 6, 8), true, ((mkRat (421153) 1000000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [39, 623, 624], ⟨areaIndex (6, 7, 8), true, ((mkRat (83573) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [607, 2, 637, 1, 40], ⟨areaIndex (0, 1, 8), true, ((mkRat (337513) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [579, 2, 638, 1, 40], ⟨areaIndex (0, 1, 9), true, ((mkRat (761) 2500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 636, 5, 605, 40], ⟨areaIndex (0, 2, 7), true, ((mkRat (15587) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 7, 8⟩), [5, 611, 651, 637, 42], ⟨areaIndex (0, 2, 8), true, ((mkRat (188511) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [8, 601, 605, 638, 42], ⟨areaIndex (0, 3, 9), true, ((mkRat (28341) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [642, 1, 639, 4, 40], ⟨areaIndex (1, 2, 3), true, ((mkRat (28571) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [585, 605, 31, 8, 631], ⟨areaIndex (3, 4, 7), true, ((mkRat (102893) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [644, 2, 640, 5, 42], ⟨areaIndex (1, 2, 4), true, ((mkRat (279877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [646, 63, 25, 637, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (155017) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 9⟩), [585, 63, 25, 638, 40], ⟨areaIndex (4, 6, 9), true, ((mkRat (102231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [655, 638, 36, 8, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (224311) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 6⟩), [20, 639, 25, 656, 49], ⟨areaIndex (1, 4, 6), true, ((mkRat (7247) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 6, 7⟩), [644, 25, 20, 655, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (120453) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 6, 9⟩), [32, 597, 647, 604, 606], ⟨areaIndex (6, 8, 9), true, ((mkRat (25003) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 9⟩), [645, 32, 24, 646, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (175577) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 7), [656, 605, 644, 1, 640, 4, 40], ⟨areaIndex (1, 2, 7), true, ((mkRat (7423) 20000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [647, 2, 16, 8, 613, 63, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (336923) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [8, 600, 655, 650, 605, 641, 42], ⟨areaIndex (1, 3, 9), true, ((mkRat (44453) 125000))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [648, 5, 611, 20, 597, 644, 51], ⟨areaIndex (0, 6, 7), true, ((mkRat (136043) 250000))⟩⟩,
    ⟨.relation (.six 2 4 1 6 7 8), [648, 656, 614, 20, 16, 644, 51], ⟨areaIndex (1, 6, 7), true, ((mkRat (284027) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 8), [107, 646, 16, 8, 649, 25, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (293237) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 4 7), [5, 648, 644, 669, 651, 657, 42], ⟨areaIndex (2, 6, 8), true, ((mkRat (181127) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 4 7), [8, 623, 655, 632, 605, 658, 42], ⟨areaIndex (3, 6, 9), true, ((mkRat (204339) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 39, 637, 31, 607, 36, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (85717) 250000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [642, 39, 645, 31, 643, 36, 53], ⟨areaIndex (2, 7, 9), true, ((mkRat (116559) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 663, 639, 604, 2, 32, 40], ⟨areaIndex (1, 8, 9), true, ((mkRat (200477) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [4, 663, 8, 24, 5, 32, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (43179) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [655, 8, 42], ⟨areaIndex (0, 3, 7), true, ((mkRat (23059) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [110, 108, 669], ⟨areaIndex (0, 3, 8), false, ((mkRat (5897) 6250))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [32, 653, 675], ⟨areaIndex (0, 3, 8), true, ((mkRat (762351) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [657, 63, 669], ⟨areaIndex (0, 4, 8), true, ((mkRat (639427) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [658, 63, 632], ⟨areaIndex (0, 4, 9), true, ((mkRat (78599) 125000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [672, 675, 39], ⟨areaIndex (0, 7, 8), true, ((mkRat (651763) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [25, 665, 660], ⟨areaIndex (1, 3, 4), true, ((mkRat (4367) 8000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [32, 666, 674], ⟨areaIndex (1, 3, 8), true, ((mkRat (649101) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [20, 629, 661], ⟨areaIndex (2, 4, 7), true, ((mkRat (10166) 15625))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [20, 670, 657], ⟨areaIndex (2, 4, 8), true, ((mkRat (610271) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [673, 24, 39], ⟨areaIndex (2, 7, 8), true, ((mkRat (209559) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [659, 32, 663], ⟨areaIndex (3, 4, 8), true, ((mkRat (61611) 125000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [32, 671, 662], ⟨areaIndex (3, 6, 8), true, ((mkRat (211177) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [40, 25, 63, 626, 679, 687], ⟨areaIndex (4, 6, 8), true, ((mkRat (31077) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 9, true⟩, [40, 25, 63, 626, 680, 659], ⟨areaIndex (4, 6, 9), true, ((mkRat (4099) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [40, 25, 63, 626, 672, 31, 36], ⟨areaIndex (6, 7, 9), true, ((mkRat (116493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [677, 32, 675, 653, 669, 688], ⟨areaIndex (6, 8, 9), true, ((mkRat (25109) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 2, false⟩, [47, 661, 668, 660, 0, 5, 651], ⟨areaIndex (0, 2, 6), true, ((mkRat (275199) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [48, 689, 16, 660, 1, 8, 678], ⟨areaIndex (0, 3, 6), true, ((mkRat (306511) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 3, false⟩, [48, 689, 16, 660, 654, 642, 643], ⟨areaIndex (2, 3, 6), true, ((mkRat (189507) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 7, false⟩, [48, 689, 16, 660, 664, 684, 686], ⟨areaIndex (2, 6, 7), true, ((mkRat (441167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 8, true⟩, [49, 25, 20, 695, 652, 678, 43], ⟨areaIndex (0, 6, 8), false, ((mkRat (187031) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 1, 4, true⟩, [49, 25, 20, 695, 656, 682], ⟨areaIndex (1, 4, 6), true, ((mkRat (116267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 4, 7, true⟩, [49, 25, 20, 695, 684, 655], ⟨areaIndex (4, 6, 7), true, ((mkRat (15073) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 3, true⟩, [50, 32, 24, 635, 4, 677], ⟨areaIndex (0, 3, 9), false, ((mkRat (156753) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 6, true⟩, [50, 32, 24, 635, 693, 694, 669], ⟨areaIndex (0, 6, 9), true, ((mkRat (1052) 3125))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 4, 8, true⟩, [50, 32, 24, 635, 685, 687], ⟨areaIndex (4, 8, 9), true, ((mkRat (176339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [54, 39, 702, 36, 642, 18, 643], ⟨areaIndex (2, 3, 9), true, ((mkRat (30097) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [699, 63, 667], ⟨areaIndex (0, 4, 7), true, ((mkRat (855929) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [689, 63, 669], ⟨areaIndex (0, 4, 8), true, ((mkRat (127959) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [690, 63, 701], ⟨areaIndex (0, 4, 9), true, ((mkRat (39393) 62500))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [25, 665, 698], ⟨areaIndex (1, 3, 4), true, ((mkRat (54619) 100000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [699, 698, 668], ⟨areaIndex (1, 4, 7), true, ((mkRat (260439) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [695, 20, 25], ⟨areaIndex (2, 3, 4), true, ((mkRat (282507) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [703, 24, 32], ⟨areaIndex (2, 3, 8), true, ((mkRat (53347) 125000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 6), [20, 696, 699], ⟨areaIndex (2, 4, 7), true, ((mkRat (654751) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 6), [20, 670, 689], ⟨areaIndex (2, 4, 8), true, ((mkRat (610639) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [659, 32, 702], ⟨areaIndex (3, 4, 8), true, ((mkRat (9873) 20000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [32, 671, 692], ⟨areaIndex (3, 6, 8), true, ((mkRat (105721) 250000))⟩⟩,
    ⟨.relation (.fan (6, 7, 8) 9), [39, 691, 692], ⟨areaIndex (6, 7, 8), true, ((mkRat (167519) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [678, 2, 705, 1, 40], ⟨areaIndex (0, 1, 8), true, ((mkRat (84577) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [4, 704, 5, 676, 40], ⟨areaIndex (0, 2, 7), true, ((mkRat (78379) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [8, 672, 676, 706, 42], ⟨areaIndex (0, 3, 9), true, ((mkRat (91039) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [659, 676, 31, 8, 700], ⟨areaIndex (3, 4, 7), true, ((mkRat (25839) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 7⟩), [711, 2, 708, 5, 42], ⟨areaIndex (1, 2, 4), true, ((mkRat (35299) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [713, 63, 25, 705, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (155567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [719, 706, 36, 8, 42], ⟨areaIndex (3, 4, 9), true, ((mkRat (225267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 6⟩), [20, 707, 25, 720, 49], ⟨areaIndex (1, 4, 6), true, ((mkRat (58333) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 2, 3, 6, 7⟩), [711, 25, 20, 719, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (7581) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 8⟩), [96, 697, 16, 694, 714], ⟨areaIndex (0, 1, 6), false, ((mkRat (245067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 9⟩), [712, 32, 24, 713, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (4413) 25000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [714, 2, 16, 8, 683, 63, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (338239) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 8), [108, 51, 669, 709, 678, 20, 714], ⟨areaIndex (0, 2, 4), false, ((mkRat (38397) 62500))⟩⟩,
    ⟨.relation (.six 2 4 0 6 7 8), [715, 5, 681, 20, 669, 711, 51], ⟨areaIndex (0, 6, 7), true, ((mkRat (273749) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 6 8), [107, 713, 16, 8, 716, 25, 46], ⟨areaIndex (0, 6, 8), true, ((mkRat (293843) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 2 4 7), [5, 715, 711, 730, 717, 721, 42], ⟨areaIndex (2, 6, 8), true, ((mkRat (364737) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 39, 705, 31, 678, 36, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (171707) 500000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [709, 39, 712, 31, 710, 36, 53], ⟨areaIndex (2, 7, 9), true, ((mkRat (234081) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [4, 726, 8, 24, 5, 32, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (216027) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [727, 108, 725], ⟨areaIndex (0, 1, 3), false, ((mkRat (302153) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [32, 718, 734], ⟨areaIndex (0, 3, 8), true, ((mkRat (382111) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [724, 63, 729], ⟨areaIndex (0, 4, 7), true, ((mkRat (859967) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [721, 63, 730], ⟨areaIndex (0, 4, 8), true, ((mkRat (640583) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [732, 734, 39], ⟨areaIndex (0, 7, 8), true, ((mkRat (652441) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [25, 727, 723], ⟨areaIndex (1, 3, 4), true, ((mkRat (109581) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 7)), [20, 696, 724], ⟨areaIndex (2, 4, 7), true, ((mkRat (655463) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 6, 8)), [20, 731, 721], ⟨areaIndex (2, 4, 8), true, ((mkRat (76663) 125000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [733, 24, 39], ⟨areaIndex (2, 7, 8), true, ((mkRat (420081) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [722, 32, 726], ⟨areaIndex (3, 4, 8), true, ((mkRat (494787) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [36, 726, 39], ⟨areaIndex (4, 7, 8), true, ((mkRat (9063) 25000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 728 (0, 2, 4) true, [((mkRat (38397) 62500), []), (-1, [1])]⟩,
    ⟨.endpoint 736 (0, 3, 8) true, [((mkRat (-382111) 500000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 735 (0, 1, 3) false, [((mkRat (302153) 500000), []), (-1, [0])]⟩,
    ⟨.endpoint 739 (0, 7, 8) true, [((mkRat (-652441) 1000000), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 737 (0, 4, 7) false, [((mkRat (-859967) 1000000), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 738 (0, 4, 8) false, [((mkRat (-640583) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 716 (0, 1, 8) false, [((mkRat (-84577) 250000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 710 (2, 3, 8) true, [((mkRat (-53347) 125000), []), (1, [1, 2]), (-1, [1, 11]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 709 (2, 3, 4) true, [((mkRat (217493) 500000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 743 (2, 7, 8) true, [((mkRat (-420081) 1000000), []), (1, [1, 9]), (-1, [1, 11]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 741 (2, 4, 7) false, [((mkRat (-655463) 1000000), []), (-1, [1]), (1, [1, 9]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 742 (2, 4, 8) false, [((mkRat (-76663) 125000), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 30 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 744 (3, 4, 8) false, [((mkRat (-1494787) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 740 (1, 3, 4) true, [((mkRat (90419) 200000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 745 (4, 7, 8) true, [((mkRat (-9063) 25000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩],
    [⟨0, 1, true, ((mkRat (204531) 500000))⟩,
    ⟨0, 2, true, ((mkRat (26363) 250000))⟩,
    ⟨1, 1, false, ((mkRat (38397) 62500))⟩,
    ⟨2, 11, true, ((mkRat (16331) 20000))⟩,
    ⟨3, 0, false, ((mkRat (302153) 500000))⟩,
    ⟨4, 8, true, ((mkRat (99543) 125000))⟩,
    ⟨5, 8, true, ((mkRat (444959) 500000))⟩,
    ⟨6, 3, false, ((mkRat (106779) 500000))⟩,
    ⟨6, 10, true, ((mkRat (362459) 500000))⟩,
    ⟨7, 0, true, ((mkRat (5189) 12500))⟩,
    ⟨8, 0, true, ((mkRat (217739) 500000))⟩,
    ⟨8, 3, true, ((mkRat (30779) 200000))⟩,
    ⟨9, 1, false, ((mkRat (277671) 500000))⟩,
    ⟨10, 1, false, ((mkRat (8089) 15625))⟩,
    ⟨11, 8, true, ((mkRat (460369) 500000))⟩,
    ⟨11, 9, false, ((mkRat (270467) 500000))⟩,
    ⟨11, 11, true, ((mkRat (865871) 1000000))⟩,
    ⟨12, 8, true, ((mkRat (28953) 31250))⟩,
    ⟨13, 3, false, ((mkRat (201659) 1000000))⟩,
    ⟨13, 10, true, ((mkRat (767199) 1000000))⟩,
    ⟨14, 2, false, ((mkRat (35363) 250000))⟩,
    ⟨14, 8, true, ((mkRat (494489) 500000))⟩,
    ⟨14, 9, true, ((mkRat (252467) 500000))⟩,
    ⟨14, 10, false, ((mkRat (196611) 250000))⟩,
    ⟨15, 11, true, ((mkRat (57251) 62500))⟩,
    ⟨16, 0, false, ((mkRat (539657) 1000000))⟩],
    [((mkRat (217739) 500000), (mkRat (539657) 1000000)), ((mkRat (204531) 500000), (mkRat (8089) 15625)), ((mkRat (26363) 250000), (mkRat (35363) 250000)), ((mkRat (30779) 200000), (mkRat (201659) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (494489) 500000), 1), ((mkRat (252467) 500000), (mkRat (270467) 500000)), ((mkRat (767199) 1000000), (mkRat (196611) 250000)), ((mkRat (57251) 62500), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]⟩⟩

def ppmp_node_rmmmmpmmmEnd : CoordinateLeaf := ⟨ppmp_node_rmmmmpmmmStage0, 17⟩

def ppmp_node_rmmmmpmmmStage0Input : Box := [((mkRat (103051) 250000), (mkRat (112543) 125000)), ((mkRat (204503) 500000), (mkRat (176383) 200000)), ((mkRat (105439) 1000000), (mkRat (227349) 1000000)), ((mkRat (103283) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (31551) 40000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (99247) 200000), (mkRat (814963) 1000000)), ((mkRat (687049) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]

def ppmp_node_rmmmmpmmmStage0Facts0 : List SFact := (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmmmmpmmmStage0SignData1 : List SignStep := (ppmp_node_rmmmmpmmmStage0.signs.drop 0).take 8
def ppmp_node_rmmmmpmmmStage0Facts1 : List SFact := ppmp_node_rmmmmpmmmStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmpmmmStage0Facts0
theorem ppmp_node_rmmmmpmmmStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts0 ppmp_node_rmmmmpmmmStage0SignData1 = some ppmp_node_rmmmmpmmmStage0Facts1 := by
  decide +kernel

def ppmp_node_rmmmmpmmmStage0SignData2 : List SignStep := (ppmp_node_rmmmmpmmmStage0.signs.drop 8).take 8
def ppmp_node_rmmmmpmmmStage0Facts2 : List SFact := ppmp_node_rmmmmpmmmStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmpmmmStage0Facts1
theorem ppmp_node_rmmmmpmmmStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts1 ppmp_node_rmmmmpmmmStage0SignData2 = some ppmp_node_rmmmmpmmmStage0Facts2 := by
  decide +kernel

def ppmp_node_rmmmmpmmmStage0SignData3 : List SignStep := (ppmp_node_rmmmmpmmmStage0.signs.drop 16).take 6
def ppmp_node_rmmmmpmmmStage0Facts3 : List SFact := ppmp_node_rmmmmpmmmStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmpmmmStage0Facts2
theorem ppmp_node_rmmmmpmmmStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts2 ppmp_node_rmmmmpmmmStage0SignData3 = some ppmp_node_rmmmmpmmmStage0Facts3 := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts0 ppmp_node_rmmmmpmmmStage0.signs = some ppmp_node_rmmmmpmmmStage0Facts3 := by
  let chunks := ppmp_node_rmmmmpmmmStage0SignData1 ++ (ppmp_node_rmmmmpmmmStage0SignData2 ++ (ppmp_node_rmmmmpmmmStage0SignData3))
  have hSteps : chunks = ppmp_node_rmmmmpmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts0 steps = some ppmp_node_rmmmmpmmmStage0Facts3)
    hSteps (replaySigns_compose ppmp_node_rmmmmpmmmStage0Signs1_checked (replaySigns_compose ppmp_node_rmmmmpmmmStage0Signs2_checked (ppmp_node_rmmmmpmmmStage0Signs3_checked)))

theorem ppmp_node_rmmmmpmmmStage0Seeds0_checked :
    (listSlice ppmp_node_rmmmmpmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Seeds1_checked :
    (listSlice ppmp_node_rmmmmpmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Seeds2_checked :
    (listSlice ppmp_node_rmmmmpmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Seeds3_checked :
    (listSlice ppmp_node_rmmmmpmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Seeds4_checked :
    (listSlice ppmp_node_rmmmmpmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Seeds5_checked :
    (listSlice ppmp_node_rmmmmpmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Seeds6_checked :
    (listSlice ppmp_node_rmmmmpmmmStage0.area.seeds (48,7)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Seeds_checked : ppmp_node_rmmmmpmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmpmmmStage0Seeds0_checked, ppmp_node_rmmmmpmmmStage0Seeds1_checked, ppmp_node_rmmmmpmmmStage0Seeds2_checked, ppmp_node_rmmmmpmmmStage0Seeds3_checked, ppmp_node_rmmmmpmmmStage0Seeds4_checked, ppmp_node_rmmmmpmmmStage0Seeds5_checked, ppmp_node_rmmmmpmmmStage0Seeds6_checked]

def ppmp_node_rmmmmpmmmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (21074238653) 125000000000))⟩,
    ⟨13, true, ((mkRat (103051) 250000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (3251362101) 10000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (204503) 500000))⟩,
    ⟨27, true, ((mkRat (5930382497) 50000000000))⟩,
    ⟨28, true, ((mkRat (140503581647) 500000000000))⟩,
    ⟨34, true, ((mkRat (948735756037) 1000000000000))⟩,
    ⟨38, true, ((mkRat (501767976913) 1000000000000))⟩,
    ⟨47, true, ((mkRat (65168566861) 100000000000))⟩,
    ⟨128, true, ((mkRat (51734828983) 200000000000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨149, true, ((mkRat (279) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (279) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (279) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨249, true, ((mkRat (279) 1000))⟩,
    ⟨278, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (279) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (989109943763) 1000000000000))⟩,
    ⟨38, false, ((mkRat (189535495567) 200000000000))⟩,
    ⟨47, false, ((mkRat (97004896283) 100000000000))⟩,
    ⟨48, false, ((mkRat (744002518133) 1000000000000))⟩,
    ⟨49, false, ((mkRat (7688417971) 10000000000))⟩,
    ⟨78, false, ((mkRat (17121936247) 20000000000))⟩,
    ⟨134, false, ((mkRat (131393503911) 200000000000))⟩,
    ⟨147, false, ((mkRat (307676834109) 500000000000))⟩,
    ⟨148, false, ((mkRat (450645175413) 1000000000000))⟩,
    ⟨234, false, ((mkRat (660499818327) 1000000000000))⟩,
    ⟨238, false, ((mkRat (581796661469) 1000000000000))⟩,
    ⟨248, false, ((mkRat (2224) 3125))⟩,
    ⟨278, false, ((mkRat (56569846229) 100000000000))⟩,
    ⟨348, false, ((mkRat (124343979) 195312500))⟩,
    ⟨478, false, ((mkRat (9869139) 19531250))⟩,
    ⟨239, false, ((mkRat (395797) 1000000))⟩,
    ⟨18, true, ((mkRat (214549) 1000000))⟩,
    ⟨37, true, ((mkRat (73339) 500000))⟩,
    ⟨234, true, ((mkRat (306691) 1000000))⟩,
    ⟨347, true, ((mkRat (68143) 500000))⟩,
    ⟨134, true, ((mkRat (390649) 1000000))⟩,
    ⟨48, true, ((mkRat (221201) 500000))⟩,
    ⟨49, true, ((mkRat (52009) 125000))⟩,
    ⟨46, true, ((mkRat (191173) 1000000))⟩,
    ⟨348, true, ((mkRat (20939) 62500))⟩,
    ⟨349, true, ((mkRat (37353) 250000))⟩,
    ⟨468, true, ((mkRat (97397) 1000000))⟩,
    ⟨138, true, ((mkRat (284773) 1000000))⟩,
    ⟨489, true, ((mkRat (100663) 1000000))⟩,
    ⟨36, true, ((mkRat (38843) 100000))⟩,
    ⟨247, true, ((mkRat (349873) 1000000))⟩,
    ⟨136, true, ((mkRat (226639) 1000000))⟩,
    ⟨167, true, ((mkRat (23503) 125000))⟩,
    ⟨138, true, ((mkRat (345199) 1000000))⟩,
    ⟨236, true, ((mkRat (187913) 1000000))⟩,
    ⟨267, true, ((mkRat (183163) 1000000))⟩,
    ⟨127, true, ((mkRat (40279) 200000))⟩,
    ⟨247, true, ((mkRat (22791) 62500))⟩,
    ⟨279, true, ((mkRat (6739) 50000))⟩,
    ⟨239, true, ((mkRat (143547) 1000000))⟩,
    ⟨68, true, ((mkRat (234907) 1000000))⟩,
    ⟨268, true, ((mkRat (217849) 1000000))⟩,
    ⟨368, true, ((mkRat (1603) 5000))⟩,
    ⟨79, true, ((mkRat (138257) 500000))⟩,
    ⟨89, true, ((mkRat (102673) 500000))⟩,
    ⟨39, true, ((mkRat (65861) 200000))⟩,
    ⟨38, true, ((mkRat (627651) 1000000))⟩,
    ⟨48, true, ((mkRat (523477) 1000000))⟩,
    ⟨78, true, ((mkRat (28743) 50000))⟩,
    ⟨134, true, ((mkRat (412639) 1000000))⟩,
    ⟨147, true, ((mkRat (46753) 125000))⟩,
    ⟨234, true, ((mkRat (373913) 1000000))⟩,
    ⟨238, true, ((mkRat (329547) 1000000))⟩,
    ⟨247, true, ((mkRat (369163) 1000000))⟩,
    ⟨278, true, ((mkRat (16039) 50000))⟩,
    ⟨348, true, ((mkRat (13723) 40000))⟩,
    ⟨136, false, ((mkRat (429463) 1000000))⟩,
    ⟨468, true, ((mkRat (14441) 125000))⟩,
    ⟨679, true, ((mkRat (55127) 500000))⟩,
    ⟨489, true, ((mkRat (125709) 1000000))⟩,
    ⟨236, true, ((mkRat (9699) 40000))⟩,
    ⟨367, true, ((mkRat (115001) 1000000))⟩,
    ⟨239, true, ((mkRat (169403) 1000000))⟩,
    ⟨26, true, ((mkRat (120703) 500000))⟩,
    ⟨36, true, ((mkRat (56739) 100000))⟩,
    ⟨67, true, ((mkRat (222031) 500000))⟩,
    ⟨267, true, ((mkRat (130327) 500000))⟩,
    ⟨16, true, ((mkRat (37147) 250000))⟩,
    ⟨36, false, ((mkRat (348739) 500000))⟩,
    ⟨67, false, ((mkRat (329763) 500000))⟩,
    ⟨368, false, ((mkRat (539279) 1000000))⟩,
    ⟨39, false, ((mkRat (7873) 12500))⟩,
    ⟨69, true, ((mkRat (289093) 1000000))⟩,
    ⟨39, true, ((mkRat (191409) 500000))⟩,
    ⟨49, false, ((mkRat (749909) 1000000))⟩,
    ⟨239, true, ((mkRat (94119) 500000))⟩,
    ⟨369, true, ((mkRat (140363) 1000000))⟩,
    ⟨38, true, ((mkRat (170291) 250000))⟩,
    ⟨47, true, ((mkRat (145647) 200000))⟩,
    ⟨48, true, ((mkRat (67701) 125000))⟩,
    ⟨49, true, ((mkRat (286633) 500000))⟩,
    ⟨148, true, ((mkRat (37691) 125000))⟩,
    ⟨234, true, ((mkRat (17139) 40000))⟩,
    ⟨238, true, ((mkRat (187119) 500000))⟩,
    ⟨247, true, ((mkRat (223327) 500000))⟩,
    ⟨248, true, ((mkRat (426377) 1000000))⟩,
    ⟨368, true, ((mkRat (326363) 1000000))⟩,
    ⟨478, true, ((mkRat (311709) 1000000))⟩,
    ⟨678, true, ((mkRat (148127) 500000))⟩,
    ⟨18, true, ((mkRat (72439) 250000))⟩,
    ⟨27, true, ((mkRat (32281) 250000))⟩,
    ⟨28, true, ((mkRat (332591) 1000000))⟩,
    ⟨123, true, ((mkRat (217361) 1000000))⟩,
    ⟨37, true, ((mkRat (152773) 1000000))⟩,
    ⟨347, true, ((mkRat (22041) 125000))⟩,
    ⟨124, true, ((mkRat (109529) 500000))⟩,
    ⟨467, true, ((mkRat (102551) 1000000))⟩,
    ⟨348, true, ((mkRat (403309) 1000000))⟩,
    ⟨349, true, ((mkRat (4879) 25000))⟩,
    ⟨68, true, ((mkRat (29473) 125000))⟩,
    ⟨468, true, ((mkRat (24507) 200000))⟩,
    ⟨689, true, ((mkRat (48337) 500000))⟩,
    ⟨489, true, ((mkRat (74137) 500000))⟩,
    ⟨127, true, ((mkRat (255141) 1000000))⟩,
    ⟨236, true, ((mkRat (65627) 250000))⟩,
    ⟨136, true, ((mkRat (284283) 1000000))⟩,
    ⟨167, true, ((mkRat (225139) 1000000))⟩,
    ⟨248, true, ((mkRat (427053) 1000000))⟩,
    ⟨68, true, ((mkRat (266537) 1000000))⟩,
    ⟨268, true, ((mkRat (263947) 1000000))⟩,
    ⟨369, true, ((mkRat (175027) 1000000))⟩,
    ⟨79, true, ((mkRat (79303) 250000))⟩,
    ⟨279, true, ((mkRat (179643) 1000000))⟩,
    ⟨89, true, ((mkRat (4241) 20000))⟩,
    ⟨37, true, ((mkRat (77507) 500000))⟩,
    ⟨39, true, ((mkRat (196993) 500000))⟩,
    ⟨38, true, ((mkRat (174759) 250000))⟩,
    ⟨47, true, ((mkRat (368893) 500000))⟩,
    ⟨48, true, ((mkRat (116049) 200000))⟩,
    ⟨78, true, ((mkRat (311131) 500000))⟩,
    ⟨134, true, ((mkRat (470283) 1000000))⟩,
    ⟨234, true, ((mkRat (112127) 250000))⟩,
    ⟨247, true, ((mkRat (91241) 200000))⟩,
    ⟨278, true, ((mkRat (365643) 1000000))⟩,
    ⟨348, true, ((mkRat (218217) 500000))⟩,
    ⟨368, true, ((mkRat (364701) 1000000))⟩,
    ⟨146, true, ((mkRat (99639) 1000000))⟩,
    ⟨467, true, ((mkRat (103449) 1000000))⟩,
    ⟨468, true, ((mkRat (138909) 1000000))⟩,
    ⟨679, true, ((mkRat (114081) 1000000))⟩,
    ⟨489, true, ((mkRat (154597) 1000000))⟩,
    ⟨689, true, ((mkRat (107761) 1000000))⟩,
    ⟨239, true, ((mkRat (197207) 1000000))⟩,
    ⟨26, true, ((mkRat (63617) 250000))⟩,
    ⟨36, true, ((mkRat (586347) 1000000))⟩,
    ⟨67, true, ((mkRat (47599) 100000))⟩,
    ⟨236, true, ((mkRat (74937) 250000))⟩,
    ⟨267, true, ((mkRat (321067) 1000000))⟩,
    ⟨67, false, ((mkRat (82109) 125000))⟩,
    ⟨68, false, ((mkRat (389233) 1000000))⟩,
    ⟨69, true, ((mkRat (311609) 1000000))⟩,
    ⟨678, false, ((mkRat (751) 1600))⟩,
    ⟨39, true, ((mkRat (50153) 125000))⟩,
    ⟨239, true, ((mkRat (13137) 62500))⟩,
    ⟨38, true, ((mkRat (353137) 500000))⟩,
    ⟨47, true, ((mkRat (192653) 250000))⟩,
    ⟨48, true, ((mkRat (596619) 1000000))⟩,
    ⟨49, true, ((mkRat (297891) 500000))⟩,
    ⟨134, true, ((mkRat (238461) 500000))⟩,
    ⟨147, true, ((mkRat (428227) 1000000))⟩,
    ⟨148, true, ((mkRat (82887) 250000))⟩,
    ⟨234, true, ((mkRat (121437) 250000))⟩,
    ⟨238, true, ((mkRat (12381) 31250))⟩,
    ⟨247, true, ((mkRat (129379) 250000))⟩,
    ⟨248, true, ((mkRat (30991) 62500))⟩,
    ⟨348, true, ((mkRat (442757) 1000000))⟩,
    ⟨368, true, ((mkRat (93947) 250000))⟩,
    ⟨478, true, ((mkRat (340597) 1000000))⟩,
    ⟨17, true, ((mkRat (335721) 1000000))⟩,
    ⟨18, true, ((mkRat (315043) 1000000))⟩,
    ⟨26, true, ((mkRat (130217) 500000))⟩,
    ⟨28, true, ((mkRat (348147) 1000000))⟩,
    ⟨123, true, ((mkRat (247273) 1000000))⟩,
    ⟨37, true, ((mkRat (158411) 1000000))⟩,
    ⟨347, true, ((mkRat (189171) 1000000))⟩,
    ⟨124, true, ((mkRat (122123) 500000))⟩,
    ⟨146, true, ((mkRat (20511) 200000))⟩,
    ⟨467, true, ((mkRat (54509) 500000))⟩,
    ⟨468, true, ((mkRat (141671) 1000000))⟩,
    ⟨469, true, ((mkRat (93737) 1000000))⟩,
    ⟨348, true, ((mkRat (449461) 1000000))⟩,
    ⟨349, true, ((mkRat (207141) 1000000))⟩,
    ⟨489, true, ((mkRat (159119) 1000000))⟩,
    ⟨689, true, ((mkRat (110241) 1000000))⟩,
    ⟨127, true, ((mkRat (295051) 1000000))⟩,
    ⟨236, true, ((mkRat (15291) 50000))⟩,
    ⟨136, true, ((mkRat (305709) 1000000))⟩,
    ⟨167, true, ((mkRat (125061) 500000))⟩,
    ⟨248, true, ((mkRat (500163) 1000000))⟩,
    ⟨68, true, ((mkRat (56111) 200000))⟩,
    ⟨268, true, ((mkRat (306491) 1000000))⟩,
    ⟨369, true, ((mkRat (187649) 1000000))⟩,
    ⟨179, true, ((mkRat (20363) 100000))⟩,
    ⟨79, true, ((mkRat (82229) 250000))⟩,
    ⟨279, true, ((mkRat (25237) 125000))⟩,
    ⟨189, true, ((mkRat (88953) 500000))⟩,
    ⟨89, true, ((mkRat (213577) 1000000))⟩,
    ⟨37, true, ((mkRat (167857) 1000000))⟩,
    ⟨39, true, ((mkRat (405967) 1000000))⟩,
    ⟨38, true, ((mkRat (22267) 31250))⟩,
    ⟨47, true, ((mkRat (776181) 1000000))⟩,
    ⟨48, true, ((mkRat (613399) 1000000))⟩,
    ⟨49, true, ((mkRat (596519) 1000000))⟩,
    ⟨78, false, ((mkRat (211423) 250000))⟩,
    ⟨78, true, ((mkRat (635493) 1000000))⟩,
    ⟨134, true, ((mkRat (31329) 62500))⟩,
    ⟨178, true, ((mkRat (59317) 125000))⟩,
    ⟨234, true, ((mkRat (24591) 50000))⟩,
    ⟨247, true, ((mkRat (104617) 200000))⟩,
    ⟨278, true, ((mkRat (48487) 125000))⟩,
    ⟨348, true, ((mkRat (22963) 50000))⟩,
    ⟨368, true, ((mkRat (39089) 100000))⟩,
    ⟨146, true, ((mkRat (105627) 1000000))⟩,
    ⟨467, true, ((mkRat (54771) 500000))⟩,
    ⟨468, true, ((mkRat (73219) 500000))⟩,
    ⟨469, true, ((mkRat (48061) 500000))⟩,
    ⟨679, true, ((mkRat (115181) 1000000))⟩,
    ⟨169, true, ((mkRat (146393) 1000000))⟩,
    ⟨489, true, ((mkRat (81849) 500000))⟩,
    ⟨689, true, ((mkRat (57813) 500000))⟩,
    ⟨239, true, ((mkRat (5273) 25000))⟩,
    ⟨36, true, ((mkRat (23733) 40000))⟩,
    ⟨67, true, ((mkRat (248441) 500000))⟩,
    ⟨236, true, ((mkRat (66529) 200000))⟩,
    ⟨267, true, ((mkRat (11371) 31250))⟩,
    ⟨68, false, ((mkRat (19257) 50000))⟩,
    ⟨69, true, ((mkRat (320941) 1000000))⟩,
    ⟨39, true, ((mkRat (205913) 500000))⟩,
    ⟨239, true, ((mkRat (55551) 250000))⟩,
    ⟨38, true, ((mkRat (718403) 1000000))⟩,
    ⟨47, true, ((mkRat (797597) 1000000))⟩,
    ⟨48, true, ((mkRat (309083) 500000))⟩,
    ⟨49, true, ((mkRat (152059) 250000))⟩,
    ⟨134, true, ((mkRat (31521) 62500))⟩,
    ⟨147, true, ((mkRat (465291) 1000000))⟩,
    ⟨148, true, ((mkRat (69013) 200000))⟩,
    ⟨149, true, ((mkRat (174071) 500000))⟩,
    ⟨234, true, ((mkRat (103729) 200000))⟩,
    ⟨238, true, ((mkRat (102051) 250000))⟩,
    ⟨247, true, ((mkRat (283207) 500000))⟩,
    ⟨248, true, ((mkRat (545929) 1000000))⟩,
    ⟨348, true, ((mkRat (463839) 1000000))⟩,
    ⟨368, true, ((mkRat (15851) 40000))⟩,
    ⟨478, true, ((mkRat (174849) 500000))⟩,
    ⟨678, true, ((mkRat (323807) 1000000))⟩,
    ⟨17, true, ((mkRat (13927) 40000))⟩,
    ⟨18, true, ((mkRat (325163) 1000000))⟩,
    ⟨19, true, ((mkRat (292199) 1000000))⟩,
    ⟨27, true, ((mkRat (144403) 1000000))⟩,
    ⟨28, true, ((mkRat (179983) 500000))⟩,
    ⟨38, true, ((mkRat (728497) 1000000))⟩,
    ⟨39, true, ((mkRat (213469) 500000))⟩,
    ⟨123, true, ((mkRat (6589) 25000))⟩,
    ⟨347, true, ((mkRat (195291) 1000000))⟩,
    ⟨124, true, ((mkRat (16121) 62500))⟩,
    ⟨467, true, ((mkRat (56369) 500000))⟩,
    ⟨468, true, ((mkRat (36943) 250000))⟩,
    ⟨469, true, ((mkRat (12153) 125000))⟩,
    ⟨348, true, ((mkRat (14577) 31250))⟩,
    ⟨349, true, ((mkRat (213407) 1000000))⟩,
    ⟨146, true, ((mkRat (107329) 1000000))⟩,
    ⟨489, true, ((mkRat (165789) 1000000))⟩,
    ⟨689, true, ((mkRat (2921) 25000))⟩,
    ⟨127, true, ((mkRat (32357) 100000))⟩,
    ⟨167, true, ((mkRat (65527) 250000))⟩,
    ⟨136, true, ((mkRat (316843) 1000000))⟩,
    ⟨139, true, ((mkRat (19889) 62500))⟩,
    ⟨68, true, ((mkRat (285833) 1000000))⟩,
    ⟨268, true, ((mkRat (65527) 200000))⟩,
    ⟨369, true, ((mkRat (97043) 500000))⟩,
    ⟨179, true, ((mkRat (212547) 1000000))⟩,
    ⟨79, true, ((mkRat (335309) 1000000))⟩,
    ⟨279, true, ((mkRat (107571) 500000))⟩,
    ⟨189, true, ((mkRat (11671) 62500))⟩,
    ⟨89, true, ((mkRat (53629) 250000))⟩,
    ⟨37, true, ((mkRat (173977) 1000000))⟩,
    ⟨38, true, ((mkRat (367227) 500000))⟩,
    ⟨47, true, ((mkRat (800793) 1000000))⟩,
    ⟨48, true, ((mkRat (312389) 500000))⟩,
    ⟨49, true, ((mkRat (304669) 500000))⟩,
    ⟨78, true, ((mkRat (25713) 40000))⟩,
    ⟨134, true, ((mkRat (129293) 250000))⟩,
    ⟨138, true, ((mkRat (14949) 25000))⟩,
    ⟨178, true, ((mkRat (492283) 1000000))⟩,
    ⟨247, true, ((mkRat (56961) 100000))⟩,
    ⟨278, true, ((mkRat (200571) 500000))⟩,
    ⟨348, true, ((mkRat (118049) 250000))⟩,
    ⟨368, true, ((mkRat (201963) 500000))⟩,
    ⟨146, true, ((mkRat (54351) 500000))⟩,
    ⟨467, true, ((mkRat (113039) 1000000))⟩,
    ⟨468, true, ((mkRat (150009) 1000000))⟩,
    ⟨469, true, ((mkRat (98539) 1000000))⟩,
    ⟨679, true, ((mkRat (57891) 500000))⟩,
    ⟨169, true, ((mkRat (37281) 250000))⟩,
    ⟨489, true, ((mkRat (84099) 500000))⟩,
    ⟨689, true, ((mkRat (59741) 500000))⟩,
    ⟨26, true, ((mkRat (264369) 1000000))⟩,
    ⟨36, true, ((mkRat (600659) 1000000))⟩,
    ⟨67, true, ((mkRat (102531) 200000))⟩,
    ⟨236, true, ((mkRat (87773) 250000))⟩,
    ⟨267, true, ((mkRat (12283) 31250))⟩,
    ⟨68, false, ((mkRat (380391) 1000000))⟩,
    ⟨146, true, ((mkRat (109137) 1000000))⟩,
    ⟨69, true, ((mkRat (163161) 500000))⟩,
    ⟨239, true, ((mkRat (28669) 125000))⟩,
    ⟨47, true, ((mkRat (816867) 1000000))⟩,
    ⟨48, true, ((mkRat (125403) 200000))⟩,
    ⟨49, true, ((mkRat (308017) 500000))⟩,
    ⟨134, true, ((mkRat (25949) 50000))⟩,
    ⟨147, true, ((mkRat (121071) 250000))⟩,
    ⟨149, true, ((mkRat (223) 625))⟩,
    ⟨234, true, ((mkRat (134273) 250000))⟩,
    ⟨238, true, ((mkRat (51919) 125000))⟩,
    ⟨247, true, ((mkRat (119819) 200000))⟩,
    ⟨248, true, ((mkRat (142661) 250000))⟩,
    ⟨348, true, ((mkRat (94921) 200000))⟩,
    ⟨368, true, ((mkRat (50821) 125000))⟩,
    ⟨478, true, ((mkRat (177099) 500000))⟩,
    ⟨678, true, ((mkRat (41033) 125000))⟩,
    ⟨17, true, ((mkRat (356781) 1000000))⟩,
    ⟨18, true, ((mkRat (330359) 1000000))⟩,
    ⟨19, true, ((mkRat (296869) 1000000))⟩,
    ⟨27, true, ((mkRat (74373) 500000))⟩,
    ⟨28, true, ((mkRat (183591) 500000))⟩,
    ⟨38, true, ((mkRat (148231) 200000))⟩,
    ⟨39, true, ((mkRat (219213) 500000))⟩,
    ⟨123, true, ((mkRat (2181) 8000))⟩,
    ⟨347, true, ((mkRat (39807) 200000))⟩,
    ⟨124, true, ((mkRat (132551) 500000))⟩,
    ⟨467, true, ((mkRat (57637) 500000))⟩,
    ⟨468, true, ((mkRat (30137) 200000))⟩,
    ⟨469, true, ((mkRat (3099) 31250))⟩,
    ⟨348, true, ((mkRat (237533) 500000))⟩,
    ⟨349, true, ((mkRat (108677) 500000))⟩,
    ⟨146, true, ((mkRat (69) 625))⟩,
    ⟨489, true, ((mkRat (169067) 1000000))⟩,
    ⟨689, true, ((mkRat (1501) 12500))⟩,
    ⟨127, true, ((mkRat (341831) 1000000))⟩,
    ⟨136, true, ((mkRat (323059) 1000000))⟩,
    ⟨167, true, ((mkRat (134817) 500000))⟩,
    ⟨126, true, ((mkRat (56163) 250000))⟩,
    ⟨136, true, ((mkRat (161723) 500000))⟩,
    ⟨139, true, ((mkRat (16639) 50000))⟩,
    ⟨67, true, ((mkRat (64159) 125000))⟩,
    ⟨68, true, ((mkRat (144257) 500000))⟩,
    ⟨268, true, ((mkRat (339697) 1000000))⟩,
    ⟨369, true, ((mkRat (98989) 500000))⟩,
    ⟨179, true, ((mkRat (218859) 1000000))⟩,
    ⟨79, true, ((mkRat (338451) 1000000))⟩,
    ⟨279, true, ((mkRat (222491) 1000000))⟩,
    ⟨189, true, ((mkRat (47939) 250000))⟩,
    ⟨89, true, ((mkRat (107489) 500000))⟩,
    ⟨37, true, ((mkRat (177721) 1000000))⟩,
    ⟨38, true, ((mkRat (186601) 250000))⟩,
    ⟨47, true, ((mkRat (819719) 1000000))⟩,
    ⟨48, true, ((mkRat (157593) 250000))⟩,
    ⟨49, true, ((mkRat (616663) 1000000))⟩,
    ⟨78, true, ((mkRat (646429) 1000000))⟩,
    ⟨134, true, ((mkRat (263423) 500000))⟩,
    ⟨138, true, ((mkRat (9649) 15625))⟩,
    ⟨178, true, ((mkRat (100723) 200000))⟩,
    ⟨247, true, ((mkRat (60133) 100000))⟩,
    ⟨278, true, ((mkRat (408491) 1000000))⟩,
    ⟨348, true, ((mkRat (479421) 1000000))⟩,
    ⟨368, true, ((mkRat (205529) 500000))⟩,
    ⟨146, true, ((mkRat (110571) 1000000))⟩,
    ⟨467, true, ((mkRat (57771) 500000))⟩,
    ⟨468, true, ((mkRat (151931) 1000000))⟩,
    ⟨469, true, ((mkRat (9999) 100000))⟩,
    ⟨679, true, ((mkRat (58039) 500000))⟩,
    ⟨489, true, ((mkRat (21327) 125000))⟩,
    ⟨689, true, ((mkRat (3039) 25000))⟩,
    ⟨26, true, ((mkRat (266933) 1000000))⟩,
    ⟨36, true, ((mkRat (9452) 15625))⟩,
    ⟨67, true, ((mkRat (261693) 500000))⟩,
    ⟨236, true, ((mkRat (181111) 500000))⟩,
    ⟨267, true, ((mkRat (411739) 1000000))⟩,
    ⟨68, false, ((mkRat (377693) 1000000))⟩,
    ⟨146, true, ((mkRat (27877) 250000))⟩,
    ⟨69, true, ((mkRat (82367) 250000))⟩,
    ⟨169, true, ((mkRat (150881) 1000000))⟩,
    ⟨239, true, ((mkRat (234063) 1000000))⟩,
    ⟨47, true, ((mkRat (830101) 1000000))⟩,
    ⟨48, true, ((mkRat (315809) 500000))⟩,
    ⟨49, true, ((mkRat (620631) 1000000))⟩,
    ⟨134, true, ((mkRat (263977) 500000))⟩,
    ⟨147, true, ((mkRat (124171) 250000))⟩,
    ⟨149, true, ((mkRat (362379) 1000000))⟩,
    ⟨234, true, ((mkRat (274111) 500000))⟩,
    ⟨238, true, ((mkRat (420063) 1000000))⟩,
    ⟨247, true, ((mkRat (620281) 1000000))⟩,
    ⟨248, true, ((mkRat (146157) 250000))⟩,
    ⟨348, true, ((mkRat (48097) 100000))⟩,
    ⟨368, true, ((mkRat (206269) 500000))⟩,
    ⟨678, true, ((mkRat (165319) 500000))⟩,
    ⟨17, true, ((mkRat (45331) 125000))⟩,
    ⟨18, true, ((mkRat (333401) 1000000))⟩,
    ⟨19, true, ((mkRat (59973) 200000))⟩,
    ⟨27, true, ((mkRat (75769) 500000))⟩,
    ⟨28, true, ((mkRat (185613) 500000))⟩,
    ⟨38, true, ((mkRat (747943) 1000000))⟩,
    ⟨39, true, ((mkRat (444719) 1000000))⟩,
    ⟨123, true, ((mkRat (278107) 1000000))⟩,
    ⟨347, true, ((mkRat (201417) 1000000))⟩,
    ⟨124, true, ((mkRat (269859) 1000000))⟩,
    ⟨467, true, ((mkRat (58489) 500000))⟩,
    ⟨468, true, ((mkRat (38087) 250000))⟩,
    ⟨469, true, ((mkRat (100363) 1000000))⟩,
    ⟨349, true, ((mkRat (219821) 1000000))⟩,
    ⟨146, true, ((mkRat (56167) 500000))⟩,
    ⟨489, true, ((mkRat (17109) 100000))⟩,
    ⟨689, true, ((mkRat (15237) 125000))⟩,
    ⟨127, true, ((mkRat (70737) 200000))⟩,
    ⟨136, true, ((mkRat (65767) 200000))⟩,
    ⟨167, true, ((mkRat (4289) 15625))⟩,
    ⟨126, true, ((mkRat (114447) 500000))⟩,
    ⟨139, true, ((mkRat (342703) 1000000))⟩,
    ⟨67, true, ((mkRat (525953) 1000000))⟩,
    ⟨68, true, ((mkRat (7257) 25000))⟩,
    ⟨268, true, ((mkRat (174411) 500000))⟩,
    ⟨369, true, ((mkRat (50081) 250000))⟩,
    ⟨179, true, ((mkRat (22239) 100000))⟩,
    ⟨79, true, ((mkRat (68023) 200000))⟩,
    ⟨279, true, ((mkRat (7089) 31250))⟩,
    ⟨189, true, ((mkRat (24349) 125000))⟩,
    ⟨89, true, ((mkRat (215263) 1000000))⟩,
    ⟨37, true, ((mkRat (180103) 1000000))⟩,
    ⟨38, false, ((mkRat (946477) 1000000))⟩,
    ⟨38, true, ((mkRat (376491) 500000))⟩,
    ⟨47, true, ((mkRat (104263) 125000))⟩,
    ⟨48, true, ((mkRat (633801) 1000000))⟩,
    ⟨49, true, ((mkRat (155251) 250000))⟩,
    ⟨78, true, ((mkRat (324189) 500000))⟩,
    ⟨134, true, ((mkRat (534169) 1000000))⟩,
    ⟨138, true, ((mkRat (126099) 200000))⟩,
    ⟨178, true, ((mkRat (255091) 500000))⟩,
    ⟨247, true, ((mkRat (621717) 1000000))⟩,
    ⟨278, true, ((mkRat (25803) 62500))⟩,
    ⟨348, true, ((mkRat (483911) 1000000))⟩,
    ⟨368, true, ((mkRat (20761) 50000))⟩,
    ⟨467, true, ((mkRat (23471) 200000))⟩,
    ⟨468, true, ((mkRat (153121) 1000000))⟩,
    ⟨469, true, ((mkRat (807) 8000))⟩,
    ⟨679, true, ((mkRat (58117) 500000))⟩,
    ⟨489, true, ((mkRat (34467) 200000))⟩,
    ⟨689, true, ((mkRat (61479) 500000))⟩,
    ⟨26, true, ((mkRat (269641) 1000000))⟩,
    ⟨36, true, ((mkRat (4863) 8000))⟩,
    ⟨67, true, ((mkRat (531167) 1000000))⟩,
    ⟨236, true, ((mkRat (92309) 250000))⟩,
    ⟨267, true, ((mkRat (211873) 500000))⟩,
    ⟨68, false, ((mkRat (376197) 1000000))⟩,
    ⟨146, true, ((mkRat (113209) 1000000))⟩,
    ⟨39, false, ((mkRat (629023) 1000000))⟩,
    ⟨69, true, ((mkRat (33201) 100000))⟩,
    ⟨169, true, ((mkRat (7621) 50000))⟩,
    ⟨239, true, ((mkRat (118489) 500000))⟩,
    ⟨47, true, ((mkRat (167939) 200000))⟩,
    ⟨48, true, ((mkRat (317287) 500000))⟩,
    ⟨49, true, ((mkRat (312029) 500000))⟩,
    ⟨134, true, ((mkRat (133761) 250000))⟩,
    ⟨147, true, ((mkRat (25253) 50000))⟩,
    ⟨149, true, ((mkRat (45813) 125000))⟩,
    ⟨234, true, ((mkRat (138809) 250000))⟩,
    ⟨238, true, ((mkRat (211489) 500000))⟩,
    ⟨247, true, ((mkRat (634101) 1000000))⟩,
    ⟨248, true, ((mkRat (594943) 1000000))⟩,
    ⟨348, true, ((mkRat (121289) 250000))⟩,
    ⟨368, true, ((mkRat (208141) 500000))⟩,
    ⟨678, true, ((mkRat (10381) 31250))⟩,
    ⟨17, true, ((mkRat (36687) 100000))⟩,
    ⟨18, true, ((mkRat (83813) 250000))⟩,
    ⟨19, true, ((mkRat (60377) 200000))⟩,
    ⟨27, true, ((mkRat (6137) 40000))⟩,
    ⟨28, true, ((mkRat (23359) 62500))⟩,
    ⟨39, true, ((mkRat (448507) 1000000))⟩,
    ⟨123, true, ((mkRat (281697) 1000000))⟩,
    ⟨347, true, ((mkRat (25401) 125000))⟩,
    ⟨124, true, ((mkRat (136871) 500000))⟩,
    ⟨467, true, ((mkRat (118227) 1000000))⟩,
    ⟨468, true, ((mkRat (30687) 200000))⟩,
    ⟨469, true, ((mkRat (50581) 500000))⟩,
    ⟨349, true, ((mkRat (44337) 200000))⟩,
    ⟨146, true, ((mkRat (113879) 1000000))⟩,
    ⟨489, true, ((mkRat (86347) 500000))⟩,
    ⟨689, true, ((mkRat (77) 625))⟩,
    ⟨127, true, ((mkRat (361589) 1000000))⟩,
    ⟨136, true, ((mkRat (332633) 1000000))⟩,
    ⟨167, true, ((mkRat (277577) 1000000))⟩,
    ⟨126, true, ((mkRat (14511) 62500))⟩,
    ⟨139, true, ((mkRat (348789) 1000000))⟩,
    ⟨67, true, ((mkRat (534277) 1000000))⟩,
    ⟨68, true, ((mkRat (291489) 1000000))⟩,
    ⟨268, true, ((mkRat (354871) 1000000))⟩,
    ⟨369, true, ((mkRat (50503) 250000))⟩,
    ⟨179, true, ((mkRat (44879) 200000))⟩,
    ⟨79, true, ((mkRat (341283) 1000000))⟩,
    ⟨279, true, ((mkRat (45961) 200000))⟩,
    ⟨189, true, ((mkRat (49289) 250000))⟩,
    ⟨89, true, ((mkRat (215489) 1000000))⟩,
    ⟨37, true, ((mkRat (90947) 500000))⟩,
    ⟨38, false, ((mkRat (236317) 250000))⟩,
    ⟨38, true, ((mkRat (189249) 250000))⟩,
    ⟨47, true, ((mkRat (843677) 1000000))⟩,
    ⟨48, true, ((mkRat (636097) 1000000))⟩,
    ⟨49, true, ((mkRat (124869) 200000))⟩,
    ⟨78, true, ((mkRat (162443) 250000))⟩,
    ⟨134, true, ((mkRat (67439) 125000))⟩,
    ⟨138, true, ((mkRat (127789) 200000))⟩,
    ⟨178, true, ((mkRat (514551) 1000000))⟩,
    ⟨247, true, ((mkRat (634973) 1000000))⟩,
    ⟨248, true, ((mkRat (300653) 500000))⟩,
    ⟨278, true, ((mkRat (83161) 200000))⟩,
    ⟨348, true, ((mkRat (487379) 1000000))⟩,
    ⟨368, true, ((mkRat (104553) 250000))⟩,
    ⟨467, true, ((mkRat (118601) 1000000))⟩,
    ⟨468, true, ((mkRat (154007) 1000000))⟩,
    ⟨469, true, ((mkRat (2031) 20000))⟩,
    ⟨679, true, ((mkRat (14543) 125000))⟩,
    ⟨689, true, ((mkRat (7751) 62500))⟩,
    ⟨26, true, ((mkRat (271637) 1000000))⟩,
    ⟨36, true, ((mkRat (305029) 500000))⟩,
    ⟨67, true, ((mkRat (268379) 500000))⟩,
    ⟨236, true, ((mkRat (373849) 1000000))⟩,
    ⟨267, true, ((mkRat (431707) 1000000))⟩,
    ⟨68, false, ((mkRat (375277) 1000000))⟩,
    ⟨146, true, ((mkRat (28627) 250000))⟩,
    ⟨39, false, ((mkRat (628201) 1000000))⟩,
    ⟨69, true, ((mkRat (333819) 1000000))⟩,
    ⟨169, true, ((mkRat (9597) 62500))⟩,
    ⟨489, true, ((mkRat (6961) 40000))⟩,
    ⟨239, true, ((mkRat (119403) 500000))⟩,
    ⟨47, true, ((mkRat (211633) 250000))⟩,
    ⟨48, true, ((mkRat (636669) 1000000))⟩,
    ⟨49, true, ((mkRat (313271) 500000))⟩,
    ⟨134, true, ((mkRat (540141) 1000000))⟩,
    ⟨147, true, ((mkRat (255343) 500000))⟩,
    ⟨149, true, ((mkRat (36961) 100000))⟩,
    ⟨234, true, ((mkRat (559849) 1000000))⟩,
    ⟨238, true, ((mkRat (212403) 500000))⟩,
    ⟨247, true, ((mkRat (160827) 250000))⟩,
    ⟨248, true, ((mkRat (300939) 500000))⟩,
    ⟨348, true, ((mkRat (48871) 100000))⟩,
    ⟨368, true, ((mkRat (104757) 250000))⟩,
    ⟨678, true, ((mkRat (4167) 12500))⟩,
    ⟨17, true, ((mkRat (11559) 31250))⟩,
    ⟨18, true, ((mkRat (168251) 500000))⟩,
    ⟨19, true, ((mkRat (75819) 250000))⟩,
    ⟨27, true, ((mkRat (154809) 1000000))⟩,
    ⟨39, true, ((mkRat (451267) 1000000))⟩,
    ⟨123, true, ((mkRat (142049) 500000))⟩,
    ⟨347, true, ((mkRat (1279) 6250))⟩,
    ⟨124, true, ((mkRat (276997) 1000000))⟩,
    ⟨468, true, ((mkRat (77159) 500000))⟩,
    ⟨469, true, ((mkRat (25439) 250000))⟩,
    ⟨349, true, ((mkRat (22313) 100000))⟩,
    ⟨146, true, ((mkRat (23011) 200000))⟩,
    ⟨467, true, ((mkRat (119393) 1000000))⟩,
    ⟨689, true, ((mkRat (62101) 500000))⟩,
    ⟨489, true, ((mkRat (17433) 100000))⟩,
    ⟨127, true, ((mkRat (367049) 1000000))⟩,
    ⟨136, true, ((mkRat (83787) 250000))⟩,
    ⟨167, true, ((mkRat (2797) 10000))⟩,
    ⟨126, true, ((mkRat (234831) 1000000))⟩,
    ⟨139, true, ((mkRat (352749) 1000000))⟩,
    ⟨67, true, ((mkRat (269989) 500000))⟩,
    ⟨167, true, ((mkRat (140527) 500000))⟩,
    ⟨68, true, ((mkRat (29247) 100000))⟩,
    ⟨268, true, ((mkRat (17957) 50000))⟩,
    ⟨369, true, ((mkRat (203289) 1000000))⟩,
    ⟨179, true, ((mkRat (225721) 1000000))⟩,
    ⟨79, true, ((mkRat (13687) 40000))⟩,
    ⟨279, true, ((mkRat (231759) 1000000))⟩,
    ⟨189, true, ((mkRat (19907) 100000))⟩,
    ⟨89, true, ((mkRat (215719) 1000000))⟩,
    ⟨37, true, ((mkRat (91663) 500000))⟩,
    ⟨38, false, ((mkRat (944287) 1000000))⟩,
    ⟨38, true, ((mkRat (379993) 500000))⟩,
    ⟨47, true, ((mkRat (53159) 62500))⟩,
    ⟨48, true, ((mkRat (637961) 1000000))⟩,
    ⟨49, true, ((mkRat (156687) 250000))⟩,
    ⟨78, true, ((mkRat (325447) 500000))⟩,
    ⟨134, true, ((mkRat (543203) 1000000))⟩,
    ⟨138, true, ((mkRat (644819) 1000000))⟩,
    ⟨178, true, ((mkRat (517791) 1000000))⟩,
    ⟨247, true, ((mkRat (6441) 10000))⟩,
    ⟨248, true, ((mkRat (303229) 500000))⟩,
    ⟨278, true, ((mkRat (417759) 1000000))⟩,
    ⟨348, true, ((mkRat (24523) 50000))⟩,
    ⟨368, true, ((mkRat (420491) 1000000))⟩,
    ⟨467, true, ((mkRat (119523) 1000000))⟩,
    ⟨468, true, ((mkRat (77389) 500000))⟩,
    ⟨469, true, ((mkRat (20411) 200000))⟩,
    ⟨679, true, ((mkRat (29107) 250000))⟩,
    ⟨689, true, ((mkRat (1951) 15625))⟩,
    ⟨26, true, ((mkRat (273587) 1000000))⟩,
    ⟨36, true, ((mkRat (611721) 1000000))⟩,
    ⟨67, true, ((mkRat (21633) 40000))⟩,
    ⟨236, true, ((mkRat (376929) 1000000))⟩,
    ⟨267, true, ((mkRat (437171) 1000000))⟩,
    ⟨146, true, ((mkRat (57743) 500000))⟩,
    ⟨39, false, ((mkRat (313767) 500000))⟩,
    ⟨69, true, ((mkRat (83847) 250000))⟩,
    ⟨169, true, ((mkRat (77189) 500000))⟩,
    ⟨489, true, ((mkRat (175341) 1000000))⟩,
    ⟨239, true, ((mkRat (239991) 1000000))⟩,
    ⟨47, true, ((mkRat (851521) 1000000))⟩,
    ⟨48, true, ((mkRat (638421) 1000000))⟩,
    ⟨49, true, ((mkRat (78577) 125000))⟩,
    ⟨134, true, ((mkRat (271817) 500000))⟩,
    ⟨147, true, ((mkRat (516063) 1000000))⟩,
    ⟨149, true, ((mkRat (371919) 1000000))⟩,
    ⟨234, true, ((mkRat (562929) 1000000))⟩,
    ⟨238, true, ((mkRat (425991) 1000000))⟩,
    ⟨247, true, ((mkRat (324847) 500000))⟩,
    ⟨248, true, ((mkRat (303459) 500000))⟩,
    ⟨348, true, ((mkRat (491471) 1000000))⟩,
    ⟨368, true, ((mkRat (421153) 1000000))⟩,
    ⟨678, true, ((mkRat (83573) 250000))⟩,
    ⟨18, true, ((mkRat (337513) 1000000))⟩,
    ⟨19, true, ((mkRat (761) 2500))⟩,
    ⟨27, true, ((mkRat (15587) 100000))⟩,
    ⟨28, true, ((mkRat (188511) 500000))⟩,
    ⟨39, true, ((mkRat (28341) 62500))⟩,
    ⟨123, true, ((mkRat (28571) 100000))⟩,
    ⟨347, true, ((mkRat (102893) 500000))⟩,
    ⟨124, true, ((mkRat (279877) 1000000))⟩,
    ⟨468, true, ((mkRat (155017) 1000000))⟩,
    ⟨469, true, ((mkRat (102231) 1000000))⟩,
    ⟨349, true, ((mkRat (224311) 1000000))⟩,
    ⟨146, true, ((mkRat (7247) 62500))⟩,
    ⟨467, true, ((mkRat (120453) 1000000))⟩,
    ⟨689, true, ((mkRat (25003) 200000))⟩,
    ⟨489, true, ((mkRat (175577) 1000000))⟩,
    ⟨127, true, ((mkRat (7423) 20000))⟩,
    ⟨136, true, ((mkRat (336923) 1000000))⟩,
    ⟨139, true, ((mkRat (44453) 125000))⟩,
    ⟨67, true, ((mkRat (136043) 250000))⟩,
    ⟨167, true, ((mkRat (284027) 1000000))⟩,
    ⟨68, true, ((mkRat (293237) 1000000))⟩,
    ⟨268, true, ((mkRat (181127) 500000))⟩,
    ⟨369, true, ((mkRat (204339) 1000000))⟩,
    ⟨79, true, ((mkRat (85717) 250000))⟩,
    ⟨279, true, ((mkRat (116559) 500000))⟩,
    ⟨189, true, ((mkRat (200477) 1000000))⟩,
    ⟨89, true, ((mkRat (43179) 200000))⟩,
    ⟨37, true, ((mkRat (23059) 125000))⟩,
    ⟨38, false, ((mkRat (5897) 6250))⟩,
    ⟨38, true, ((mkRat (762351) 1000000))⟩,
    ⟨48, true, ((mkRat (639427) 1000000))⟩,
    ⟨49, true, ((mkRat (78599) 125000))⟩,
    ⟨78, true, ((mkRat (651763) 1000000))⟩,
    ⟨134, true, ((mkRat (4367) 8000))⟩,
    ⟨138, true, ((mkRat (649101) 1000000))⟩,
    ⟨247, true, ((mkRat (10166) 15625))⟩,
    ⟨248, true, ((mkRat (610271) 1000000))⟩,
    ⟨278, true, ((mkRat (209559) 500000))⟩,
    ⟨348, true, ((mkRat (61611) 125000))⟩,
    ⟨368, true, ((mkRat (211177) 500000))⟩,
    ⟨468, true, ((mkRat (31077) 200000))⟩,
    ⟨469, true, ((mkRat (4099) 40000))⟩,
    ⟨679, true, ((mkRat (116493) 1000000))⟩,
    ⟨689, true, ((mkRat (25109) 200000))⟩,
    ⟨26, true, ((mkRat (275199) 1000000))⟩,
    ⟨36, true, ((mkRat (306511) 500000))⟩,
    ⟨236, true, ((mkRat (189507) 500000))⟩,
    ⟨267, true, ((mkRat (441167) 1000000))⟩,
    ⟨68, false, ((mkRat (187031) 500000))⟩,
    ⟨146, true, ((mkRat (116267) 1000000))⟩,
    ⟨467, true, ((mkRat (15073) 125000))⟩,
    ⟨39, false, ((mkRat (156753) 250000))⟩,
    ⟨69, true, ((mkRat (1052) 3125))⟩,
    ⟨489, true, ((mkRat (176339) 1000000))⟩,
    ⟨239, true, ((mkRat (30097) 125000))⟩,
    ⟨47, true, ((mkRat (855929) 1000000))⟩,
    ⟨48, true, ((mkRat (127959) 200000))⟩,
    ⟨49, true, ((mkRat (39393) 62500))⟩,
    ⟨134, true, ((mkRat (54619) 100000))⟩,
    ⟨147, true, ((mkRat (260439) 500000))⟩,
    ⟨234, true, ((mkRat (282507) 500000))⟩,
    ⟨238, true, ((mkRat (53347) 125000))⟩,
    ⟨247, true, ((mkRat (654751) 1000000))⟩,
    ⟨248, true, ((mkRat (610639) 1000000))⟩,
    ⟨348, true, ((mkRat (9873) 20000))⟩,
    ⟨368, true, ((mkRat (105721) 250000))⟩,
    ⟨678, true, ((mkRat (167519) 500000))⟩,
    ⟨18, true, ((mkRat (84577) 250000))⟩,
    ⟨27, true, ((mkRat (78379) 500000))⟩,
    ⟨39, true, ((mkRat (91039) 200000))⟩,
    ⟨347, true, ((mkRat (25839) 125000))⟩,
    ⟨124, true, ((mkRat (35299) 125000))⟩,
    ⟨468, true, ((mkRat (155567) 1000000))⟩,
    ⟨349, true, ((mkRat (225267) 1000000))⟩,
    ⟨146, true, ((mkRat (58333) 500000))⟩,
    ⟨467, true, ((mkRat (7581) 62500))⟩,
    ⟨16, false, ((mkRat (245067) 1000000))⟩,
    ⟨489, true, ((mkRat (4413) 25000))⟩,
    ⟨136, true, ((mkRat (338239) 1000000))⟩,
    ⟨24, false, ((mkRat (38397) 62500))⟩,
    ⟨67, true, ((mkRat (273749) 500000))⟩,
    ⟨68, true, ((mkRat (293843) 1000000))⟩,
    ⟨268, true, ((mkRat (364737) 1000000))⟩,
    ⟨79, true, ((mkRat (171707) 500000))⟩,
    ⟨279, true, ((mkRat (234081) 1000000))⟩,
    ⟨89, true, ((mkRat (216027) 1000000))⟩,
    ⟨13, false, ((mkRat (302153) 500000))⟩,
    ⟨38, true, ((mkRat (382111) 500000))⟩,
    ⟨47, true, ((mkRat (859967) 1000000))⟩,
    ⟨48, true, ((mkRat (640583) 1000000))⟩,
    ⟨78, true, ((mkRat (652441) 1000000))⟩,
    ⟨134, true, ((mkRat (109581) 200000))⟩,
    ⟨247, true, ((mkRat (655463) 1000000))⟩,
    ⟨248, true, ((mkRat (76663) 125000))⟩,
    ⟨278, true, ((mkRat (420081) 1000000))⟩,
    ⟨348, true, ((mkRat (494787) 1000000))⟩,
    ⟨478, true, ((mkRat (9063) 25000))⟩]
theorem ppmp_node_rmmmmpmmmStage0Records_eq : ppmp_node_rmmmmpmmmStage0Records = ppmp_node_rmmmmpmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmmmmpmmmStage0Area0_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area1_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area2_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area3_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area4_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area5_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area6_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area7_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area8_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area9_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area10_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area11_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area12_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area13_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area14_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area15_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area16_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (192,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area17_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (204,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area18_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (216,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area19_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (228,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area20_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (240,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area21_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (252,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area22_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (264,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area23_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (276,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area24_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (288,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area25_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (300,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area26_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (312,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area27_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (324,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area28_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (336,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area29_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (348,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area30_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (360,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area31_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (372,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area32_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (384,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area33_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (396,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area34_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (408,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area35_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (420,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area36_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (432,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area37_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (444,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area38_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (456,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area39_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (468,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area40_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (480,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area41_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (492,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area42_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (504,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area43_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (516,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area44_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (528,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area45_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (540,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area46_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (552,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area47_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (564,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area48_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (576,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area49_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (588,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area50_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (600,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area51_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (612,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area52_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (624,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area53_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (636,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area54_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (648,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area55_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (660,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area56_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (672,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area57_checked :
    ppmp_node_rmmmmpmmmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records (684,7) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Area_checked :
    ppmp_node_rmmmmpmmmStage0.area.check .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmmmmpmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 12), (576, 12), (588, 12), (600, 12), (612, 12), (624, 12), (636, 12), (648, 12), (660, 12), (672, 12), (684, 7)] ppmp_node_rmmmmpmmmStage0Records_eq (by decide +kernel) ppmp_node_rmmmmpmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmpmmmStage0Area0_checked, ppmp_node_rmmmmpmmmStage0Area1_checked, ppmp_node_rmmmmpmmmStage0Area2_checked, ppmp_node_rmmmmpmmmStage0Area3_checked, ppmp_node_rmmmmpmmmStage0Area4_checked, ppmp_node_rmmmmpmmmStage0Area5_checked, ppmp_node_rmmmmpmmmStage0Area6_checked, ppmp_node_rmmmmpmmmStage0Area7_checked, ppmp_node_rmmmmpmmmStage0Area8_checked, ppmp_node_rmmmmpmmmStage0Area9_checked, ppmp_node_rmmmmpmmmStage0Area10_checked, ppmp_node_rmmmmpmmmStage0Area11_checked, ppmp_node_rmmmmpmmmStage0Area12_checked, ppmp_node_rmmmmpmmmStage0Area13_checked, ppmp_node_rmmmmpmmmStage0Area14_checked, ppmp_node_rmmmmpmmmStage0Area15_checked, ppmp_node_rmmmmpmmmStage0Area16_checked, ppmp_node_rmmmmpmmmStage0Area17_checked, ppmp_node_rmmmmpmmmStage0Area18_checked, ppmp_node_rmmmmpmmmStage0Area19_checked, ppmp_node_rmmmmpmmmStage0Area20_checked, ppmp_node_rmmmmpmmmStage0Area21_checked, ppmp_node_rmmmmpmmmStage0Area22_checked, ppmp_node_rmmmmpmmmStage0Area23_checked, ppmp_node_rmmmmpmmmStage0Area24_checked, ppmp_node_rmmmmpmmmStage0Area25_checked, ppmp_node_rmmmmpmmmStage0Area26_checked, ppmp_node_rmmmmpmmmStage0Area27_checked, ppmp_node_rmmmmpmmmStage0Area28_checked, ppmp_node_rmmmmpmmmStage0Area29_checked, ppmp_node_rmmmmpmmmStage0Area30_checked, ppmp_node_rmmmmpmmmStage0Area31_checked, ppmp_node_rmmmmpmmmStage0Area32_checked, ppmp_node_rmmmmpmmmStage0Area33_checked, ppmp_node_rmmmmpmmmStage0Area34_checked, ppmp_node_rmmmmpmmmStage0Area35_checked, ppmp_node_rmmmmpmmmStage0Area36_checked, ppmp_node_rmmmmpmmmStage0Area37_checked, ppmp_node_rmmmmpmmmStage0Area38_checked, ppmp_node_rmmmmpmmmStage0Area39_checked, ppmp_node_rmmmmpmmmStage0Area40_checked, ppmp_node_rmmmmpmmmStage0Area41_checked, ppmp_node_rmmmmpmmmStage0Area42_checked, ppmp_node_rmmmmpmmmStage0Area43_checked, ppmp_node_rmmmmpmmmStage0Area44_checked, ppmp_node_rmmmmpmmmStage0Area45_checked, ppmp_node_rmmmmpmmmStage0Area46_checked, ppmp_node_rmmmmpmmmStage0Area47_checked, ppmp_node_rmmmmpmmmStage0Area48_checked, ppmp_node_rmmmmpmmmStage0Area49_checked, ppmp_node_rmmmmpmmmStage0Area50_checked, ppmp_node_rmmmmpmmmStage0Area51_checked, ppmp_node_rmmmmpmmmStage0Area52_checked, ppmp_node_rmmmmpmmmStage0Area53_checked, ppmp_node_rmmmmpmmmStage0Area54_checked, ppmp_node_rmmmmpmmmStage0Area55_checked, ppmp_node_rmmmmpmmmStage0Area56_checked, ppmp_node_rmmmmpmmmStage0Area57_checked]

theorem ppmp_node_rmmmmpmmmStage0Factors0_checked :
    (listSlice ppmp_node_rmmmmpmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Factors1_checked :
    (listSlice ppmp_node_rmmmmpmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Factors2_checked :
    (listSlice ppmp_node_rmmmmpmmmStage0.coordinate.factors (16,2)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Factors_checked : ppmp_node_rmmmmpmmmStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmpmmmStage0Factors0_checked, ppmp_node_rmmmmpmmmStage0Factors1_checked, ppmp_node_rmmmmpmmmStage0Factors2_checked]

def ppmp_node_rmmmmpmmmStage0CutData1 : List Cut := (ppmp_node_rmmmmpmmmStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rmmmmpmmmStage0CutBox1 : Box := [((mkRat (103051) 250000), (mkRat (302153) 500000)), ((mkRat (204531) 500000), (mkRat (38397) 62500)), ((mkRat (26363) 250000), (mkRat (227349) 1000000)), ((mkRat (103283) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (31551) 40000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (99247) 200000), (mkRat (814963) 1000000)), ((mkRat (16331) 20000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]
theorem ppmp_node_rmmmmpmmmStage0Cut1_checked : fastRefineBox (ppmp_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0CutData1 = some ppmp_node_rmmmmpmmmStage0CutBox1 := by
  decide +kernel

def ppmp_node_rmmmmpmmmStage0CutData2 : List Cut := (ppmp_node_rmmmmpmmmStage0.coordinate.updates.drop 5).take 5
def ppmp_node_rmmmmpmmmStage0CutBox2 : Box := [((mkRat (5189) 12500), (mkRat (302153) 500000)), ((mkRat (204531) 500000), (mkRat (38397) 62500)), ((mkRat (26363) 250000), (mkRat (227349) 1000000)), ((mkRat (103283) 1000000), (mkRat (106779) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (444959) 500000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (362459) 500000), (mkRat (814963) 1000000)), ((mkRat (16331) 20000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]
theorem ppmp_node_rmmmmpmmmStage0Cut2_checked : fastRefineBox (ppmp_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmmmStage0CutBox1 ppmp_node_rmmmmpmmmStage0CutData2 = some ppmp_node_rmmmmpmmmStage0CutBox2 := by
  decide +kernel

def ppmp_node_rmmmmpmmmStage0CutData3 : List Cut := (ppmp_node_rmmmmpmmmStage0.coordinate.updates.drop 10).take 5
def ppmp_node_rmmmmpmmmStage0CutBox3 : Box := [((mkRat (217739) 500000), (mkRat (302153) 500000)), ((mkRat (204531) 500000), (mkRat (8089) 15625)), ((mkRat (26363) 250000), (mkRat (227349) 1000000)), ((mkRat (30779) 200000), (mkRat (106779) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (460369) 500000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (362459) 500000), (mkRat (814963) 1000000)), ((mkRat (16331) 20000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]
theorem ppmp_node_rmmmmpmmmStage0Cut3_checked : fastRefineBox (ppmp_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmmmStage0CutBox2 ppmp_node_rmmmmpmmmStage0CutData3 = some ppmp_node_rmmmmpmmmStage0CutBox3 := by
  decide +kernel

def ppmp_node_rmmmmpmmmStage0CutData4 : List Cut := (ppmp_node_rmmmmpmmmStage0.coordinate.updates.drop 15).take 5
def ppmp_node_rmmmmpmmmStage0CutBox4 : Box := [((mkRat (217739) 500000), (mkRat (302153) 500000)), ((mkRat (204531) 500000), (mkRat (8089) 15625)), ((mkRat (26363) 250000), (mkRat (227349) 1000000)), ((mkRat (30779) 200000), (mkRat (201659) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (28953) 31250), 1), ((mkRat (28999) 100000), (mkRat (270467) 500000)), ((mkRat (767199) 1000000), (mkRat (814963) 1000000)), ((mkRat (865871) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]
theorem ppmp_node_rmmmmpmmmStage0Cut4_checked : fastRefineBox (ppmp_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmmmStage0CutBox3 ppmp_node_rmmmmpmmmStage0CutData4 = some ppmp_node_rmmmmpmmmStage0CutBox4 := by
  decide +kernel

def ppmp_node_rmmmmpmmmStage0CutData5 : List Cut := (ppmp_node_rmmmmpmmmStage0.coordinate.updates.drop 20).take 5
def ppmp_node_rmmmmpmmmStage0CutBox5 : Box := [((mkRat (217739) 500000), (mkRat (302153) 500000)), ((mkRat (204531) 500000), (mkRat (8089) 15625)), ((mkRat (26363) 250000), (mkRat (35363) 250000)), ((mkRat (30779) 200000), (mkRat (201659) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (494489) 500000), 1), ((mkRat (252467) 500000), (mkRat (270467) 500000)), ((mkRat (767199) 1000000), (mkRat (196611) 250000)), ((mkRat (57251) 62500), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]
theorem ppmp_node_rmmmmpmmmStage0Cut5_checked : fastRefineBox (ppmp_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmmmStage0CutBox4 ppmp_node_rmmmmpmmmStage0CutData5 = some ppmp_node_rmmmmpmmmStage0CutBox5 := by
  decide +kernel

def ppmp_node_rmmmmpmmmStage0CutData6 : List Cut := (ppmp_node_rmmmmpmmmStage0.coordinate.updates.drop 25).take 1
def ppmp_node_rmmmmpmmmStage0CutBox6 : Box := [((mkRat (217739) 500000), (mkRat (539657) 1000000)), ((mkRat (204531) 500000), (mkRat (8089) 15625)), ((mkRat (26363) 250000), (mkRat (35363) 250000)), ((mkRat (30779) 200000), (mkRat (201659) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (494489) 500000), 1), ((mkRat (252467) 500000), (mkRat (270467) 500000)), ((mkRat (767199) 1000000), (mkRat (196611) 250000)), ((mkRat (57251) 62500), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]
theorem ppmp_node_rmmmmpmmmStage0Cut6_checked : fastRefineBox (ppmp_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmmmStage0CutBox5 ppmp_node_rmmmmpmmmStage0CutData6 = some ppmp_node_rmmmmpmmmStage0CutBox6 := by
  decide +kernel

theorem ppmp_node_rmmmmpmmmStage0Cuts_checked :
    fastRefineBox (ppmp_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0.coordinate.updates = some ppmp_node_rmmmmpmmmStage0.coordinate.final := by
  let chunks := ppmp_node_rmmmmpmmmStage0CutData1 ++ (ppmp_node_rmmmmpmmmStage0CutData2 ++ (ppmp_node_rmmmmpmmmStage0CutData3 ++ (ppmp_node_rmmmmpmmmStage0CutData4 ++ (ppmp_node_rmmmmpmmmStage0CutData5 ++ (ppmp_node_rmmmmpmmmStage0CutData6)))))
  have hUpdates : chunks = ppmp_node_rmmmmpmmmStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmmmmpmmmStage0CutBox6 = ppmp_node_rmmmmpmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmmmStage0Input updates = some ppmp_node_rmmmmpmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmmmmpmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmmmmpmmmStage0Cut1_checked (fastRefineBox_compose ppmp_node_rmmmmpmmmStage0Cut2_checked (fastRefineBox_compose ppmp_node_rmmmmpmmmStage0Cut3_checked (fastRefineBox_compose ppmp_node_rmmmmpmmmStage0Cut4_checked (fastRefineBox_compose ppmp_node_rmmmmpmmmStage0Cut5_checked (ppmp_node_rmmmmpmmmStage0Cut6_checked)))))))

theorem ppmp_node_rmmmmpmmmStage0Coordinate_checked :
    ppmp_node_rmmmmpmmmStage0.coordinate.check .ppmp ppmp_node_rmmmmpmmmStage0Input ppmp_node_rmmmmpmmmStage0Facts3 ppmp_node_rmmmmpmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmmmmpmmmStage0Factors_checked ppmp_node_rmmmmpmmmStage0Cuts_checked

theorem ppmp_node_rmmmmpmmmStage0_checked : ppmp_node_rmmmmpmmmStage0.check .ppmp ppmp_node_rmmmmpmmmStage0Input (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmmmmpmmmStage0Signs_checked ppmp_node_rmmmmpmmmStage0Area_checked (ppmp_node_rmmmmpmmmStage0Records_eq ▸ ppmp_node_rmmmmpmmmStage0Coordinate_checked)

theorem ppmp_node_rmmmmpmmmEnd_checked : ppmp_node_rmmmmpmmmEnd.check .ppmp [((mkRat (103051) 250000), (mkRat (112543) 125000)), ((mkRat (204503) 500000), (mkRat (176383) 200000)), ((mkRat (105439) 1000000), (mkRat (227349) 1000000)), ((mkRat (103283) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (31551) 40000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (99247) 200000), (mkRat (814963) 1000000)), ((mkRat (687049) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))] (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  apply CoordinateLeaf.check_of_parts ppmp_node_rmmmmpmmmStage0_checked
  decide +kernel

def ppmp_node_rmmmmpmmm : Branch :=
  .coordinateEnd ppmp_node_rmmmmpmmmEnd

theorem ppmp_node_rmmmmpmmm_checked : ppmp_node_rmmmmpmmm.check .ppmp [((mkRat (103051) 250000), (mkRat (112543) 125000)), ((mkRat (204503) 500000), (mkRat (176383) 200000)), ((mkRat (105439) 1000000), (mkRat (227349) 1000000)), ((mkRat (103283) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (31551) 40000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (99247) 200000), (mkRat (814963) 1000000)), ((mkRat (687049) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))] (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  change ppmp_node_rmmmmpmmmEnd.check .ppmp [((mkRat (103051) 250000), (mkRat (112543) 125000)), ((mkRat (204503) 500000), (mkRat (176383) 200000)), ((mkRat (105439) 1000000), (mkRat (227349) 1000000)), ((mkRat (103283) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (31551) 40000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (99247) 200000), (mkRat (814963) 1000000)), ((mkRat (687049) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))] (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true
  rw [ppmp_node_rmmmmpmmmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
