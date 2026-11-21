module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmmmpmpm of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmmmmpmpmStage0 : Stage :=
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
    .support ⟨(2, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(6, 8, 9), [], 2, ((2, 6, 9), false)⟩ 0 2 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .capacity ⟨(1, 7, 8), [9], 6, ((1, 6, 8), false)⟩ true ((mkRat (343697944041) 500000000000)),
    .plucker ⟨1, 0, 6, 8, 9⟩ ((1, 6, 9), false)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (21074238653) 125000000000))),
    (.floor (0, 1, 3) false, ((mkRat (103051) 250000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (3251362101) 10000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (204503) 500000))),
    (.floor (0, 2, 7) true, ((mkRat (5930382497) 50000000000))),
    (.floor (0, 2, 8) true, ((mkRat (140503581647) 500000000000))),
    (.floor (0, 3, 4) true, ((mkRat (948735756037) 1000000000000))),
    (.floor (0, 3, 8) true, ((mkRat (501767976913) 1000000000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (25376983441) 125000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (40100498667) 200000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (176383) 200000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989109943763) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (20992094111) 40000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (189535495567) 200000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (97004896283) 100000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (744002518133) 1000000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (7688417971) 10000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (17121936247) 20000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (38208297043) 62500000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (131393503911) 200000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (307676834109) 500000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (450645175413) 1000000000000))),
    (.cap (1, 4, 9) false .box, ((mkRat (118873792921) 250000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (343697944041) 500000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (660499818327) 1000000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (581796661469) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (124343979) 195312500))),
    (.cap (4, 7, 8) true .box, ((mkRat (9869139) 19531250)))], #[⟨.relation (.fan (1, 4, 8) 6), [46, 14, 17], ⟨areaIndex (4, 6, 8), false, ((mkRat (132323) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [13, 2, 15, 1, 44], ⟨areaIndex (0, 1, 8), true, ((mkRat (214549) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 8⟩), [19, 1, 13, 5, 38], ⟨areaIndex (1, 2, 3), true, ((mkRat (74367) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 9, 23, 5, 49], ⟨areaIndex (0, 3, 7), true, ((mkRat (73339) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [19, 9, 24, 5, 38], ⟨areaIndex (2, 3, 4), true, ((mkRat (306691) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [24, 56, 27, 9, 38], ⟨areaIndex (3, 4, 7), true, ((mkRat (68143) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [24, 2, 15, 9, 40], ⟨areaIndex (1, 3, 4), true, ((mkRat (390649) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [24, 2, 15, 9, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (221201) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [25, 2, 16, 9, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (52009) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [57, 11, 20, 9, 35], ⟨areaIndex (3, 4, 6), true, ((mkRat (132387) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [58, 60, 30, 9, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (20939) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [58, 61, 31, 9, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (37353) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [57, 15, 63, 12, 44], ⟨areaIndex (2, 4, 8), true, ((mkRat (136261) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 8⟩), [63, 14, 62, 15, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (103647) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [63, 54, 15, 10, 40], ⟨areaIndex (1, 3, 8), true, ((mkRat (284773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 4, 9⟩), [65, 29, 22, 63, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (24279) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 8), [26, 2, 17, 9, 67, 11, 40], ⟨areaIndex (1, 3, 6), true, ((mkRat (94531) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 2 4 6), [6, 69, 20, 1, 11, 55, 44], ⟨areaIndex (0, 2, 6), true, ((mkRat (197109) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 4 8), [6, 17, 65, 3, 8, 14, 40], ⟨areaIndex (1, 2, 6), true, ((mkRat (30079) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [9, 17, 63, 3, 10, 14, 40], ⟨areaIndex (1, 3, 6), true, ((mkRat (22319) 100000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 8), [9, 21, 63, 7, 60, 18, 38], ⟨areaIndex (2, 4, 7), true, ((mkRat (22791) 62500))⟩⟩,
    ⟨.relation (.six 4 7 2 3 8 9), [19, 31, 29, 73, 22, 58, 52], ⟨areaIndex (2, 3, 9), true, ((mkRat (143547) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 32, 60, 28, 10, 31, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (138257) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [5, 68, 9, 22, 6, 29, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (204847) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 3 4), [55, 68, 59, 22, 12, 29, 49], ⟨areaIndex (1, 8, 9), true, ((mkRat (116157) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [64, 9, 41], ⟨areaIndex (0, 3, 9), true, ((mkRat (65861) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [29, 78, 76], ⟨areaIndex (0, 3, 8), true, ((mkRat (39197) 62500))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [20, 71, 14], ⟨areaIndex (1, 2, 4), true, ((mkRat (76579) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [62, 72, 14], ⟨areaIndex (1, 3, 4), true, ((mkRat (448577) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [66, 14, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (289647) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 8, 9)), [74, 22, 29], ⟨areaIndex (2, 3, 8), true, ((mkRat (329547) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [64, 29, 68], ⟨areaIndex (3, 4, 8), true, ((mkRat (42441) 125000))⟩⟩,
    ⟨.support (.relation (.supportPent (1, 3, 7, 9, 4) true)) ⟨areaIndex (1, 3, 4), areaIndex (1, 4, 9), areaIndex (1, 3, 9), (mkRat (1023) 1000)⟩, [81, 47], ⟨areaIndex (1, 3, 9), true, ((mkRat (60019) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 8, 9, true⟩, [35, 20, 11, 70, 76, 22, 68], ⟨areaIndex (6, 8, 9), true, ((mkRat (52857) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [38, 29, 76, 78, 60, 84], ⟨areaIndex (4, 8, 9), true, ((mkRat (58403) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 2, 3, false⟩, [42, 32, 76, 75, 5, 18, 83], ⟨areaIndex (2, 3, 9), true, ((mkRat (169403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 9, false⟩, [43, 20, 14, 71, 85, 88, 64], ⟨areaIndex (3, 6, 9), true, ((mkRat (33249) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 1, 2, false⟩, [44, 62, 14, 72, 55, 80], ⟨areaIndex (1, 2, 6), true, ((mkRat (62559) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [44, 62, 14, 72, 82, 84], ⟨areaIndex (4, 6, 8), true, ((mkRat (10643) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 2, false⟩, [46, 91, 17, 14, 0, 6, 8], ⟨areaIndex (0, 2, 6), true, ((mkRat (120703) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [46, 91, 17, 14, 1, 9, 79], ⟨areaIndex (0, 3, 6), true, ((mkRat (567287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 7, 8, true⟩, [46, 91, 17, 14, 48, 52], ⟨areaIndex (6, 7, 8), false, ((mkRat (507959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 3, true⟩, [50, 29, 22, 88, 5, 38], ⟨areaIndex (0, 3, 9), false, ((mkRat (7873) 12500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [50, 29, 22, 88, 6, 9, 60], ⟨areaIndex (0, 4, 9), true, ((mkRat (101001) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [52, 32, 87, 31, 9, 56, 79], ⟨areaIndex (0, 3, 9), true, ((mkRat (191363) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 4, false⟩, [52, 32, 87, 31, 45, 46], ⟨areaIndex (1, 4, 9), false, ((mkRat (58973) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [52, 32, 87, 31, 57, 18, 83], ⟨areaIndex (2, 3, 9), true, ((mkRat (35173) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 4, 8, 7, 3), false, ((mkRat (66) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 4, 8) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 3, 4) true), ((mkRat (948735756037) 1000000000000))⟩, ⟨.seed (.cap (0, 4, 7) false .box), ((mkRat (97004896283) 100000000000))⟩, ⟨.seed (.cost (0, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (3, 4, 7) false .box), ((mkRat (450628090727) 1000000000000))⟩⟩) ⟨areaIndex (0, 3, 4), areaIndex (0, 3, 7), areaIndex (0, 4, 7), (mkRat (1156) 625)⟩, [9, 37], ⟨areaIndex (0, 4, 7), true, ((mkRat (679543) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [20, 92, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (213703) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [29, 97, 76], ⟨areaIndex (0, 3, 8), true, ((mkRat (680573) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [20, 90, 14], ⟨areaIndex (1, 2, 4), true, ((mkRat (155559) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [29, 85, 77], ⟨areaIndex (1, 3, 8), true, ((mkRat (449233) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [91, 14, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (29243) 100000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [99, 22, 29], ⟨areaIndex (2, 3, 8), true, ((mkRat (72373) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [64, 29, 87], ⟨areaIndex (3, 4, 8), true, ((mkRat (179609) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [29, 89, 86], ⟨areaIndex (3, 6, 8), true, ((mkRat (364959) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [31, 87, 32], ⟨areaIndex (4, 7, 8), true, ((mkRat (151403) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 11, 101, 93, 36], ⟨areaIndex (0, 2, 6), true, ((mkRat (2031) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 8⟩), [106, 1, 104, 5, 38], ⟨areaIndex (1, 2, 3), true, ((mkRat (100741) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 9, 58, 5, 49], ⟨areaIndex (0, 3, 7), true, ((mkRat (152773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [106, 9, 107, 5, 38], ⟨areaIndex (2, 3, 4), true, ((mkRat (4969) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [64, 112, 28, 9, 95], ⟨areaIndex (3, 4, 7), true, ((mkRat (22041) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [107, 2, 105, 9, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (7393) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [113, 11, 20, 9, 35], ⟨areaIndex (3, 4, 6), true, ((mkRat (28393) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [114, 115, 109, 9, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (191079) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [114, 96, 31, 9, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (5711) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [113, 105, 117, 103, 44], ⟨areaIndex (2, 4, 8), true, ((mkRat (357921) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 8⟩), [117, 14, 116, 105, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (117289) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [118, 76, 29, 96, 95], ⟨areaIndex (4, 8, 9), true, ((mkRat (33501) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [5, 14, 113, 3, 101, 72, 36], ⟨areaIndex (1, 2, 6), true, ((mkRat (142563) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [9, 17, 117, 3, 102, 14, 40], ⟨areaIndex (1, 3, 6), true, ((mkRat (31429) 125000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 120, 9, 17, 2, 108, 44], ⟨areaIndex (0, 6, 8), true, ((mkRat (259557) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 32, 115, 28, 102, 31, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (2457) 8000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [113, 32, 119, 28, 106, 31, 51], ⟨areaIndex (2, 7, 9), true, ((mkRat (32643) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 121, 81, 76, 2, 29, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (15749) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [5, 121, 9, 22, 101, 29, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (26579) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [113, 34, 36], ⟨areaIndex (0, 2, 4), false, ((mkRat (792093) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 8)), [106, 34, 38], ⟨areaIndex (0, 2, 8), false, ((mkRat (157263) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [20, 110, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (3519) 8000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [114, 9, 39], ⟨areaIndex (0, 3, 7), true, ((mkRat (77507) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [29, 97, 128], ⟨areaIndex (0, 3, 8), true, ((mkRat (344179) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [125, 128, 32], ⟨areaIndex (0, 7, 8), true, ((mkRat (612757) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [20, 122, 14], ⟨areaIndex (1, 2, 4), true, ((mkRat (328563) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [116, 123, 14], ⟨areaIndex (1, 3, 4), true, ((mkRat (486397) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [120, 14, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (303289) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [126, 22, 32], ⟨areaIndex (2, 7, 8), true, ((mkRat (69843) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [118, 29, 121], ⟨areaIndex (3, 4, 8), true, ((mkRat (102439) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (1, 3, 7, 9, 4) true)) ⟨areaIndex (1, 3, 4), areaIndex (1, 4, 9), areaIndex (1, 3, 9), (mkRat (1023) 1000)⟩, [136, 98], ⟨areaIndex (1, 3, 9), true, ((mkRat (262081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [129, 20, 11, 110, 9, 113], ⟨areaIndex (3, 4, 6), true, ((mkRat (9879) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [129, 20, 11, 110, 133, 106, 139], ⟨areaIndex (3, 6, 8), true, ((mkRat (103887) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, false⟩, [36, 141, 11, 93, 5, 131], ⟨areaIndex (0, 2, 6), true, ((mkRat (130513) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [38, 29, 128, 97, 115, 139], ⟨areaIndex (4, 8, 9), true, ((mkRat (13837) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 2, 3, false⟩, [42, 32, 128, 125, 5, 18, 106], ⟨areaIndex (2, 3, 9), true, ((mkRat (37891) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [44, 141, 14, 123, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (93943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 1, 2, false⟩, [44, 141, 14, 123, 111, 135], ⟨areaIndex (1, 2, 6), true, ((mkRat (38567) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [44, 141, 14, 123, 137, 139], ⟨areaIndex (4, 6, 8), true, ((mkRat (5239) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [46, 148, 17, 14, 1, 9, 133], ⟨areaIndex (0, 3, 6), true, ((mkRat (289959) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 3, 4, true⟩, [46, 148, 17, 14, 44, 139], ⟨areaIndex (3, 4, 6), false, ((mkRat (301249) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [50, 29, 22, 145, 131, 9, 115], ⟨areaIndex (0, 4, 9), true, ((mkRat (133013) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [52, 32, 144, 31, 9, 132, 133], ⟨areaIndex (0, 3, 9), true, ((mkRat (399259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [52, 32, 144, 31, 113, 18, 106], ⟨areaIndex (2, 3, 9), true, ((mkRat (19853) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [20, 143, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (223513) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [29, 152, 128], ⟨areaIndex (0, 3, 8), true, ((mkRat (704891) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [148, 11, 124], ⟨areaIndex (0, 4, 8), true, ((mkRat (120883) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [20, 147, 14], ⟨areaIndex (1, 2, 4), true, ((mkRat (85067) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [141, 123, 14], ⟨areaIndex (1, 3, 4), true, ((mkRat (15703) 31250))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [29, 140, 127], ⟨areaIndex (1, 3, 8), true, ((mkRat (512571) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [148, 14, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (12679) 40000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [153, 22, 29], ⟨areaIndex (2, 3, 8), true, ((mkRat (38453) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [118, 29, 144], ⟨areaIndex (3, 4, 8), true, ((mkRat (207061) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [31, 144, 32], ⟨areaIndex (4, 7, 8), true, ((mkRat (32437) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 11, 154, 149, 36], ⟨areaIndex (0, 2, 6), true, ((mkRat (67709) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 100, 154, 132, 36], ⟨areaIndex (0, 2, 7), true, ((mkRat (133951) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [9, 134, 132, 156, 38], ⟨areaIndex (0, 4, 7), true, ((mkRat (692533) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 8⟩), [161, 1, 159, 5, 38], ⟨areaIndex (1, 2, 3), true, ((mkRat (217557) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [114, 1, 158, 132, 36], ⟨areaIndex (1, 3, 7), true, ((mkRat (76117) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [18, 9, 114, 5, 49], ⟨areaIndex (0, 3, 7), true, ((mkRat (158411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [161, 9, 162, 5, 38], ⟨areaIndex (2, 3, 4), true, ((mkRat (425599) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 6, 8⟩), [161, 149, 142, 5, 38], ⟨areaIndex (2, 3, 6), true, ((mkRat (276087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [118, 169, 28, 9, 95], ⟨areaIndex (3, 4, 7), true, ((mkRat (3721) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [162, 2, 160, 9, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (51637) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [170, 11, 20, 9, 129], ⟨areaIndex (3, 4, 6), true, ((mkRat (161361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [172, 173, 163, 9, 39], ⟨areaIndex (3, 4, 8), true, ((mkRat (10407) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [172, 151, 31, 9, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (193001) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [170, 160, 175, 157, 44], ⟨areaIndex (2, 4, 8), true, ((mkRat (8419) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 8⟩), [175, 14, 174, 160, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (68391) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 4⟩), [171, 14, 20, 123, 150], ⟨areaIndex (1, 2, 6), true, ((mkRat (40713) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [175, 128, 29, 173, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (5763) 40000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 7 8), [163, 1, 134, 158, 173, 168, 39], ⟨areaIndex (1, 3, 8), true, ((mkRat (107257) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 7 9), [31, 1, 125, 158, 151, 168, 39], ⟨areaIndex (1, 3, 9), true, ((mkRat (282109) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [9, 17, 175, 146, 155, 14, 40], ⟨areaIndex (1, 3, 6), true, ((mkRat (51853) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [166, 17, 163, 146, 134, 14, 40], ⟨areaIndex (1, 6, 7), true, ((mkRat (204117) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 8), [9, 138, 175, 165, 173, 18, 38], ⟨areaIndex (2, 4, 7), true, ((mkRat (229559) 500000))⟩⟩,
    ⟨.relation (.six 4 6 0 2 7 8), [165, 178, 138, 11, 134, 20, 130], ⟨areaIndex (4, 6, 7), true, ((mkRat (34269) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 32, 173, 28, 155, 31, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (316991) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [158, 32, 160, 28, 181, 31, 51], ⟨areaIndex (1, 7, 9), true, ((mkRat (198047) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [170, 32, 177, 28, 161, 31, 51], ⟨areaIndex (2, 7, 9), true, ((mkRat (89917) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 180, 158, 128, 2, 29, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (176809) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [5, 180, 9, 22, 154, 29, 49], ⟨areaIndex (0, 8, 9), true, ((mkRat (54203) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [170, 34, 36], ⟨areaIndex (0, 2, 4), false, ((mkRat (382007) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 8)), [161, 34, 38], ⟨areaIndex (0, 2, 8), false, ((mkRat (15273) 20000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [20, 164, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (114209) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [172, 9, 39], ⟨areaIndex (0, 3, 7), true, ((mkRat (2574) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [29, 152, 191], ⟨areaIndex (0, 3, 8), true, ((mkRat (709071) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [187, 191, 32], ⟨areaIndex (0, 7, 8), true, ((mkRat (626803) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [20, 179, 14], ⟨areaIndex (1, 2, 4), true, ((mkRat (87213) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [174, 183, 14], ⟨areaIndex (1, 3, 4), true, ((mkRat (256813) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [29, 182, 190], ⟨areaIndex (1, 3, 8), true, ((mkRat (275959) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [186, 14, 184], ⟨areaIndex (1, 4, 7), true, ((mkRat (434193) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [178, 14, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (161391) 500000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [188, 190, 32], ⟨areaIndex (1, 7, 8), true, ((mkRat (29241) 62500))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [189, 22, 32], ⟨areaIndex (2, 7, 8), true, ((mkRat (182917) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [176, 29, 180], ⟨areaIndex (3, 4, 8), true, ((mkRat (107519) 250000))⟩⟩,
    ⟨.relation (.anchorQuad true), [170], ⟨areaIndex (1, 2, 4), false, ((mkRat (574401) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad true), [198], ⟨areaIndex (2, 3, 4), false, ((mkRat (162787) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [192, 20, 11, 164, 9, 170], ⟨areaIndex (3, 4, 6), true, ((mkRat (167291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [192, 20, 11, 164, 196, 161, 205], ⟨areaIndex (3, 6, 8), true, ((mkRat (22009) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, false⟩, [36, 208, 11, 149, 5, 194], ⟨areaIndex (0, 2, 6), true, ((mkRat (69147) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [38, 29, 191, 152, 173, 205], ⟨areaIndex (4, 8, 9), true, ((mkRat (149067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 2, 3, false⟩, [42, 32, 191, 187, 5, 18, 161], ⟨areaIndex (2, 3, 9), true, ((mkRat (100473) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 4, 7, true⟩, [206, 20, 14, 179, 201, 185], ⟨areaIndex (4, 6, 7), true, ((mkRat (72317) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [44, 208, 14, 183, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (23763) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 1, 2, false⟩, [44, 208, 14, 183, 167, 198], ⟨areaIndex (1, 2, 6), true, ((mkRat (168467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [44, 208, 14, 183, 202, 205], ⟨areaIndex (4, 6, 8), true, ((mkRat (71537) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [46, 216, 17, 14, 1, 9, 196], ⟨areaIndex (0, 3, 6), true, ((mkRat (584193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 7, false⟩, [46, 216, 17, 14, 4, 166, 197], ⟨areaIndex (0, 6, 7), true, ((mkRat (463211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 3, false⟩, [46, 216, 17, 14, 167, 170, 161], ⟨areaIndex (2, 3, 6), true, ((mkRat (294949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 3, 4, true⟩, [46, 216, 17, 14, 44, 205], ⟨areaIndex (3, 4, 6), false, ((mkRat (59411) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [50, 29, 22, 212, 194, 9, 173], ⟨areaIndex (0, 4, 9), true, ((mkRat (139007) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [50, 29, 22, 212, 198, 199, 202], ⟨areaIndex (1, 4, 9), true, ((mkRat (71491) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [52, 32, 211, 31, 9, 195, 196], ⟨areaIndex (0, 3, 9), true, ((mkRat (204607) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [52, 32, 211, 31, 199, 168, 200], ⟨areaIndex (1, 3, 9), true, ((mkRat (292309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [52, 32, 211, 31, 170, 18, 161], ⟨areaIndex (2, 3, 9), true, ((mkRat (20787) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [20, 210, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (115647) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [29, 223, 191], ⟨areaIndex (0, 3, 8), true, ((mkRat (359513) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [213, 11, 218], ⟨areaIndex (0, 4, 7), true, ((mkRat (140169) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [20, 215, 14], ⟨areaIndex (1, 2, 4), true, ((mkRat (354467) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [208, 183, 14], ⟨areaIndex (1, 3, 4), true, ((mkRat (129889) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [29, 224, 190], ⟨areaIndex (1, 3, 8), true, ((mkRat (281059) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [216, 14, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (164537) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [225, 22, 29], ⟨areaIndex (2, 3, 8), true, ((mkRat (39387) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [176, 29, 211], ⟨areaIndex (3, 4, 8), true, ((mkRat (108767) 250000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [31, 211, 32], ⟨areaIndex (4, 7, 8), true, ((mkRat (335067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [223, 2, 221, 1, 36], ⟨areaIndex (0, 1, 9), true, ((mkRat (67549) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 11, 226, 217, 36], ⟨areaIndex (0, 2, 6), true, ((mkRat (7049) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 228, 226, 195, 36], ⟨areaIndex (0, 2, 7), true, ((mkRat (7147) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [9, 197, 195, 173, 38], ⟨areaIndex (0, 4, 7), true, ((mkRat (44829) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [231, 2, 232, 1, 44], ⟨areaIndex (0, 1, 8), true, ((mkRat (57209) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 8⟩), [233, 1, 231, 5, 38], ⟨areaIndex (1, 2, 3), true, ((mkRat (226481) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [172, 1, 230, 195, 36], ⟨areaIndex (1, 3, 7), true, ((mkRat (82033) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [233, 9, 234, 5, 38], ⟨areaIndex (2, 3, 4), true, ((mkRat (87401) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [176, 195, 28, 9, 95], ⟨areaIndex (3, 4, 7), true, ((mkRat (95283) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [234, 2, 232, 9, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (67101) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [243, 11, 20, 9, 192], ⟨areaIndex (3, 4, 6), true, ((mkRat (4217) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [244, 221, 31, 9, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (50047) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [243, 232, 234, 229, 44], ⟨areaIndex (2, 4, 8), true, ((mkRat (113409) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 8⟩), [234, 14, 246, 232, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (146079) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 4⟩), [219, 14, 20, 183, 220], ⟨areaIndex (1, 2, 6), true, ((mkRat (173509) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [234, 191, 29, 245, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (30443) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [9, 17, 234, 214, 227, 14, 40], ⟨areaIndex (1, 3, 6), true, ((mkRat (66013) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [239, 17, 235, 214, 197, 14, 40], ⟨areaIndex (1, 6, 7), true, ((mkRat (42163) 200000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [9, 203, 244, 240, 195, 232, 39], ⟨areaIndex (1, 3, 8), true, ((mkRat (284827) 500000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [9, 188, 244, 236, 195, 222, 39], ⟨areaIndex (1, 3, 9), true, ((mkRat (307479) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 8), [9, 204, 234, 238, 245, 18, 38], ⟨areaIndex (2, 4, 7), true, ((mkRat (7571) 15625))⟩⟩,
    ⟨.relation (.six 4 6 0 2 7 8), [238, 249, 204, 11, 197, 20, 193], ⟨areaIndex (4, 6, 7), true, ((mkRat (148229) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 249, 9, 17, 2, 209, 44], ⟨areaIndex (0, 6, 8), true, ((mkRat (288269) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 32, 245, 28, 227, 31, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (322041) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [230, 32, 232, 28, 254, 31, 51], ⟨areaIndex (1, 7, 9), true, ((mkRat (207181) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [243, 32, 248, 28, 233, 31, 51], ⟨areaIndex (2, 7, 9), true, ((mkRat (4691) 25000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 251, 230, 191, 2, 29, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (11629) 62500))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [5, 251, 9, 22, 226, 29, 207], ⟨areaIndex (0, 8, 9), true, ((mkRat (223311) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [243, 34, 36], ⟨areaIndex (0, 2, 4), false, ((mkRat (23519) 31250))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [20, 237, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (11699) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [244, 9, 39], ⟨areaIndex (0, 3, 7), true, ((mkRat (42313) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [29, 223, 263], ⟨areaIndex (0, 3, 8), true, ((mkRat (29021) 40000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [259, 263, 32], ⟨areaIndex (0, 7, 8), true, ((mkRat (39897) 62500))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [20, 250, 14], ⟨areaIndex (1, 2, 4), true, ((mkRat (359509) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [246, 252, 14], ⟨areaIndex (1, 3, 4), true, ((mkRat (131433) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [29, 255, 262], ⟨areaIndex (1, 3, 8), true, ((mkRat (586543) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [257, 14, 253], ⟨areaIndex (1, 4, 7), true, ((mkRat (113011) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [249, 14, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (332079) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [260, 262, 32], ⟨areaIndex (1, 7, 8), true, ((mkRat (97249) 200000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [261, 22, 32], ⟨areaIndex (2, 7, 8), true, ((mkRat (9341) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [247, 29, 251], ⟨areaIndex (3, 4, 8), true, ((mkRat (445403) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad true), [243], ⟨areaIndex (1, 2, 4), false, ((mkRat (112599) 200000))⟩⟩,
    ⟨.relation (.anchorQuad true), [269], ⟨areaIndex (2, 3, 4), false, ((mkRat (640491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [264, 20, 11, 237, 9, 243], ⟨areaIndex (3, 4, 6), true, ((mkRat (42809) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [264, 20, 11, 237, 267, 233, 276], ⟨areaIndex (3, 6, 8), true, ((mkRat (454159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [264, 20, 11, 237, 223, 225, 247], ⟨areaIndex (3, 6, 9), true, ((mkRat (113483) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, false⟩, [36, 279, 11, 217, 5, 265], ⟨areaIndex (0, 2, 6), true, ((mkRat (285133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [38, 29, 263, 223, 245, 276], ⟨areaIndex (4, 8, 9), true, ((mkRat (78817) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [38, 29, 263, 223, 258, 280], ⟨areaIndex (6, 8, 9), true, ((mkRat (135307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 4, 7, true⟩, [277, 20, 14, 250, 272, 256], ⟨areaIndex (4, 6, 7), true, ((mkRat (154713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [44, 279, 14, 252, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (9573) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 1, 2, false⟩, [44, 279, 14, 252, 241, 269], ⟨areaIndex (1, 2, 6), true, ((mkRat (44139) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [44, 279, 14, 252, 273, 276], ⟨areaIndex (4, 6, 8), true, ((mkRat (74803) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [46, 288, 17, 14, 1, 9, 267], ⟨areaIndex (0, 3, 6), true, ((mkRat (146897) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 7, false⟩, [46, 288, 17, 14, 4, 239, 268], ⟨areaIndex (0, 6, 7), true, ((mkRat (235349) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 3, false⟩, [46, 288, 17, 14, 241, 243, 233], ⟨areaIndex (2, 3, 6), true, ((mkRat (304471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 3, 4, true⟩, [46, 288, 17, 14, 44, 276], ⟨areaIndex (3, 4, 6), false, ((mkRat (73473) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [50, 29, 22, 225, 265, 9, 245], ⟨areaIndex (0, 4, 9), true, ((mkRat (56941) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [50, 29, 22, 225, 269, 270, 273], ⟨areaIndex (1, 4, 9), true, ((mkRat (367419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [52, 32, 283, 31, 9, 266, 267], ⟨areaIndex (0, 3, 9), true, ((mkRat (51887) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [52, 32, 283, 31, 270, 242, 271], ⟨areaIndex (1, 3, 9), true, ((mkRat (154193) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [52, 32, 283, 31, 243, 18, 233], ⟨areaIndex (2, 3, 9), true, ((mkRat (26461) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [20, 282, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (471133) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [29, 295, 263], ⟨areaIndex (0, 3, 8), true, ((mkRat (731407) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [285, 11, 290], ⟨areaIndex (0, 4, 7), true, ((mkRat (718411) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [20, 287, 14], ⟨areaIndex (1, 2, 4), true, ((mkRat (90639) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [279, 252, 14], ⟨areaIndex (1, 3, 4), true, ((mkRat (16509) 31250))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [29, 296, 262], ⟨areaIndex (1, 3, 8), true, ((mkRat (11749) 20000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [285, 14, 253], ⟨areaIndex (1, 4, 7), true, ((mkRat (14329) 31250))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [288, 14, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (167803) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [297, 22, 29], ⟨areaIndex (2, 3, 8), true, ((mkRat (49711) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [247, 29, 283], ⟨areaIndex (3, 4, 8), true, ((mkRat (225411) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [29, 281, 284], ⟨areaIndex (3, 6, 8), true, ((mkRat (455273) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [31, 283, 32], ⟨areaIndex (4, 7, 8), true, ((mkRat (171817) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [295, 2, 293, 1, 36], ⟨areaIndex (0, 1, 9), true, ((mkRat (138163) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 11, 298, 289, 36], ⟨areaIndex (0, 2, 6), true, ((mkRat (18039) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 300, 298, 266, 36], ⟨areaIndex (0, 2, 7), true, ((mkRat (29633) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [9, 268, 266, 245, 38], ⟨areaIndex (0, 4, 7), true, ((mkRat (91867) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [303, 2, 305, 1, 44], ⟨areaIndex (0, 1, 8), true, ((mkRat (293729) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [243, 1, 302, 5, 36], ⟨areaIndex (1, 2, 3), true, ((mkRat (23179) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [306, 9, 307, 5, 38], ⟨areaIndex (2, 3, 4), true, ((mkRat (442373) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [247, 266, 28, 9, 95], ⟨areaIndex (3, 4, 7), true, ((mkRat (96941) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [307, 2, 305, 9, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (548471) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [316, 11, 20, 9, 264], ⟨areaIndex (3, 4, 6), true, ((mkRat (171899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [317, 293, 31, 9, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (204763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [316, 305, 307, 301, 44], ⟨areaIndex (2, 4, 8), true, ((mkRat (237387) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 6, 7⟩), [256, 14, 20, 304, 277], ⟨areaIndex (4, 6, 7), true, ((mkRat (19473) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 8⟩), [307, 14, 319, 305, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (151631) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 4⟩), [291, 14, 20, 252, 292], ⟨areaIndex (1, 2, 6), true, ((mkRat (2811) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [307, 263, 29, 318, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (32011) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 7), [301, 266, 256, 1, 304, 5, 36], ⟨areaIndex (1, 2, 7), true, ((mkRat (307081) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [9, 17, 307, 286, 299, 14, 40], ⟨areaIndex (1, 3, 6), true, ((mkRat (268023) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [313, 17, 309, 286, 268, 14, 40], ⟨areaIndex (1, 6, 7), true, ((mkRat (1727) 8000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [9, 274, 317, 314, 266, 305, 39], ⟨areaIndex (1, 3, 8), true, ((mkRat (74103) 125000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [9, 260, 317, 310, 266, 294, 39], ⟨areaIndex (1, 3, 9), true, ((mkRat (80491) 250000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 8), [9, 275, 307, 312, 318, 18, 38], ⟨areaIndex (2, 4, 7), true, ((mkRat (99673) 200000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 323, 9, 17, 2, 308, 44], ⟨areaIndex (0, 6, 8), true, ((mkRat (293889) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 32, 318, 28, 299, 31, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (325553) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [302, 32, 305, 28, 329, 31, 51], ⟨areaIndex (1, 7, 9), true, ((mkRat (53199) 250000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [316, 32, 321, 28, 306, 31, 51], ⟨areaIndex (2, 7, 9), true, ((mkRat (192069) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 325, 302, 263, 2, 29, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (194717) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [5, 325, 9, 22, 298, 29, 278], ⟨areaIndex (0, 8, 9), true, ((mkRat (114703) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [316, 34, 36], ⟨areaIndex (0, 2, 4), false, ((mkRat (18681) 25000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [20, 311, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (7416) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [317, 9, 39], ⟨areaIndex (0, 3, 7), true, ((mkRat (21571) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [29, 295, 337], ⟨areaIndex (0, 3, 8), true, ((mkRat (368751) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [29, 38, 337], ⟨areaIndex (0, 3, 9), false, ((mkRat (78159) 125000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [333, 337, 32], ⟨areaIndex (0, 7, 8), true, ((mkRat (647959) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [20, 324, 14], ⟨areaIndex (1, 2, 4), true, ((mkRat (22869) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [319, 327, 14], ⟨areaIndex (1, 3, 4), true, ((mkRat (266461) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [29, 330, 336], ⟨areaIndex (1, 3, 8), true, ((mkRat (609681) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [322, 14, 328], ⟨areaIndex (1, 4, 7), true, ((mkRat (464659) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [323, 14, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (337631) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [334, 336, 32], ⟨areaIndex (1, 7, 8), true, ((mkRat (500513) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [335, 22, 32], ⟨areaIndex (2, 7, 8), true, ((mkRat (378069) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [320, 29, 325], ⟨areaIndex (3, 4, 8), true, ((mkRat (228909) 500000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [31, 325, 32], ⟨areaIndex (4, 7, 8), true, ((mkRat (69211) 200000))⟩⟩,
    ⟨.relation (.anchorQuad true), [316], ⟨areaIndex (1, 2, 4), false, ((mkRat (557627) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad true), [344], ⟨areaIndex (2, 3, 4), false, ((mkRat (39631) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [338, 20, 11, 311, 9, 316], ⟨areaIndex (3, 4, 6), true, ((mkRat (86567) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [338, 20, 11, 311, 341, 306, 351], ⟨areaIndex (3, 6, 8), true, ((mkRat (92641) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [338, 20, 11, 311, 295, 297, 320], ⟨areaIndex (3, 6, 9), true, ((mkRat (115901) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, false⟩, [36, 355, 11, 289, 5, 339], ⟨areaIndex (0, 2, 6), true, ((mkRat (145349) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [38, 29, 337, 295, 318, 351], ⟨areaIndex (4, 8, 9), true, ((mkRat (20581) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [38, 29, 337, 295, 332, 356], ⟨areaIndex (6, 8, 9), true, ((mkRat (140969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 4, 7, true⟩, [353, 20, 14, 324, 347, 331], ⟨areaIndex (4, 6, 7), true, ((mkRat (160611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [44, 355, 14, 327, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (24073) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 1, 2, false⟩, [44, 355, 14, 327, 315, 344], ⟨areaIndex (1, 2, 6), true, ((mkRat (182089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [44, 355, 14, 327, 348, 351], ⟨areaIndex (4, 6, 8), true, ((mkRat (76893) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [46, 364, 17, 14, 1, 9, 341], ⟨areaIndex (0, 3, 6), true, ((mkRat (29503) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 7, false⟩, [46, 364, 17, 14, 326, 331, 350], ⟨areaIndex (2, 6, 7), true, ((mkRat (180603) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 4, 7, false⟩, [46, 364, 17, 14, 45, 352], ⟨areaIndex (4, 6, 7), false, ((mkRat (72489) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [50, 29, 22, 297, 339, 9, 318], ⟨areaIndex (0, 4, 9), true, ((mkRat (577279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [50, 29, 22, 297, 344, 345, 348], ⟨areaIndex (1, 4, 9), true, ((mkRat (373367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [52, 32, 359, 31, 9, 340, 341], ⟨areaIndex (0, 3, 9), true, ((mkRat (104849) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 3, false⟩, [52, 32, 359, 31, 316, 18, 306], ⟨areaIndex (2, 3, 9), true, ((mkRat (213379) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [20, 358, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (238349) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [29, 370, 337], ⟨areaIndex (0, 3, 8), true, ((mkRat (370901) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [20, 363, 14], ⟨areaIndex (1, 2, 4), true, ((mkRat (368089) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [355, 327, 14], ⟨areaIndex (1, 3, 4), true, ((mkRat (534157) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [361, 14, 328], ⟨areaIndex (1, 4, 7), true, ((mkRat (234743) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [364, 14, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (169893) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [371, 22, 29], ⟨areaIndex (2, 3, 8), true, ((mkRat (399379) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [320, 29, 359], ⟨areaIndex (3, 4, 8), true, ((mkRat (462411) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [29, 357, 360], ⟨areaIndex (3, 6, 8), true, ((mkRat (465771) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [31, 359, 32], ⟨areaIndex (4, 7, 8), true, ((mkRat (43831) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [370, 2, 368, 1, 36], ⟨areaIndex (0, 1, 9), true, ((mkRat (280009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 11, 372, 365, 36], ⟨areaIndex (0, 2, 6), true, ((mkRat (293121) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 313, 372, 340, 36], ⟨areaIndex (0, 2, 7), true, ((mkRat (15227) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [9, 343, 340, 318, 38], ⟨areaIndex (0, 4, 7), true, ((mkRat (187139) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [9, 333, 340, 368, 39], ⟨areaIndex (0, 3, 9), true, ((mkRat (84219) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [346, 2, 377, 1, 44], ⟨areaIndex (0, 1, 8), true, ((mkRat (299499) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [316, 1, 375, 5, 36], ⟨areaIndex (1, 2, 3), true, ((mkRat (234579) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [378, 9, 379, 5, 38], ⟨areaIndex (2, 3, 4), true, ((mkRat (445203) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [320, 340, 28, 9, 342], ⟨areaIndex (3, 4, 7), true, ((mkRat (98811) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [379, 2, 377, 9, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (139037) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [389, 11, 20, 9, 338], ⟨areaIndex (3, 4, 6), true, ((mkRat (86743) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [390, 368, 31, 9, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (104281) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [389, 377, 379, 374, 44], ⟨areaIndex (2, 4, 8), true, ((mkRat (244671) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 6, 7⟩), [331, 14, 20, 376, 353], ⟨areaIndex (4, 6, 7), true, ((mkRat (20177) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 8⟩), [379, 14, 392, 377, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (77593) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 7⟩), [20, 328, 366, 14, 367], ⟨areaIndex (1, 2, 6), true, ((mkRat (185091) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [379, 337, 29, 391, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (83257) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 7), [374, 340, 331, 1, 376, 5, 36], ⟨areaIndex (1, 2, 7), true, ((mkRat (79013) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [9, 17, 379, 362, 373, 14, 40], ⟨areaIndex (1, 3, 6), true, ((mkRat (271163) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [385, 17, 381, 362, 343, 14, 40], ⟨areaIndex (1, 6, 7), true, ((mkRat (109973) 500000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [9, 349, 390, 387, 340, 377, 39], ⟨areaIndex (1, 3, 8), true, ((mkRat (610977) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [9, 334, 390, 382, 340, 369, 39], ⟨areaIndex (1, 3, 9), true, ((mkRat (66317) 200000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 8), [9, 350, 379, 384, 391, 18, 38], ⟨areaIndex (2, 4, 7), true, ((mkRat (507367) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 396, 9, 17, 2, 380, 44], ⟨areaIndex (0, 6, 8), true, ((mkRat (59521) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 32, 391, 28, 373, 31, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (328193) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [375, 32, 377, 28, 402, 31, 51], ⟨areaIndex (1, 7, 9), true, ((mkRat (43383) 200000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [389, 32, 394, 28, 378, 31, 51], ⟨areaIndex (2, 7, 9), true, ((mkRat (97429) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 398, 375, 337, 2, 29, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (8081) 40000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [5, 398, 9, 22, 372, 29, 354], ⟨areaIndex (0, 8, 9), true, ((mkRat (233483) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [389, 34, 36], ⟨areaIndex (0, 2, 4), false, ((mkRat (74441) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [20, 383, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (479121) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [390, 9, 39], ⟨areaIndex (0, 3, 7), true, ((mkRat (44077) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [29, 386, 410], ⟨areaIndex (0, 3, 8), true, ((mkRat (373789) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [29, 38, 410], ⟨areaIndex (0, 3, 9), false, ((mkRat (124239) 200000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [406, 410, 32], ⟨areaIndex (0, 7, 8), true, ((mkRat (163669) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [20, 397, 14], ⟨areaIndex (1, 2, 4), true, ((mkRat (371091) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [392, 400, 14], ⟨areaIndex (1, 3, 4), true, ((mkRat (537649) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [29, 403, 409], ⟨areaIndex (1, 3, 8), true, ((mkRat (62661) 100000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [395, 14, 401], ⟨areaIndex (1, 4, 7), true, ((mkRat (237181) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [396, 14, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (170593) 500000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [408, 22, 32], ⟨areaIndex (2, 7, 8), true, ((mkRat (190429) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [393, 29, 398], ⟨areaIndex (3, 4, 8), true, ((mkRat (117019) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [31, 398, 32], ⟨areaIndex (4, 7, 8), true, ((mkRat (176257) 500000))⟩⟩,
    ⟨.relation (.anchorQuad true), [389], ⟨areaIndex (1, 2, 4), false, ((mkRat (554797) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad true), [417], ⟨areaIndex (2, 3, 4), false, ((mkRat (628909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [411, 20, 11, 383, 9, 389], ⟨areaIndex (3, 4, 6), true, ((mkRat (87073) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [411, 20, 11, 383, 414, 378, 423], ⟨areaIndex (3, 6, 8), true, ((mkRat (46993) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [411, 20, 11, 383, 386, 371, 393], ⟨areaIndex (3, 6, 9), true, ((mkRat (47143) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 7, 8, false⟩, [411, 20, 11, 383, 416, 422, 424], ⟨areaIndex (6, 7, 8), true, ((mkRat (98451) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 7, 9, false⟩, [411, 20, 11, 383, 406, 408, 31], ⟨areaIndex (6, 7, 9), true, ((mkRat (33777) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, false⟩, [36, 427, 11, 365, 5, 412], ⟨areaIndex (0, 2, 6), true, ((mkRat (147283) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [38, 29, 410, 386, 391, 423], ⟨areaIndex (4, 8, 9), true, ((mkRat (169899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [38, 29, 410, 386, 405, 428], ⟨areaIndex (6, 8, 9), true, ((mkRat (144983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 4, 7, true⟩, [425, 20, 14, 397, 420, 404], ⟨areaIndex (4, 6, 7), true, ((mkRat (82283) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [44, 427, 14, 400, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (96737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 1, 2, false⟩, [44, 427, 14, 400, 388, 417], ⟨areaIndex (1, 2, 6), true, ((mkRat (93187) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [44, 427, 14, 400, 421, 423], ⟨areaIndex (4, 6, 8), true, ((mkRat (1567) 10000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [46, 438, 17, 14, 1, 9, 414], ⟨areaIndex (0, 3, 6), true, ((mkRat (592139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 3, false⟩, [46, 438, 17, 14, 388, 389, 378], ⟨areaIndex (2, 3, 6), true, ((mkRat (62411) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 7, false⟩, [46, 438, 17, 14, 399, 404, 422], ⟨areaIndex (2, 6, 7), true, ((mkRat (368907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 4, 7, false⟩, [46, 438, 17, 14, 45, 424], ⟨areaIndex (4, 6, 7), false, ((mkRat (18039) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [50, 29, 22, 371, 412, 9, 391], ⟨areaIndex (0, 4, 9), true, ((mkRat (582439) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [50, 29, 22, 371, 417, 418, 421], ⟨areaIndex (1, 4, 9), true, ((mkRat (37737) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [52, 32, 433, 31, 9, 413, 414], ⟨areaIndex (0, 3, 9), true, ((mkRat (211807) 500000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 2, 3, false⟩, [94, 32, 434, 431, 440, 18, 378], ⟨areaIndex (2, 3, 9), true, ((mkRat (214597) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [20, 432, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (240283) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [29, 445, 410], ⟨areaIndex (0, 3, 8), true, ((mkRat (750097) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [20, 437, 14], ⟨areaIndex (1, 2, 4), true, ((mkRat (186187) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [427, 400, 14], ⟨areaIndex (1, 3, 4), true, ((mkRat (538309) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [435, 14, 401], ⟨areaIndex (1, 4, 7), true, ((mkRat (59689) 125000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [438, 14, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (3427) 10000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [446, 22, 29], ⟨areaIndex (2, 3, 8), true, ((mkRat (400597) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [393, 29, 433], ⟨areaIndex (3, 4, 8), true, ((mkRat (471461) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [29, 429, 434], ⟨areaIndex (3, 6, 8), true, ((mkRat (236849) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [31, 433, 32], ⟨areaIndex (4, 7, 8), true, ((mkRat (355899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 11, 447, 439, 36], ⟨areaIndex (0, 2, 6), true, ((mkRat (296439) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 385, 447, 413, 36], ⟨areaIndex (0, 2, 7), true, ((mkRat (78021) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [9, 416, 413, 391, 38], ⟨areaIndex (0, 4, 7), true, ((mkRat (379437) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [9, 406, 413, 443, 39], ⟨areaIndex (0, 3, 9), true, ((mkRat (426841) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 9⟩), [403, 2, 444, 1, 44], ⟨areaIndex (0, 1, 9), true, ((mkRat (283713) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [389, 1, 450, 5, 36], ⟨areaIndex (1, 2, 3), true, ((mkRat (59037) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [453, 9, 454, 5, 38], ⟨areaIndex (2, 3, 4), true, ((mkRat (447311) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [393, 413, 28, 9, 415], ⟨areaIndex (3, 4, 7), true, ((mkRat (20123) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [454, 2, 452, 9, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (561637) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [463, 11, 20, 9, 411], ⟨areaIndex (3, 4, 6), true, ((mkRat (174409) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [464, 443, 31, 9, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (211779) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [463, 452, 454, 449, 44], ⟨areaIndex (2, 4, 8), true, ((mkRat (250281) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 6, 7⟩), [404, 14, 20, 451, 425], ⟨areaIndex (4, 6, 7), true, ((mkRat (82547) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 8⟩), [454, 14, 466, 452, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (78859) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 7⟩), [20, 401, 441, 14, 442], ⟨areaIndex (1, 2, 6), true, ((mkRat (189739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [454, 410, 29, 465, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (171271) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 7), [449, 413, 404, 1, 451, 5, 36], ⟨areaIndex (1, 2, 7), true, ((mkRat (161357) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [9, 17, 454, 436, 448, 14, 40], ⟨areaIndex (1, 3, 6), true, ((mkRat (273653) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [459, 17, 456, 436, 416, 14, 40], ⟨areaIndex (1, 6, 7), true, ((mkRat (222967) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [9, 407, 464, 461, 413, 444, 39], ⟨areaIndex (1, 3, 9), true, ((mkRat (339591) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 8), [9, 422, 454, 458, 465, 18, 38], ⟨areaIndex (2, 4, 7), true, ((mkRat (128507) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 470, 9, 17, 2, 455, 44], ⟨areaIndex (0, 6, 8), true, ((mkRat (75079) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [9, 430, 464, 478, 413, 470, 39], ⟨areaIndex (3, 6, 8), true, ((mkRat (95223) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 32, 465, 28, 448, 31, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (330207) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [450, 32, 452, 28, 419, 31, 51], ⟨areaIndex (1, 7, 9), true, ((mkRat (220231) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [463, 32, 468, 28, 453, 31, 51], ⟨areaIndex (2, 7, 9), true, ((mkRat (196983) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 472, 450, 410, 2, 29, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (207189) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [5, 472, 9, 22, 447, 29, 426], ⟨areaIndex (0, 8, 9), true, ((mkRat (59171) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [463, 34, 36], ⟨areaIndex (0, 2, 4), false, ((mkRat (371151) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [20, 457, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (482439) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [464, 9, 39], ⟨areaIndex (0, 3, 7), true, ((mkRat (44979) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [29, 460, 484], ⟨areaIndex (0, 3, 8), true, ((mkRat (30261) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [29, 38, 484], ⟨areaIndex (0, 3, 9), false, ((mkRat (308997) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [480, 484, 32], ⟨areaIndex (0, 7, 8), true, ((mkRat (659891) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [20, 471, 14], ⟨areaIndex (1, 2, 4), true, ((mkRat (375739) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [466, 474, 14], ⟨areaIndex (1, 3, 4), true, ((mkRat (270531) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [29, 476, 483], ⟨areaIndex (1, 3, 8), true, ((mkRat (31989) 50000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [469, 14, 475], ⟨areaIndex (1, 4, 7), true, ((mkRat (481061) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [470, 14, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (171859) 500000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [482, 22, 32], ⟨areaIndex (2, 7, 8), true, ((mkRat (382983) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [467, 29, 472], ⟨areaIndex (3, 4, 8), true, ((mkRat (9521) 20000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [31, 472, 32], ⟨areaIndex (4, 7, 8), true, ((mkRat (357271) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad true), [463], ⟨areaIndex (1, 2, 4), false, ((mkRat (552689) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad true), [491], ⟨areaIndex (2, 3, 4), false, ((mkRat (624261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [485, 20, 11, 457, 9, 463], ⟨areaIndex (3, 4, 6), true, ((mkRat (34981) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [485, 20, 11, 457, 460, 446, 467], ⟨areaIndex (3, 6, 9), true, ((mkRat (59769) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 7, 8, false⟩, [485, 20, 11, 457, 490, 496, 498], ⟨areaIndex (6, 7, 8), true, ((mkRat (199203) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 7, 9, false⟩, [485, 20, 11, 457, 480, 482, 31], ⟨areaIndex (6, 7, 9), true, ((mkRat (67873) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, false⟩, [36, 501, 11, 439, 5, 486], ⟨areaIndex (0, 2, 6), true, ((mkRat (7439) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [38, 29, 484, 460, 465, 497], ⟨areaIndex (4, 8, 9), true, ((mkRat (17401) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [38, 29, 484, 460, 478, 479], ⟨areaIndex (6, 8, 9), true, ((mkRat (148381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 4, 7, true⟩, [499, 20, 14, 471, 494, 477], ⟨areaIndex (4, 6, 7), true, ((mkRat (167441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [44, 501, 14, 474, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (97089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 1, 2, false⟩, [44, 501, 14, 474, 462, 491], ⟨areaIndex (1, 2, 6), true, ((mkRat (189939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [44, 501, 14, 474, 495, 497], ⟨areaIndex (4, 6, 8), true, ((mkRat (158897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [46, 511, 17, 14, 1, 9, 488], ⟨areaIndex (0, 3, 6), true, ((mkRat (296993) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 3, false⟩, [46, 511, 17, 14, 462, 463, 453], ⟨areaIndex (2, 3, 6), true, ((mkRat (313663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 7, false⟩, [46, 511, 17, 14, 473, 477, 496], ⟨areaIndex (2, 6, 7), true, ((mkRat (374633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 4, 7, false⟩, [46, 511, 17, 14, 45, 498], ⟨areaIndex (4, 6, 7), false, ((mkRat (143821) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [50, 29, 22, 446, 486, 9, 465], ⟨areaIndex (0, 4, 9), true, ((mkRat (146547) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [50, 29, 22, 446, 491, 492, 495], ⟨areaIndex (1, 4, 9), true, ((mkRat (380381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [52, 32, 506, 31, 9, 487, 488], ⟨areaIndex (0, 3, 9), true, ((mkRat (21377) 50000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 2, 3, false⟩, [94, 32, 507, 504, 513, 18, 453], ⟨areaIndex (2, 3, 9), true, ((mkRat (215601) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [20, 505, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (12089) 25000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [29, 518, 484], ⟨areaIndex (0, 3, 8), true, ((mkRat (94653) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [20, 510, 14], ⟨areaIndex (1, 2, 4), true, ((mkRat (375939) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [501, 474, 14], ⟨areaIndex (1, 3, 4), true, ((mkRat (270779) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [508, 14, 475], ⟨areaIndex (1, 4, 7), true, ((mkRat (30213) 62500))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [511, 14, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (344897) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [519, 22, 29], ⟨areaIndex (2, 3, 8), true, ((mkRat (401601) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [467, 29, 506], ⟨areaIndex (3, 4, 8), true, ((mkRat (478789) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [29, 502, 507], ⟨areaIndex (3, 6, 8), true, ((mkRat (480457) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [31, 506, 32], ⟨areaIndex (4, 7, 8), true, ((mkRat (36001) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 11, 520, 512, 36], ⟨areaIndex (0, 2, 6), true, ((mkRat (149567) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 459, 520, 487, 36], ⟨areaIndex (0, 2, 7), true, ((mkRat (15931) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [9, 490, 487, 465, 38], ⟨areaIndex (0, 4, 7), true, ((mkRat (383627) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [9, 480, 487, 516, 39], ⟨areaIndex (0, 3, 9), true, ((mkRat (53959) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 9⟩), [476, 2, 517, 1, 44], ⟨areaIndex (0, 1, 9), true, ((mkRat (17921) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 8⟩), [526, 1, 493, 5, 38], ⟨areaIndex (1, 2, 3), true, ((mkRat (47493) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [526, 9, 527, 5, 38], ⟨areaIndex (2, 3, 4), true, ((mkRat (89807) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [500, 38, 527, 5, 9], ⟨areaIndex (2, 3, 8), false, ((mkRat (72079) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [467, 487, 28, 9, 489], ⟨areaIndex (3, 4, 7), true, ((mkRat (204427) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [527, 2, 525, 9, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (565847) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [536, 11, 20, 9, 485], ⟨areaIndex (3, 4, 6), true, ((mkRat (175121) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [538, 516, 31, 9, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (214489) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [536, 525, 527, 522, 44], ⟨areaIndex (2, 4, 8), true, ((mkRat (101943) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 6, 7⟩), [477, 14, 20, 524, 499], ⟨areaIndex (4, 6, 7), true, ((mkRat (41959) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 8⟩), [527, 14, 540, 525, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (4991) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 7⟩), [20, 475, 514, 14, 515], ⟨areaIndex (1, 2, 6), true, ((mkRat (38643) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [527, 484, 29, 539, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (175107) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 7), [522, 487, 477, 1, 524, 5, 36], ⟨areaIndex (1, 2, 7), true, ((mkRat (328051) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [9, 17, 527, 509, 521, 14, 40], ⟨areaIndex (1, 3, 6), true, ((mkRat (68931) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [532, 17, 529, 509, 490, 14, 40], ⟨areaIndex (1, 6, 7), true, ((mkRat (56343) 250000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [9, 481, 538, 534, 487, 517, 39], ⟨areaIndex (1, 3, 9), true, ((mkRat (5412) 15625))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 8), [9, 496, 527, 531, 539, 18, 38], ⟨areaIndex (2, 4, 7), true, ((mkRat (519427) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 544, 9, 17, 2, 528, 44], ⟨areaIndex (0, 6, 8), true, ((mkRat (75631) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [9, 503, 538, 552, 487, 544, 39], ⟨areaIndex (3, 6, 8), true, ((mkRat (120757) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 32, 539, 28, 521, 31, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (331863) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [523, 32, 525, 28, 493, 31, 51], ⟨areaIndex (1, 7, 9), true, ((mkRat (222951) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [536, 32, 542, 28, 526, 31, 51], ⟨areaIndex (2, 7, 9), true, ((mkRat (99359) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 546, 523, 484, 2, 29, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (52827) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [5, 546, 9, 22, 520, 29, 500], ⟨areaIndex (0, 8, 9), true, ((mkRat (29933) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [536, 34, 36], ⟨areaIndex (0, 2, 4), false, ((mkRat (370289) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [20, 530, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (242567) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [538, 9, 39], ⟨areaIndex (0, 3, 7), true, ((mkRat (183113) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [29, 533, 558], ⟨areaIndex (0, 3, 8), true, ((mkRat (95517) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [29, 38, 558], ⟨areaIndex (0, 3, 9), false, ((mkRat (307607) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [554, 558, 32], ⟨areaIndex (0, 7, 8), true, ((mkRat (664327) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [20, 545, 14], ⟨areaIndex (1, 2, 4), true, ((mkRat (75843) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [540, 548, 14], ⟨areaIndex (1, 3, 4), true, ((mkRat (108769) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [29, 550, 557], ⟨areaIndex (1, 3, 8), true, ((mkRat (162669) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [543, 14, 549], ⟨areaIndex (1, 4, 7), true, ((mkRat (7597) 15625))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [544, 14, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (21607) 62500))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [556, 22, 32], ⟨areaIndex (2, 7, 8), true, ((mkRat (192359) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [541, 29, 546], ⟨areaIndex (3, 4, 8), true, ((mkRat (120649) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [31, 546, 32], ⟨areaIndex (4, 7, 8), true, ((mkRat (361107) 1000000))⟩⟩,
    ⟨.relation (.anchorQuad true), [536], ⟨areaIndex (1, 2, 4), false, ((mkRat (110193) 200000))⟩⟩,
    ⟨.relation (.anchorQuad true), [565], ⟨areaIndex (2, 3, 4), false, ((mkRat (124157) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [559, 20, 11, 530, 9, 536], ⟨areaIndex (3, 4, 6), true, ((mkRat (21941) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [559, 20, 11, 530, 533, 519, 541], ⟨areaIndex (3, 6, 9), true, ((mkRat (241901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 7, 8, false⟩, [559, 20, 11, 530, 564, 570, 572], ⟨areaIndex (6, 7, 8), true, ((mkRat (402149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 7, 9, false⟩, [559, 20, 11, 530, 554, 556, 31], ⟨areaIndex (6, 7, 9), true, ((mkRat (136271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, false⟩, [36, 575, 11, 512, 5, 560], ⟨areaIndex (0, 2, 6), true, ((mkRat (300079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [38, 29, 558, 533, 539, 571], ⟨areaIndex (4, 8, 9), true, ((mkRat (88737) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [38, 29, 558, 533, 552, 553], ⟨areaIndex (6, 8, 9), true, ((mkRat (75871) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 4, 7, true⟩, [573, 20, 14, 545, 568, 551], ⟨areaIndex (4, 6, 7), true, ((mkRat (33949) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [44, 575, 14, 548, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (48691) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [44, 575, 14, 548, 569, 571], ⟨areaIndex (4, 6, 8), true, ((mkRat (160683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [46, 584, 17, 14, 1, 9, 562], ⟨areaIndex (0, 3, 6), true, ((mkRat (148889) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 3, false⟩, [46, 584, 17, 14, 535, 536, 526], ⟨areaIndex (2, 3, 6), true, ((mkRat (314999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 7, false⟩, [46, 584, 17, 14, 547, 551, 570], ⟨areaIndex (2, 6, 7), true, ((mkRat (379239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 4, 7, false⟩, [46, 584, 17, 14, 45, 572], ⟨areaIndex (4, 6, 7), false, ((mkRat (5737) 20000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [537, 29, 22, 519, 560, 9, 539], ⟨areaIndex (0, 4, 9), true, ((mkRat (295041) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [537, 29, 22, 519, 565, 566, 569], ⟨areaIndex (1, 4, 9), true, ((mkRat (38307) 100000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 2, 3, false⟩, [94, 32, 581, 578, 586, 18, 526], ⟨areaIndex (2, 3, 9), true, ((mkRat (216433) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [20, 579, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (486079) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [575, 548, 14], ⟨areaIndex (1, 3, 4), true, ((mkRat (136063) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [582, 14, 549], ⟨areaIndex (1, 4, 7), true, ((mkRat (488117) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [584, 14, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (346683) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [591, 22, 29], ⟨areaIndex (2, 3, 8), true, ((mkRat (402433) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [541, 29, 580], ⟨areaIndex (3, 4, 8), true, ((mkRat (484963) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [29, 576, 581], ⟨areaIndex (3, 6, 8), true, ((mkRat (486643) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [31, 580, 32], ⟨areaIndex (4, 7, 8), true, ((mkRat (181737) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 11, 592, 585, 36], ⟨areaIndex (0, 2, 6), true, ((mkRat (150709) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [5, 532, 592, 561, 36], ⟨areaIndex (0, 2, 7), true, ((mkRat (162127) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [9, 564, 561, 539, 38], ⟨areaIndex (0, 4, 7), true, ((mkRat (774403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [9, 554, 561, 589, 39], ⟨areaIndex (0, 3, 9), true, ((mkRat (435959) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 9⟩), [550, 2, 590, 1, 44], ⟨areaIndex (0, 1, 9), true, ((mkRat (144691) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 8⟩), [596, 1, 567, 5, 38], ⟨areaIndex (1, 2, 3), true, ((mkRat (238897) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [596, 9, 597, 5, 38], ⟨areaIndex (2, 3, 4), true, ((mkRat (225237) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [574, 38, 597, 5, 9], ⟨areaIndex (2, 3, 8), false, ((mkRat (286277) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [541, 561, 28, 9, 563], ⟨areaIndex (3, 4, 7), true, ((mkRat (103629) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [597, 2, 595, 9, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (5693) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [606, 11, 20, 9, 559], ⟨areaIndex (3, 4, 6), true, ((mkRat (175709) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [608, 589, 31, 9, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (217031) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [606, 595, 597, 565, 44], ⟨areaIndex (2, 4, 8), true, ((mkRat (258823) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 6, 7⟩), [551, 14, 20, 594, 573], ⟨areaIndex (4, 6, 7), true, ((mkRat (42517) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 8⟩), [597, 14, 610, 595, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (161373) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 7⟩), [20, 549, 587, 14, 588], ⟨areaIndex (1, 2, 6), true, ((mkRat (196021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [597, 558, 29, 609, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (17841) 100000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 7), [565, 561, 551, 1, 594, 5, 36], ⟨areaIndex (1, 2, 7), true, ((mkRat (66513) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [9, 17, 597, 583, 562, 14, 40], ⟨areaIndex (1, 3, 6), true, ((mkRat (17349) 62500))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [602, 17, 599, 583, 564, 14, 40], ⟨areaIndex (1, 6, 7), true, ((mkRat (45483) 200000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [9, 555, 608, 604, 561, 590, 39], ⟨areaIndex (1, 3, 9), true, ((mkRat (352191) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 8), [9, 570, 597, 601, 609, 18, 38], ⟨areaIndex (2, 4, 7), true, ((mkRat (261991) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 614, 9, 17, 2, 598, 44], ⟨areaIndex (0, 6, 8), true, ((mkRat (152221) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 3 4 7), [9, 577, 608, 622, 561, 614, 39], ⟨areaIndex (3, 6, 8), true, ((mkRat (488821) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 32, 609, 28, 562, 31, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (333377) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [606, 32, 612, 28, 596, 31, 51], ⟨areaIndex (2, 7, 9), true, ((mkRat (200209) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [1, 616, 593, 558, 2, 29, 36], ⟨areaIndex (1, 8, 9), true, ((mkRat (107429) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [5, 616, 9, 22, 592, 29, 574], ⟨areaIndex (0, 8, 9), true, ((mkRat (241677) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [606, 34, 36], ⟨areaIndex (0, 2, 4), false, ((mkRat (739139) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [20, 600, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (243709) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [608, 9, 39], ⟨areaIndex (0, 3, 7), true, ((mkRat (23243) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [29, 603, 627], ⟨areaIndex (0, 3, 8), true, ((mkRat (192659) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [29, 38, 627], ⟨areaIndex (0, 3, 9), false, ((mkRat (613001) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [624, 627, 32], ⟨areaIndex (0, 7, 8), true, ((mkRat (334027) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [20, 615, 14], ⟨areaIndex (1, 2, 4), true, ((mkRat (382021) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [29, 620, 626], ⟨areaIndex (1, 3, 8), true, ((mkRat (660049) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [613, 14, 619], ⟨areaIndex (1, 4, 7), true, ((mkRat (490483) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [614, 14, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (347373) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [625, 22, 32], ⟨areaIndex (2, 7, 8), true, ((mkRat (386209) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [611, 29, 616], ⟨areaIndex (3, 4, 8), true, ((mkRat (488441) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [31, 616, 32], ⟨areaIndex (4, 7, 8), true, ((mkRat (36441) 100000))⟩⟩,
    ⟨.relation (.anchorQuad true), [606], ⟨areaIndex (1, 2, 4), false, ((mkRat (274763) 500000))⟩⟩,
    ⟨.relation (.anchorQuad true), [634], ⟨areaIndex (2, 3, 4), false, ((mkRat (617979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [628, 20, 11, 600, 9, 606], ⟨areaIndex (3, 4, 6), true, ((mkRat (176051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [628, 20, 11, 600, 603, 591, 611], ⟨areaIndex (3, 6, 9), true, ((mkRat (122149) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 7, 9, false⟩, [628, 20, 11, 600, 624, 625, 31], ⟨areaIndex (6, 7, 9), true, ((mkRat (136733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, false⟩, [36, 643, 11, 585, 5, 629], ⟨areaIndex (0, 2, 6), true, ((mkRat (18889) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [38, 29, 627, 603, 609, 639], ⟨areaIndex (4, 8, 9), true, ((mkRat (18043) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 6, 8, true⟩, [38, 29, 627, 603, 622, 623], ⟨areaIndex (6, 8, 9), true, ((mkRat (30907) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 4, 7, true⟩, [641, 20, 14, 615, 636, 621], ⟨areaIndex (4, 6, 7), true, ((mkRat (42921) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [44, 643, 14, 618, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (48823) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 1, 3, true⟩, [44, 643, 14, 618, 44], ⟨areaIndex (1, 3, 6), false, ((mkRat (387917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [44, 643, 14, 618, 637, 639], ⟨areaIndex (4, 6, 8), true, ((mkRat (16223) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 4, true⟩, [45, 649, 619, 14, 44, 608], ⟨areaIndex (3, 4, 6), false, ((mkRat (283561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [46, 652, 17, 14, 1, 9, 631], ⟨areaIndex (0, 3, 6), true, ((mkRat (298449) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 3, false⟩, [46, 652, 17, 14, 605, 606, 596], ⟨areaIndex (2, 3, 6), true, ((mkRat (316309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 7, false⟩, [46, 652, 17, 14, 617, 621, 638], ⟨areaIndex (2, 6, 7), true, ((mkRat (191569) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 4, 7, false⟩, [46, 652, 17, 14, 45, 640], ⟨areaIndex (4, 6, 7), false, ((mkRat (286169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 4, true⟩, [607, 29, 22, 591, 629, 9, 609], ⟨areaIndex (0, 4, 9), true, ((mkRat (296651) 500000))⟩⟩,
    ⟨.barycentric ⟨(6, 7, 8), 9, 2, 3, false⟩, [94, 32, 648, 645, 655, 18, 596], ⟨areaIndex (2, 3, 9), true, ((mkRat (108589) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [20, 646, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (15257) 31250))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [643, 618, 14], ⟨areaIndex (1, 3, 4), true, ((mkRat (109327) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 6), [649, 14, 619], ⟨areaIndex (1, 4, 7), true, ((mkRat (492099) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [652, 14, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (34823) 100000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 9), [659, 22, 29], ⟨areaIndex (2, 3, 8), true, ((mkRat (201589) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [611, 29, 647], ⟨areaIndex (3, 4, 8), true, ((mkRat (490461) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [29, 644, 648], ⟨areaIndex (3, 6, 8), true, ((mkRat (491833) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [31, 647, 32], ⟨areaIndex (4, 7, 8), true, ((mkRat (36643) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [631, 2, 609, 1, 36], ⟨areaIndex (0, 1, 8), true, ((mkRat (309709) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 7, 8⟩), [630, 668, 1, 633, 38], ⟨areaIndex (0, 1, 7), true, ((mkRat (175673) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 6⟩), [5, 11, 660, 654, 36], ⟨areaIndex (0, 2, 6), true, ((mkRat (75843) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [9, 633, 630, 609, 38], ⟨areaIndex (0, 4, 7), true, ((mkRat (390251) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [9, 624, 630, 658, 39], ⟨areaIndex (0, 3, 9), true, ((mkRat (439779) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 8⟩), [664, 1, 635, 5, 38], ⟨areaIndex (1, 2, 3), true, ((mkRat (12007) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [664, 9, 665, 5, 38], ⟨areaIndex (2, 3, 4), true, ((mkRat (451759) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [642, 38, 665, 5, 9], ⟨areaIndex (2, 3, 8), false, ((mkRat (569213) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [611, 630, 28, 9, 632], ⟨areaIndex (3, 4, 7), true, ((mkRat (26221) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [665, 2, 663, 9, 44], ⟨areaIndex (0, 4, 8), true, ((mkRat (572313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [674, 11, 20, 9, 628], ⟨areaIndex (3, 4, 6), true, ((mkRat (176213) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [676, 658, 31, 9, 39], ⟨areaIndex (3, 4, 9), true, ((mkRat (43851) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 8⟩), [674, 663, 665, 634, 44], ⟨areaIndex (2, 4, 8), true, ((mkRat (32791) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 6, 7⟩), [621, 14, 20, 662, 641], ⟨areaIndex (4, 6, 7), true, ((mkRat (85979) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 6, 8⟩), [665, 14, 678, 663, 44], ⟨areaIndex (4, 6, 8), true, ((mkRat (10177) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 4, 7⟩), [20, 619, 656, 14, 657], ⟨areaIndex (1, 2, 6), true, ((mkRat (198419) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 4, 8⟩), [53, 651, 678, 17, 666], ⟨areaIndex (1, 4, 6), false, ((mkRat (175411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 9⟩), [665, 627, 29, 677, 38], ⟨areaIndex (4, 8, 9), true, ((mkRat (181241) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [9, 17, 665, 650, 631, 14, 40], ⟨areaIndex (1, 3, 6), true, ((mkRat (27929) 100000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [671, 17, 667, 650, 633, 14, 40], ⟨areaIndex (1, 6, 7), true, ((mkRat (5729) 25000))⟩⟩,
    ⟨.relation (.six 4 6 0 2 3 8), [5, 682, 664, 11, 631, 20, 653], ⟨areaIndex (0, 2, 8), true, ((mkRat (219191) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [1, 682, 9, 17, 2, 666, 44], ⟨areaIndex (0, 6, 8), true, ((mkRat (76523) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 32, 677, 28, 631, 31, 51], ⟨areaIndex (0, 7, 9), true, ((mkRat (334767) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 2 3 4 8), [674, 32, 680, 28, 664, 31, 51], ⟨areaIndex (2, 7, 9), true, ((mkRat (201529) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [5, 685, 9, 22, 660, 29, 642], ⟨areaIndex (0, 8, 9), true, ((mkRat (243523) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [661, 36, 33], ⟨areaIndex (0, 1, 3), false, ((mkRat (645491) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [674, 34, 36], ⟨areaIndex (0, 2, 4), false, ((mkRat (368927) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [20, 670, 11], ⟨areaIndex (0, 2, 4), true, ((mkRat (122343) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [29, 672, 692], ⟨areaIndex (0, 3, 8), true, ((mkRat (388151) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [690, 692, 32], ⟨areaIndex (0, 7, 8), true, ((mkRat (67129) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [20, 683, 14], ⟨areaIndex (1, 2, 4), true, ((mkRat (384419) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [678, 686, 14], ⟨areaIndex (1, 3, 4), true, ((mkRat (548503) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [681, 14, 687], ⟨areaIndex (1, 4, 7), true, ((mkRat (247059) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [682, 14, 17], ⟨areaIndex (1, 4, 8), true, ((mkRat (10901) 31250))⟩⟩,
    ⟨.relation (.affine (2, 7, 8, 9)), [691, 22, 32], ⟨areaIndex (2, 7, 8), true, ((mkRat (387529) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [679, 29, 685], ⟨areaIndex (3, 4, 8), true, ((mkRat (61687) 125000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [31, 685, 32], ⟨areaIndex (4, 7, 8), true, ((mkRat (367241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [694, 20, 11, 670, 9, 674], ⟨areaIndex (3, 4, 6), true, ((mkRat (4413) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 7, 8, false⟩, [694, 20, 11, 670, 697, 702, 704], ⟨areaIndex (6, 7, 8), true, ((mkRat (10203) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, false⟩, [36, 705, 11, 654, 5, 695], ⟨areaIndex (0, 2, 6), true, ((mkRat (60813) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 4, 8, true⟩, [38, 29, 692, 672, 677, 703], ⟨areaIndex (4, 8, 9), true, ((mkRat (2859) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 0, 1, true⟩, [44, 705, 14, 686, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (97887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 4), 6, 4, 8, true⟩, [44, 705, 14, 686, 701, 703], ⟨areaIndex (4, 6, 8), true, ((mkRat (81793) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [46, 710, 17, 14, 1, 9, 696], ⟨areaIndex (0, 3, 6), true, ((mkRat (598067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 7, false⟩, [46, 710, 17, 14, 669, 671, 697], ⟨areaIndex (0, 6, 7), true, ((mkRat (252969) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 3, false⟩, [46, 710, 17, 14, 673, 674, 664], ⟨areaIndex (2, 3, 6), true, ((mkRat (158729) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 0, 6, true⟩, [675, 29, 22, 659, 707, 711, 689], ⟨areaIndex (0, 6, 9), true, ((mkRat (352873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 8), 9, 1, 4, true⟩, [675, 29, 22, 659, 698, 699, 701], ⟨areaIndex (1, 4, 9), true, ((mkRat (387269) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 688 (0, 2, 8) true, [((mkRat (-219191) 500000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 695 (0, 2, 4) true, [((mkRat (-122343) 250000), []), (1, [1])]⟩,
    ⟨.endpoint 694 (0, 2, 4) true, [((mkRat (368927) 500000), []), (-1, [1])]⟩,
    ⟨.endpoint 696 (0, 3, 8) true, [((mkRat (-388151) 500000), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 693 (0, 1, 3) false, [((mkRat (645491) 1000000), []), (-1, [0])]⟩,
    ⟨.endpoint 697 (0, 7, 8) true, [((mkRat (-67129) 100000), []), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 677 (0, 4, 8) false, [((mkRat (-572313) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 664 (2, 3, 8) true, [((mkRat (-201589) 500000), []), (1, [1, 2]), (-1, [1, 11]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 702 (2, 7, 8) true, [((mkRat (-387529) 1000000), []), (1, [1, 9]), (-1, [1, 11]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 680 (2, 4, 8) false, [((mkRat (-32791) 62500), []), (-1, [1]), (1, [1, 11]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 698 (1, 2, 4) true, [((mkRat (-384419) 1000000), []), (-1, [0, 1]), (1, [0, 3]), (1, [1])]⟩,
    ⟨.endpoint 27 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 703 (3, 4, 8) false, [((mkRat (-186687) 125000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 699 (1, 3, 4) true, [((mkRat (451497) 1000000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 704 (4, 7, 8) true, [((mkRat (-367241) 1000000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 700 (1, 4, 7) false, [((mkRat (-247059) 500000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 701 (1, 4, 8) false, [((mkRat (-10901) 31250), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 713 (2, 3, 6) true, [((mkRat (-158729) 500000), []), (1, [1, 2]), (-1, [1, 7]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 705 (3, 4, 6) true, [((mkRat (20587) 25000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 14 (1, 4, 6) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 684 (1, 4, 6) false, [((mkRat (175411) 1000000), []), (-1, [0, 3]), (1, [0, 6]), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 707 (0, 2, 6) true, [((mkRat (-60813) 200000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 706 (6, 7, 8) true, [((mkRat (-10203) 25000), []), (1, [6, 9]), (-1, [6, 11]), (-1, [7, 8]), (1, [7, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.endpoint 710 (4, 6, 8) true, [((mkRat (-81793) 500000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 709 (0, 1, 6) false, [((mkRat (-97887) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 28 (3, 7, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 708 (4, 8, 9) false, [((mkRat (-2859) 15625), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 679 (3, 4, 9) false, [((mkRat (-243851) 200000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 715 (1, 4, 9) false, [((mkRat (-387269) 1000000), []), (1, [0, 3]), (-1, [0, 12]), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 31 (4, 7, 9) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 13]), (-1, [8]), (1, [8, 13]), (-1, [9, 12]), (1, [12])]⟩,
    ⟨.endpoint 712 (0, 6, 7) false, [((mkRat (-252969) 500000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 689 (0, 6, 8) false, [((mkRat (-76523) 250000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.endpoint 714 (0, 6, 9) false, [((mkRat (-352873) 1000000), []), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 692 (0, 8, 9) false, [((mkRat (-243523) 1000000), []), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 20 (2, 4, 6) true, [((mkRat (-93) 1000), []), (1, [1]), (-1, [1, 7]), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 22 (2, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [1, 11]), (1, [1, 13]), (-1, [10, 13]), (1, [11, 12])]⟩],
    [⟨0, 1, true, ((mkRat (204531) 500000))⟩,
    ⟨0, 2, true, ((mkRat (26363) 250000))⟩,
    ⟨1, 1, true, ((mkRat (219191) 500000))⟩,
    ⟨2, 1, true, ((mkRat (122343) 250000))⟩,
    ⟨3, 1, false, ((mkRat (368927) 500000))⟩,
    ⟨4, 11, true, ((mkRat (82863) 100000))⟩,
    ⟨5, 0, false, ((mkRat (645491) 1000000))⟩,
    ⟨6, 8, true, ((mkRat (815193) 1000000))⟩,
    ⟨7, 10, true, ((mkRat (82237) 125000))⟩,
    ⟨8, 0, true, ((mkRat (10311) 25000))⟩,
    ⟨8, 3, true, ((mkRat (36019) 250000))⟩,
    ⟨9, 1, false, ((mkRat (589623) 1000000))⟩,
    ⟨10, 8, true, ((mkRat (925771) 1000000))⟩,
    ⟨10, 11, true, ((mkRat (106829) 125000))⟩,
    ⟨11, 10, true, ((mkRat (167183) 250000))⟩,
    ⟨12, 0, false, ((mkRat (563537) 1000000))⟩,
    ⟨12, 1, true, ((mkRat (495981) 1000000))⟩,
    ⟨13, 9, true, ((mkRat (386191) 1000000))⟩,
    ⟨13, 10, false, ((mkRat (814933) 1000000))⟩,
    ⟨14, 10, true, ((mkRat (347873) 500000))⟩,
    ⟨14, 11, true, ((mkRat (175087) 200000))⟩,
    ⟨15, 0, false, ((mkRat (552243) 1000000))⟩,
    ⟨16, 3, false, ((mkRat (43327) 200000))⟩,
    ⟨16, 9, false, ((mkRat (22629) 50000))⟩,
    ⟨16, 10, true, ((mkRat (371187) 500000))⟩,
    ⟨16, 11, true, ((mkRat (37721) 40000))⟩,
    ⟨17, 0, false, ((mkRat (269491) 500000))⟩,
    ⟨18, 0, false, ((mkRat (492257) 1000000))⟩,
    ⟨19, 7, true, ((mkRat (463143) 1000000))⟩,
    ⟨20, 6, false, ((mkRat (532477) 1000000))⟩,
    ⟨20, 7, false, ((mkRat (54857) 62500))⟩,
    ⟨21, 6, true, ((mkRat (85357) 500000))⟩,
    ⟨22, 6, false, ((mkRat (127483) 250000))⟩,
    ⟨23, 7, true, ((mkRat (515693) 1000000))⟩,
    ⟨24, 6, false, ((mkRat (148029) 500000))⟩,
    ⟨25, 7, false, ((mkRat (378077) 500000))⟩,
    ⟨26, 6, true, ((mkRat (198853) 1000000))⟩,
    ⟨27, 12, false, ((mkRat (91511) 125000))⟩,
    ⟨28, 13, false, ((mkRat (727251) 1000000))⟩,
    ⟨29, 12, true, ((mkRat (650149) 1000000))⟩,
    ⟨29, 13, true, ((mkRat (128323) 200000))⟩,
    ⟨30, 0, false, ((mkRat (85841) 200000))⟩,
    ⟨30, 3, false, ((mkRat (46773) 250000))⟩,
    ⟨30, 12, true, ((mkRat (71531) 100000))⟩,
    ⟨30, 13, false, ((mkRat (355019) 500000))⟩,
    ⟨31, 13, true, ((mkRat (20539) 31250))⟩,
    ⟨32, 7, true, ((mkRat (582733) 1000000))⟩,
    ⟨33, 7, true, ((mkRat (37857) 62500))⟩,
    ⟨34, 7, true, ((mkRat (660533) 1000000))⟩,
    ⟨35, 10, false, ((mkRat (14867) 20000))⟩,
    ⟨35, 11, true, ((mkRat (249781) 250000))⟩,
    ⟨35, 12, true, ((mkRat (365723) 500000))⟩,
    ⟨35, 13, false, ((mkRat (10283) 15625))⟩,
    ⟨36, 6, false, ((mkRat (115369) 500000))⟩,
    ⟨36, 7, false, ((mkRat (147949) 200000))⟩],
    [((mkRat (10311) 25000), (mkRat (85841) 200000)), ((mkRat (495981) 1000000), (mkRat (589623) 1000000)), ((mkRat (26363) 250000), (mkRat (227349) 1000000)), ((mkRat (36019) 250000), (mkRat (46773) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (198853) 1000000), (mkRat (115369) 500000)), ((mkRat (660533) 1000000), (mkRat (147949) 200000)), ((mkRat (925771) 1000000), 1), ((mkRat (386191) 1000000), (mkRat (22629) 50000)), ((mkRat (371187) 500000), (mkRat (14867) 20000)), ((mkRat (249781) 250000), 1), ((mkRat (365723) 500000), (mkRat (91511) 125000)), ((mkRat (20539) 31250), (mkRat (10283) 15625))]⟩⟩

def ppmp_node_rmmmmpmpmEnd : CoordinateLeaf := ⟨ppmp_node_rmmmmpmpmStage0, 37⟩

def ppmp_node_rmmmmpmpmStage0Input : Box := [((mkRat (103051) 250000), (mkRat (112543) 125000)), ((mkRat (204503) 500000), (mkRat (176383) 200000)), ((mkRat (105439) 1000000), (mkRat (227349) 1000000)), ((mkRat (103283) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (31551) 40000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (99247) 200000), (mkRat (814963) 1000000)), ((mkRat (687049) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]

def ppmp_node_rmmmmpmpmStage0Facts0 : List SFact := (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmmmmpmpmStage0SignData1 : List SignStep := (ppmp_node_rmmmmpmpmStage0.signs.drop 0).take 8
def ppmp_node_rmmmmpmpmStage0Facts1 : List SFact := ppmp_node_rmmmmpmpmStage0SignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmpmpmStage0Facts0
theorem ppmp_node_rmmmmpmpmStage0Signs1_checked :
    replaySigns .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts0 ppmp_node_rmmmmpmpmStage0SignData1 = some ppmp_node_rmmmmpmpmStage0Facts1 := by
  decide +kernel

def ppmp_node_rmmmmpmpmStage0SignData2 : List SignStep := (ppmp_node_rmmmmpmpmStage0.signs.drop 8).take 8
def ppmp_node_rmmmmpmpmStage0Facts2 : List SFact := ppmp_node_rmmmmpmpmStage0SignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmpmpmStage0Facts1
theorem ppmp_node_rmmmmpmpmStage0Signs2_checked :
    replaySigns .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts1 ppmp_node_rmmmmpmpmStage0SignData2 = some ppmp_node_rmmmmpmpmStage0Facts2 := by
  decide +kernel

def ppmp_node_rmmmmpmpmStage0SignData3 : List SignStep := (ppmp_node_rmmmmpmpmStage0.signs.drop 16).take 6
def ppmp_node_rmmmmpmpmStage0Facts3 : List SFact := ppmp_node_rmmmmpmpmStage0SignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmmmmpmpmStage0Facts2
theorem ppmp_node_rmmmmpmpmStage0Signs3_checked :
    replaySigns .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts2 ppmp_node_rmmmmpmpmStage0SignData3 = some ppmp_node_rmmmmpmpmStage0Facts3 := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Signs_checked :
    replaySigns .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts0 ppmp_node_rmmmmpmpmStage0.signs = some ppmp_node_rmmmmpmpmStage0Facts3 := by
  let chunks := ppmp_node_rmmmmpmpmStage0SignData1 ++ (ppmp_node_rmmmmpmpmStage0SignData2 ++ (ppmp_node_rmmmmpmpmStage0SignData3))
  have hSteps : chunks = ppmp_node_rmmmmpmpmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts0 steps = some ppmp_node_rmmmmpmpmStage0Facts3)
    hSteps (replaySigns_compose ppmp_node_rmmmmpmpmStage0Signs1_checked (replaySigns_compose ppmp_node_rmmmmpmpmStage0Signs2_checked (ppmp_node_rmmmmpmpmStage0Signs3_checked)))

theorem ppmp_node_rmmmmpmpmStage0Seeds0_checked :
    (listSlice ppmp_node_rmmmmpmpmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Seeds1_checked :
    (listSlice ppmp_node_rmmmmpmpmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Seeds2_checked :
    (listSlice ppmp_node_rmmmmpmpmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Seeds3_checked :
    (listSlice ppmp_node_rmmmmpmpmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Seeds4_checked :
    (listSlice ppmp_node_rmmmmpmpmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Seeds5_checked :
    (listSlice ppmp_node_rmmmmpmpmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Seeds6_checked :
    (listSlice ppmp_node_rmmmmpmpmStage0.area.seeds (48,5)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Seeds_checked : ppmp_node_rmmmmpmpmStage0.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmpmpmStage0Seeds0_checked, ppmp_node_rmmmmpmpmStage0Seeds1_checked, ppmp_node_rmmmmpmpmStage0Seeds2_checked, ppmp_node_rmmmmpmpmStage0Seeds3_checked, ppmp_node_rmmmmpmpmStage0Seeds4_checked, ppmp_node_rmmmmpmpmStage0Seeds5_checked, ppmp_node_rmmmmpmpmStage0Seeds6_checked]

def ppmp_node_rmmmmpmpmStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (21074238653) 125000000000))⟩,
    ⟨13, true, ((mkRat (103051) 250000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (3251362101) 10000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (204503) 500000))⟩,
    ⟨27, true, ((mkRat (5930382497) 50000000000))⟩,
    ⟨28, true, ((mkRat (140503581647) 500000000000))⟩,
    ⟨34, true, ((mkRat (948735756037) 1000000000000))⟩,
    ⟨38, true, ((mkRat (501767976913) 1000000000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨149, true, ((mkRat (279) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (279) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (25376983441) 125000000000))⟩,
    ⟨23, false, ((mkRat (40100498667) 200000000000))⟩,
    ⟨24, false, ((mkRat (176383) 200000))⟩,
    ⟨34, false, ((mkRat (989109943763) 1000000000000))⟩,
    ⟨37, false, ((mkRat (20992094111) 40000000000))⟩,
    ⟨38, false, ((mkRat (189535495567) 200000000000))⟩,
    ⟨47, false, ((mkRat (97004896283) 100000000000))⟩,
    ⟨48, false, ((mkRat (744002518133) 1000000000000))⟩,
    ⟨49, false, ((mkRat (7688417971) 10000000000))⟩,
    ⟨78, false, ((mkRat (17121936247) 20000000000))⟩,
    ⟨124, false, ((mkRat (38208297043) 62500000000))⟩,
    ⟨134, false, ((mkRat (131393503911) 200000000000))⟩,
    ⟨147, false, ((mkRat (307676834109) 500000000000))⟩,
    ⟨148, false, ((mkRat (450645175413) 1000000000000))⟩,
    ⟨149, false, ((mkRat (118873792921) 250000000000))⟩,
    ⟨178, false, ((mkRat (343697944041) 500000000000))⟩,
    ⟨234, false, ((mkRat (660499818327) 1000000000000))⟩,
    ⟨238, false, ((mkRat (581796661469) 1000000000000))⟩,
    ⟨348, false, ((mkRat (124343979) 195312500))⟩,
    ⟨478, false, ((mkRat (9869139) 19531250))⟩,
    ⟨468, false, ((mkRat (132323) 500000))⟩,
    ⟨18, true, ((mkRat (214549) 1000000))⟩,
    ⟨123, true, ((mkRat (74367) 500000))⟩,
    ⟨37, true, ((mkRat (73339) 500000))⟩,
    ⟨234, true, ((mkRat (306691) 1000000))⟩,
    ⟨347, true, ((mkRat (68143) 500000))⟩,
    ⟨134, true, ((mkRat (390649) 1000000))⟩,
    ⟨48, true, ((mkRat (221201) 500000))⟩,
    ⟨49, true, ((mkRat (52009) 125000))⟩,
    ⟨346, true, ((mkRat (132387) 1000000))⟩,
    ⟨348, true, ((mkRat (20939) 62500))⟩,
    ⟨349, true, ((mkRat (37353) 250000))⟩,
    ⟨248, true, ((mkRat (136261) 500000))⟩,
    ⟨468, true, ((mkRat (103647) 1000000))⟩,
    ⟨138, true, ((mkRat (284773) 1000000))⟩,
    ⟨489, true, ((mkRat (24279) 250000))⟩,
    ⟨136, true, ((mkRat (94531) 500000))⟩,
    ⟨26, true, ((mkRat (197109) 1000000))⟩,
    ⟨126, true, ((mkRat (30079) 250000))⟩,
    ⟨136, true, ((mkRat (22319) 100000))⟩,
    ⟨247, true, ((mkRat (22791) 62500))⟩,
    ⟨239, true, ((mkRat (143547) 1000000))⟩,
    ⟨79, true, ((mkRat (138257) 500000))⟩,
    ⟨89, true, ((mkRat (204847) 1000000))⟩,
    ⟨189, true, ((mkRat (116157) 1000000))⟩,
    ⟨39, true, ((mkRat (65861) 200000))⟩,
    ⟨38, true, ((mkRat (39197) 62500))⟩,
    ⟨124, true, ((mkRat (76579) 250000))⟩,
    ⟨134, true, ((mkRat (448577) 1000000))⟩,
    ⟨148, true, ((mkRat (289647) 1000000))⟩,
    ⟨238, true, ((mkRat (329547) 1000000))⟩,
    ⟨348, true, ((mkRat (42441) 125000))⟩,
    ⟨139, true, ((mkRat (60019) 250000))⟩,
    ⟨689, true, ((mkRat (52857) 500000))⟩,
    ⟨489, true, ((mkRat (58403) 500000))⟩,
    ⟨239, true, ((mkRat (169403) 1000000))⟩,
    ⟨369, true, ((mkRat (33249) 200000))⟩,
    ⟨126, true, ((mkRat (62559) 500000))⟩,
    ⟨468, true, ((mkRat (10643) 100000))⟩,
    ⟨26, true, ((mkRat (120703) 500000))⟩,
    ⟨36, true, ((mkRat (567287) 1000000))⟩,
    ⟨678, false, ((mkRat (507959) 1000000))⟩,
    ⟨39, false, ((mkRat (7873) 12500))⟩,
    ⟨49, true, ((mkRat (101001) 200000))⟩,
    ⟨39, true, ((mkRat (191363) 500000))⟩,
    ⟨149, false, ((mkRat (58973) 125000))⟩,
    ⟨239, true, ((mkRat (35173) 200000))⟩,
    ⟨47, true, ((mkRat (679543) 1000000))⟩,
    ⟨24, true, ((mkRat (213703) 500000))⟩,
    ⟨38, true, ((mkRat (680573) 1000000))⟩,
    ⟨124, true, ((mkRat (155559) 500000))⟩,
    ⟨138, true, ((mkRat (449233) 1000000))⟩,
    ⟨148, true, ((mkRat (29243) 100000))⟩,
    ⟨238, true, ((mkRat (72373) 200000))⟩,
    ⟨348, true, ((mkRat (179609) 500000))⟩,
    ⟨368, true, ((mkRat (364959) 1000000))⟩,
    ⟨478, true, ((mkRat (151403) 500000))⟩,
    ⟨26, true, ((mkRat (2031) 8000))⟩,
    ⟨123, true, ((mkRat (100741) 500000))⟩,
    ⟨37, true, ((mkRat (152773) 1000000))⟩,
    ⟨234, true, ((mkRat (4969) 12500))⟩,
    ⟨347, true, ((mkRat (22041) 125000))⟩,
    ⟨48, true, ((mkRat (7393) 15625))⟩,
    ⟨346, true, ((mkRat (28393) 200000))⟩,
    ⟨348, true, ((mkRat (191079) 500000))⟩,
    ⟨349, true, ((mkRat (5711) 31250))⟩,
    ⟨248, true, ((mkRat (357921) 1000000))⟩,
    ⟨468, true, ((mkRat (117289) 1000000))⟩,
    ⟨489, true, ((mkRat (33501) 250000))⟩,
    ⟨126, true, ((mkRat (142563) 1000000))⟩,
    ⟨136, true, ((mkRat (31429) 125000))⟩,
    ⟨68, true, ((mkRat (259557) 1000000))⟩,
    ⟨79, true, ((mkRat (2457) 8000))⟩,
    ⟨279, true, ((mkRat (32643) 200000))⟩,
    ⟨189, true, ((mkRat (15749) 100000))⟩,
    ⟨89, true, ((mkRat (26579) 125000))⟩,
    ⟨24, false, ((mkRat (792093) 1000000))⟩,
    ⟨28, false, ((mkRat (157263) 200000))⟩,
    ⟨24, true, ((mkRat (3519) 8000))⟩,
    ⟨37, true, ((mkRat (77507) 500000))⟩,
    ⟨38, true, ((mkRat (344179) 500000))⟩,
    ⟨78, true, ((mkRat (612757) 1000000))⟩,
    ⟨124, true, ((mkRat (328563) 1000000))⟩,
    ⟨134, true, ((mkRat (486397) 1000000))⟩,
    ⟨148, true, ((mkRat (303289) 1000000))⟩,
    ⟨278, true, ((mkRat (69843) 200000))⟩,
    ⟨348, true, ((mkRat (102439) 250000))⟩,
    ⟨139, true, ((mkRat (262081) 1000000))⟩,
    ⟨346, true, ((mkRat (9879) 62500))⟩,
    ⟨368, true, ((mkRat (103887) 250000))⟩,
    ⟨26, true, ((mkRat (130513) 500000))⟩,
    ⟨489, true, ((mkRat (13837) 100000))⟩,
    ⟨239, true, ((mkRat (37891) 200000))⟩,
    ⟨16, true, ((mkRat (93943) 1000000))⟩,
    ⟨126, true, ((mkRat (38567) 250000))⟩,
    ⟨468, true, ((mkRat (5239) 40000))⟩,
    ⟨36, true, ((mkRat (289959) 500000))⟩,
    ⟨346, false, ((mkRat (301249) 1000000))⟩,
    ⟨49, true, ((mkRat (133013) 250000))⟩,
    ⟨39, true, ((mkRat (399259) 1000000))⟩,
    ⟨239, true, ((mkRat (19853) 100000))⟩,
    ⟨24, true, ((mkRat (223513) 500000))⟩,
    ⟨38, true, ((mkRat (704891) 1000000))⟩,
    ⟨48, true, ((mkRat (120883) 250000))⟩,
    ⟨124, true, ((mkRat (85067) 250000))⟩,
    ⟨134, true, ((mkRat (15703) 31250))⟩,
    ⟨138, true, ((mkRat (512571) 1000000))⟩,
    ⟨148, true, ((mkRat (12679) 40000))⟩,
    ⟨238, true, ((mkRat (38453) 100000))⟩,
    ⟨348, true, ((mkRat (207061) 500000))⟩,
    ⟨478, true, ((mkRat (32437) 100000))⟩,
    ⟨26, true, ((mkRat (67709) 250000))⟩,
    ⟨27, true, ((mkRat (133951) 1000000))⟩,
    ⟨47, true, ((mkRat (692533) 1000000))⟩,
    ⟨123, true, ((mkRat (217557) 1000000))⟩,
    ⟨137, true, ((mkRat (76117) 500000))⟩,
    ⟨37, true, ((mkRat (158411) 1000000))⟩,
    ⟨234, true, ((mkRat (425599) 1000000))⟩,
    ⟨236, true, ((mkRat (276087) 1000000))⟩,
    ⟨347, true, ((mkRat (3721) 20000))⟩,
    ⟨48, true, ((mkRat (51637) 100000))⟩,
    ⟨346, true, ((mkRat (161361) 1000000))⟩,
    ⟨348, true, ((mkRat (10407) 25000))⟩,
    ⟨349, true, ((mkRat (193001) 1000000))⟩,
    ⟨248, true, ((mkRat (8419) 20000))⟩,
    ⟨468, true, ((mkRat (68391) 500000))⟩,
    ⟨126, true, ((mkRat (40713) 250000))⟩,
    ⟨489, true, ((mkRat (5763) 40000))⟩,
    ⟨138, true, ((mkRat (107257) 200000))⟩,
    ⟨139, true, ((mkRat (282109) 1000000))⟩,
    ⟨136, true, ((mkRat (51853) 200000))⟩,
    ⟨167, true, ((mkRat (204117) 1000000))⟩,
    ⟨247, true, ((mkRat (229559) 500000))⟩,
    ⟨467, true, ((mkRat (34269) 250000))⟩,
    ⟨79, true, ((mkRat (316991) 1000000))⟩,
    ⟨179, true, ((mkRat (198047) 1000000))⟩,
    ⟨279, true, ((mkRat (89917) 500000))⟩,
    ⟨189, true, ((mkRat (176809) 1000000))⟩,
    ⟨89, true, ((mkRat (54203) 250000))⟩,
    ⟨24, false, ((mkRat (382007) 500000))⟩,
    ⟨28, false, ((mkRat (15273) 20000))⟩,
    ⟨24, true, ((mkRat (114209) 250000))⟩,
    ⟨37, true, ((mkRat (2574) 15625))⟩,
    ⟨38, true, ((mkRat (709071) 1000000))⟩,
    ⟨78, true, ((mkRat (626803) 1000000))⟩,
    ⟨124, true, ((mkRat (87213) 250000))⟩,
    ⟨134, true, ((mkRat (256813) 500000))⟩,
    ⟨138, true, ((mkRat (275959) 500000))⟩,
    ⟨147, true, ((mkRat (434193) 1000000))⟩,
    ⟨148, true, ((mkRat (161391) 500000))⟩,
    ⟨178, true, ((mkRat (29241) 62500))⟩,
    ⟨278, true, ((mkRat (182917) 500000))⟩,
    ⟨348, true, ((mkRat (107519) 250000))⟩,
    ⟨124, false, ((mkRat (574401) 1000000))⟩,
    ⟨234, false, ((mkRat (162787) 250000))⟩,
    ⟨346, true, ((mkRat (167291) 1000000))⟩,
    ⟨368, true, ((mkRat (22009) 50000))⟩,
    ⟨26, true, ((mkRat (69147) 250000))⟩,
    ⟨489, true, ((mkRat (149067) 1000000))⟩,
    ⟨239, true, ((mkRat (100473) 500000))⟩,
    ⟨467, true, ((mkRat (72317) 500000))⟩,
    ⟨16, true, ((mkRat (23763) 250000))⟩,
    ⟨126, true, ((mkRat (168467) 1000000))⟩,
    ⟨468, true, ((mkRat (71537) 500000))⟩,
    ⟨36, true, ((mkRat (584193) 1000000))⟩,
    ⟨67, true, ((mkRat (463211) 1000000))⟩,
    ⟨236, true, ((mkRat (294949) 1000000))⟩,
    ⟨346, false, ((mkRat (59411) 200000))⟩,
    ⟨49, true, ((mkRat (139007) 250000))⟩,
    ⟨149, true, ((mkRat (71491) 200000))⟩,
    ⟨39, true, ((mkRat (204607) 500000))⟩,
    ⟨139, true, ((mkRat (292309) 1000000))⟩,
    ⟨239, true, ((mkRat (20787) 100000))⟩,
    ⟨24, true, ((mkRat (115647) 250000))⟩,
    ⟨38, true, ((mkRat (359513) 500000))⟩,
    ⟨47, true, ((mkRat (140169) 200000))⟩,
    ⟨124, true, ((mkRat (354467) 1000000))⟩,
    ⟨134, true, ((mkRat (129889) 250000))⟩,
    ⟨138, true, ((mkRat (281059) 500000))⟩,
    ⟨148, true, ((mkRat (164537) 500000))⟩,
    ⟨238, true, ((mkRat (39387) 100000))⟩,
    ⟨348, true, ((mkRat (108767) 250000))⟩,
    ⟨478, true, ((mkRat (335067) 1000000))⟩,
    ⟨19, true, ((mkRat (67549) 250000))⟩,
    ⟨26, true, ((mkRat (7049) 25000))⟩,
    ⟨27, true, ((mkRat (7147) 50000))⟩,
    ⟨47, true, ((mkRat (44829) 62500))⟩,
    ⟨18, true, ((mkRat (57209) 200000))⟩,
    ⟨123, true, ((mkRat (226481) 1000000))⟩,
    ⟨137, true, ((mkRat (82033) 500000))⟩,
    ⟨234, true, ((mkRat (87401) 200000))⟩,
    ⟨347, true, ((mkRat (95283) 500000))⟩,
    ⟨48, true, ((mkRat (67101) 125000))⟩,
    ⟨346, true, ((mkRat (4217) 25000))⟩,
    ⟨349, true, ((mkRat (50047) 250000))⟩,
    ⟨248, true, ((mkRat (113409) 250000))⟩,
    ⟨468, true, ((mkRat (146079) 1000000))⟩,
    ⟨126, true, ((mkRat (173509) 1000000))⟩,
    ⟨489, true, ((mkRat (30443) 200000))⟩,
    ⟨136, true, ((mkRat (66013) 250000))⟩,
    ⟨167, true, ((mkRat (42163) 200000))⟩,
    ⟨138, true, ((mkRat (284827) 500000))⟩,
    ⟨139, true, ((mkRat (307479) 1000000))⟩,
    ⟨247, true, ((mkRat (7571) 15625))⟩,
    ⟨467, true, ((mkRat (148229) 1000000))⟩,
    ⟨68, true, ((mkRat (288269) 1000000))⟩,
    ⟨79, true, ((mkRat (322041) 1000000))⟩,
    ⟨179, true, ((mkRat (207181) 1000000))⟩,
    ⟨279, true, ((mkRat (4691) 25000))⟩,
    ⟨189, true, ((mkRat (11629) 62500))⟩,
    ⟨89, true, ((mkRat (223311) 1000000))⟩,
    ⟨24, false, ((mkRat (23519) 31250))⟩,
    ⟨24, true, ((mkRat (11699) 25000))⟩,
    ⟨37, true, ((mkRat (42313) 250000))⟩,
    ⟨38, true, ((mkRat (29021) 40000))⟩,
    ⟨78, true, ((mkRat (39897) 62500))⟩,
    ⟨124, true, ((mkRat (359509) 1000000))⟩,
    ⟨134, true, ((mkRat (131433) 250000))⟩,
    ⟨138, true, ((mkRat (586543) 1000000))⟩,
    ⟨147, true, ((mkRat (113011) 250000))⟩,
    ⟨148, true, ((mkRat (332079) 1000000))⟩,
    ⟨178, true, ((mkRat (97249) 200000))⟩,
    ⟨278, true, ((mkRat (9341) 25000))⟩,
    ⟨348, true, ((mkRat (445403) 1000000))⟩,
    ⟨124, false, ((mkRat (112599) 200000))⟩,
    ⟨234, false, ((mkRat (640491) 1000000))⟩,
    ⟨346, true, ((mkRat (42809) 250000))⟩,
    ⟨368, true, ((mkRat (454159) 1000000))⟩,
    ⟨369, true, ((mkRat (113483) 500000))⟩,
    ⟨26, true, ((mkRat (285133) 1000000))⟩,
    ⟨489, true, ((mkRat (78817) 500000))⟩,
    ⟨689, true, ((mkRat (135307) 1000000))⟩,
    ⟨467, true, ((mkRat (154713) 1000000))⟩,
    ⟨16, true, ((mkRat (9573) 100000))⟩,
    ⟨126, true, ((mkRat (44139) 250000))⟩,
    ⟨468, true, ((mkRat (74803) 500000))⟩,
    ⟨36, true, ((mkRat (146897) 250000))⟩,
    ⟨67, true, ((mkRat (235349) 500000))⟩,
    ⟨236, true, ((mkRat (304471) 1000000))⟩,
    ⟨346, false, ((mkRat (73473) 250000))⟩,
    ⟨49, true, ((mkRat (56941) 100000))⟩,
    ⟨149, true, ((mkRat (367419) 1000000))⟩,
    ⟨39, true, ((mkRat (51887) 125000))⟩,
    ⟨139, true, ((mkRat (154193) 500000))⟩,
    ⟨239, true, ((mkRat (26461) 125000))⟩,
    ⟨24, true, ((mkRat (471133) 1000000))⟩,
    ⟨38, true, ((mkRat (731407) 1000000))⟩,
    ⟨47, true, ((mkRat (718411) 1000000))⟩,
    ⟨124, true, ((mkRat (90639) 250000))⟩,
    ⟨134, true, ((mkRat (16509) 31250))⟩,
    ⟨138, true, ((mkRat (11749) 20000))⟩,
    ⟨147, true, ((mkRat (14329) 31250))⟩,
    ⟨148, true, ((mkRat (167803) 500000))⟩,
    ⟨238, true, ((mkRat (49711) 125000))⟩,
    ⟨348, true, ((mkRat (225411) 500000))⟩,
    ⟨368, true, ((mkRat (455273) 1000000))⟩,
    ⟨478, true, ((mkRat (171817) 500000))⟩,
    ⟨19, true, ((mkRat (138163) 500000))⟩,
    ⟨26, true, ((mkRat (18039) 62500))⟩,
    ⟨27, true, ((mkRat (29633) 200000))⟩,
    ⟨47, true, ((mkRat (91867) 125000))⟩,
    ⟨18, true, ((mkRat (293729) 1000000))⟩,
    ⟨123, true, ((mkRat (23179) 100000))⟩,
    ⟨234, true, ((mkRat (442373) 1000000))⟩,
    ⟨347, true, ((mkRat (96941) 500000))⟩,
    ⟨48, true, ((mkRat (548471) 1000000))⟩,
    ⟨346, true, ((mkRat (171899) 1000000))⟩,
    ⟨349, true, ((mkRat (204763) 1000000))⟩,
    ⟨248, true, ((mkRat (237387) 500000))⟩,
    ⟨467, true, ((mkRat (19473) 125000))⟩,
    ⟨468, true, ((mkRat (151631) 1000000))⟩,
    ⟨126, true, ((mkRat (2811) 15625))⟩,
    ⟨489, true, ((mkRat (32011) 200000))⟩,
    ⟨127, true, ((mkRat (307081) 1000000))⟩,
    ⟨136, true, ((mkRat (268023) 1000000))⟩,
    ⟨167, true, ((mkRat (1727) 8000))⟩,
    ⟨138, true, ((mkRat (74103) 125000))⟩,
    ⟨139, true, ((mkRat (80491) 250000))⟩,
    ⟨247, true, ((mkRat (99673) 200000))⟩,
    ⟨68, true, ((mkRat (293889) 1000000))⟩,
    ⟨79, true, ((mkRat (325553) 1000000))⟩,
    ⟨179, true, ((mkRat (53199) 250000))⟩,
    ⟨279, true, ((mkRat (192069) 1000000))⟩,
    ⟨189, true, ((mkRat (194717) 1000000))⟩,
    ⟨89, true, ((mkRat (114703) 500000))⟩,
    ⟨24, false, ((mkRat (18681) 25000))⟩,
    ⟨24, true, ((mkRat (7416) 15625))⟩,
    ⟨37, true, ((mkRat (21571) 125000))⟩,
    ⟨38, true, ((mkRat (368751) 500000))⟩,
    ⟨39, false, ((mkRat (78159) 125000))⟩,
    ⟨78, true, ((mkRat (647959) 1000000))⟩,
    ⟨124, true, ((mkRat (22869) 62500))⟩,
    ⟨134, true, ((mkRat (266461) 500000))⟩,
    ⟨138, true, ((mkRat (609681) 1000000))⟩,
    ⟨147, true, ((mkRat (464659) 1000000))⟩,
    ⟨148, true, ((mkRat (337631) 1000000))⟩,
    ⟨178, true, ((mkRat (500513) 1000000))⟩,
    ⟨278, true, ((mkRat (378069) 1000000))⟩,
    ⟨348, true, ((mkRat (228909) 500000))⟩,
    ⟨478, true, ((mkRat (69211) 200000))⟩,
    ⟨124, false, ((mkRat (557627) 1000000))⟩,
    ⟨234, false, ((mkRat (39631) 62500))⟩,
    ⟨346, true, ((mkRat (86567) 500000))⟩,
    ⟨368, true, ((mkRat (92641) 200000))⟩,
    ⟨369, true, ((mkRat (115901) 500000))⟩,
    ⟨26, true, ((mkRat (145349) 500000))⟩,
    ⟨489, true, ((mkRat (20581) 125000))⟩,
    ⟨689, true, ((mkRat (140969) 1000000))⟩,
    ⟨467, true, ((mkRat (160611) 1000000))⟩,
    ⟨16, true, ((mkRat (24073) 250000))⟩,
    ⟨126, true, ((mkRat (182089) 1000000))⟩,
    ⟨468, true, ((mkRat (76893) 500000))⟩,
    ⟨36, true, ((mkRat (29503) 50000))⟩,
    ⟨267, true, ((mkRat (180603) 500000))⟩,
    ⟨467, false, ((mkRat (72489) 250000))⟩,
    ⟨49, true, ((mkRat (577279) 1000000))⟩,
    ⟨149, true, ((mkRat (373367) 1000000))⟩,
    ⟨39, true, ((mkRat (104849) 250000))⟩,
    ⟨239, true, ((mkRat (213379) 1000000))⟩,
    ⟨24, true, ((mkRat (238349) 500000))⟩,
    ⟨38, true, ((mkRat (370901) 500000))⟩,
    ⟨124, true, ((mkRat (368089) 1000000))⟩,
    ⟨134, true, ((mkRat (534157) 1000000))⟩,
    ⟨147, true, ((mkRat (234743) 500000))⟩,
    ⟨148, true, ((mkRat (169893) 500000))⟩,
    ⟨238, true, ((mkRat (399379) 1000000))⟩,
    ⟨348, true, ((mkRat (462411) 1000000))⟩,
    ⟨368, true, ((mkRat (465771) 1000000))⟩,
    ⟨478, true, ((mkRat (43831) 125000))⟩,
    ⟨19, true, ((mkRat (280009) 1000000))⟩,
    ⟨26, true, ((mkRat (293121) 1000000))⟩,
    ⟨27, true, ((mkRat (15227) 100000))⟩,
    ⟨47, true, ((mkRat (187139) 250000))⟩,
    ⟨39, true, ((mkRat (84219) 200000))⟩,
    ⟨18, true, ((mkRat (299499) 1000000))⟩,
    ⟨123, true, ((mkRat (234579) 1000000))⟩,
    ⟨234, true, ((mkRat (445203) 1000000))⟩,
    ⟨347, true, ((mkRat (98811) 500000))⟩,
    ⟨48, true, ((mkRat (139037) 250000))⟩,
    ⟨346, true, ((mkRat (86743) 500000))⟩,
    ⟨349, true, ((mkRat (104281) 500000))⟩,
    ⟨248, true, ((mkRat (244671) 500000))⟩,
    ⟨467, true, ((mkRat (20177) 125000))⟩,
    ⟨468, true, ((mkRat (77593) 500000))⟩,
    ⟨126, true, ((mkRat (185091) 1000000))⟩,
    ⟨489, true, ((mkRat (83257) 500000))⟩,
    ⟨127, true, ((mkRat (79013) 250000))⟩,
    ⟨136, true, ((mkRat (271163) 1000000))⟩,
    ⟨167, true, ((mkRat (109973) 500000))⟩,
    ⟨138, true, ((mkRat (610977) 1000000))⟩,
    ⟨139, true, ((mkRat (66317) 200000))⟩,
    ⟨247, true, ((mkRat (507367) 1000000))⟩,
    ⟨68, true, ((mkRat (59521) 200000))⟩,
    ⟨79, true, ((mkRat (328193) 1000000))⟩,
    ⟨179, true, ((mkRat (43383) 200000))⟩,
    ⟨279, true, ((mkRat (97429) 500000))⟩,
    ⟨189, true, ((mkRat (8081) 40000))⟩,
    ⟨89, true, ((mkRat (233483) 1000000))⟩,
    ⟨24, false, ((mkRat (74441) 100000))⟩,
    ⟨24, true, ((mkRat (479121) 1000000))⟩,
    ⟨37, true, ((mkRat (44077) 250000))⟩,
    ⟨38, true, ((mkRat (373789) 500000))⟩,
    ⟨39, false, ((mkRat (124239) 200000))⟩,
    ⟨78, true, ((mkRat (163669) 250000))⟩,
    ⟨124, true, ((mkRat (371091) 1000000))⟩,
    ⟨134, true, ((mkRat (537649) 1000000))⟩,
    ⟨138, true, ((mkRat (62661) 100000))⟩,
    ⟨147, true, ((mkRat (237181) 500000))⟩,
    ⟨148, true, ((mkRat (170593) 500000))⟩,
    ⟨278, true, ((mkRat (190429) 500000))⟩,
    ⟨348, true, ((mkRat (117019) 250000))⟩,
    ⟨478, true, ((mkRat (176257) 500000))⟩,
    ⟨124, false, ((mkRat (554797) 1000000))⟩,
    ⟨234, false, ((mkRat (628909) 1000000))⟩,
    ⟨346, true, ((mkRat (87073) 500000))⟩,
    ⟨368, true, ((mkRat (46993) 100000))⟩,
    ⟨369, true, ((mkRat (47143) 200000))⟩,
    ⟨678, true, ((mkRat (98451) 250000))⟩,
    ⟨679, true, ((mkRat (33777) 250000))⟩,
    ⟨26, true, ((mkRat (147283) 500000))⟩,
    ⟨489, true, ((mkRat (169899) 1000000))⟩,
    ⟨689, true, ((mkRat (144983) 1000000))⟩,
    ⟨467, true, ((mkRat (82283) 500000))⟩,
    ⟨16, true, ((mkRat (96737) 1000000))⟩,
    ⟨126, true, ((mkRat (93187) 500000))⟩,
    ⟨468, true, ((mkRat (1567) 10000))⟩,
    ⟨36, true, ((mkRat (592139) 1000000))⟩,
    ⟨236, true, ((mkRat (62411) 200000))⟩,
    ⟨267, true, ((mkRat (368907) 1000000))⟩,
    ⟨467, false, ((mkRat (18039) 62500))⟩,
    ⟨49, true, ((mkRat (582439) 1000000))⟩,
    ⟨149, true, ((mkRat (37737) 100000))⟩,
    ⟨39, true, ((mkRat (211807) 500000))⟩,
    ⟨239, true, ((mkRat (214597) 1000000))⟩,
    ⟨24, true, ((mkRat (240283) 500000))⟩,
    ⟨38, true, ((mkRat (750097) 1000000))⟩,
    ⟨124, true, ((mkRat (186187) 500000))⟩,
    ⟨134, true, ((mkRat (538309) 1000000))⟩,
    ⟨147, true, ((mkRat (59689) 125000))⟩,
    ⟨148, true, ((mkRat (3427) 10000))⟩,
    ⟨238, true, ((mkRat (400597) 1000000))⟩,
    ⟨348, true, ((mkRat (471461) 1000000))⟩,
    ⟨368, true, ((mkRat (236849) 500000))⟩,
    ⟨478, true, ((mkRat (355899) 1000000))⟩,
    ⟨26, true, ((mkRat (296439) 1000000))⟩,
    ⟨27, true, ((mkRat (78021) 500000))⟩,
    ⟨47, true, ((mkRat (379437) 500000))⟩,
    ⟨39, true, ((mkRat (426841) 1000000))⟩,
    ⟨19, true, ((mkRat (283713) 1000000))⟩,
    ⟨123, true, ((mkRat (59037) 250000))⟩,
    ⟨234, true, ((mkRat (447311) 1000000))⟩,
    ⟨347, true, ((mkRat (20123) 100000))⟩,
    ⟨48, true, ((mkRat (561637) 1000000))⟩,
    ⟨346, true, ((mkRat (174409) 1000000))⟩,
    ⟨349, true, ((mkRat (211779) 1000000))⟩,
    ⟨248, true, ((mkRat (250281) 500000))⟩,
    ⟨467, true, ((mkRat (82547) 500000))⟩,
    ⟨468, true, ((mkRat (78859) 500000))⟩,
    ⟨126, true, ((mkRat (189739) 1000000))⟩,
    ⟨489, true, ((mkRat (171271) 1000000))⟩,
    ⟨127, true, ((mkRat (161357) 500000))⟩,
    ⟨136, true, ((mkRat (273653) 1000000))⟩,
    ⟨167, true, ((mkRat (222967) 1000000))⟩,
    ⟨139, true, ((mkRat (339591) 1000000))⟩,
    ⟨247, true, ((mkRat (128507) 250000))⟩,
    ⟨68, true, ((mkRat (75079) 250000))⟩,
    ⟨368, true, ((mkRat (95223) 200000))⟩,
    ⟨79, true, ((mkRat (330207) 1000000))⟩,
    ⟨179, true, ((mkRat (220231) 1000000))⟩,
    ⟨279, true, ((mkRat (196983) 1000000))⟩,
    ⟨189, true, ((mkRat (207189) 1000000))⟩,
    ⟨89, true, ((mkRat (59171) 250000))⟩,
    ⟨24, false, ((mkRat (371151) 500000))⟩,
    ⟨24, true, ((mkRat (482439) 1000000))⟩,
    ⟨37, true, ((mkRat (44979) 250000))⟩,
    ⟨38, true, ((mkRat (30261) 40000))⟩,
    ⟨39, false, ((mkRat (308997) 500000))⟩,
    ⟨78, true, ((mkRat (659891) 1000000))⟩,
    ⟨124, true, ((mkRat (375739) 1000000))⟩,
    ⟨134, true, ((mkRat (270531) 500000))⟩,
    ⟨138, true, ((mkRat (31989) 50000))⟩,
    ⟨147, true, ((mkRat (481061) 1000000))⟩,
    ⟨148, true, ((mkRat (171859) 500000))⟩,
    ⟨278, true, ((mkRat (382983) 1000000))⟩,
    ⟨348, true, ((mkRat (9521) 20000))⟩,
    ⟨478, true, ((mkRat (357271) 1000000))⟩,
    ⟨124, false, ((mkRat (552689) 1000000))⟩,
    ⟨234, false, ((mkRat (624261) 1000000))⟩,
    ⟨346, true, ((mkRat (34981) 200000))⟩,
    ⟨369, true, ((mkRat (59769) 250000))⟩,
    ⟨678, true, ((mkRat (199203) 500000))⟩,
    ⟨679, true, ((mkRat (67873) 500000))⟩,
    ⟨26, true, ((mkRat (7439) 25000))⟩,
    ⟨489, true, ((mkRat (17401) 100000))⟩,
    ⟨689, true, ((mkRat (148381) 1000000))⟩,
    ⟨467, true, ((mkRat (167441) 1000000))⟩,
    ⟨16, true, ((mkRat (97089) 1000000))⟩,
    ⟨126, true, ((mkRat (189939) 1000000))⟩,
    ⟨468, true, ((mkRat (158897) 1000000))⟩,
    ⟨36, true, ((mkRat (296993) 500000))⟩,
    ⟨236, true, ((mkRat (313663) 1000000))⟩,
    ⟨267, true, ((mkRat (374633) 1000000))⟩,
    ⟨467, false, ((mkRat (143821) 500000))⟩,
    ⟨49, true, ((mkRat (146547) 250000))⟩,
    ⟨149, true, ((mkRat (380381) 1000000))⟩,
    ⟨39, true, ((mkRat (21377) 50000))⟩,
    ⟨239, true, ((mkRat (215601) 1000000))⟩,
    ⟨24, true, ((mkRat (12089) 25000))⟩,
    ⟨38, true, ((mkRat (94653) 125000))⟩,
    ⟨124, true, ((mkRat (375939) 1000000))⟩,
    ⟨134, true, ((mkRat (270779) 500000))⟩,
    ⟨147, true, ((mkRat (30213) 62500))⟩,
    ⟨148, true, ((mkRat (344897) 1000000))⟩,
    ⟨238, true, ((mkRat (401601) 1000000))⟩,
    ⟨348, true, ((mkRat (478789) 1000000))⟩,
    ⟨368, true, ((mkRat (480457) 1000000))⟩,
    ⟨478, true, ((mkRat (36001) 100000))⟩,
    ⟨26, true, ((mkRat (149567) 500000))⟩,
    ⟨27, true, ((mkRat (15931) 100000))⟩,
    ⟨47, true, ((mkRat (383627) 500000))⟩,
    ⟨39, true, ((mkRat (53959) 125000))⟩,
    ⟨19, true, ((mkRat (17921) 62500))⟩,
    ⟨123, true, ((mkRat (47493) 200000))⟩,
    ⟨234, true, ((mkRat (89807) 200000))⟩,
    ⟨238, false, ((mkRat (72079) 125000))⟩,
    ⟨347, true, ((mkRat (204427) 1000000))⟩,
    ⟨48, true, ((mkRat (565847) 1000000))⟩,
    ⟨346, true, ((mkRat (175121) 1000000))⟩,
    ⟨349, true, ((mkRat (214489) 1000000))⟩,
    ⟨248, true, ((mkRat (101943) 200000))⟩,
    ⟨467, true, ((mkRat (41959) 250000))⟩,
    ⟨468, true, ((mkRat (4991) 31250))⟩,
    ⟨126, true, ((mkRat (38643) 200000))⟩,
    ⟨489, true, ((mkRat (175107) 1000000))⟩,
    ⟨127, true, ((mkRat (328051) 1000000))⟩,
    ⟨136, true, ((mkRat (68931) 250000))⟩,
    ⟨167, true, ((mkRat (56343) 250000))⟩,
    ⟨139, true, ((mkRat (5412) 15625))⟩,
    ⟨247, true, ((mkRat (519427) 1000000))⟩,
    ⟨68, true, ((mkRat (75631) 250000))⟩,
    ⟨368, true, ((mkRat (120757) 250000))⟩,
    ⟨79, true, ((mkRat (331863) 1000000))⟩,
    ⟨179, true, ((mkRat (222951) 1000000))⟩,
    ⟨279, true, ((mkRat (99359) 500000))⟩,
    ⟨189, true, ((mkRat (52827) 250000))⟩,
    ⟨89, true, ((mkRat (29933) 125000))⟩,
    ⟨24, false, ((mkRat (370289) 500000))⟩,
    ⟨24, true, ((mkRat (242567) 500000))⟩,
    ⟨37, true, ((mkRat (183113) 1000000))⟩,
    ⟨38, true, ((mkRat (95517) 125000))⟩,
    ⟨39, false, ((mkRat (307607) 500000))⟩,
    ⟨78, true, ((mkRat (664327) 1000000))⟩,
    ⟨124, true, ((mkRat (75843) 200000))⟩,
    ⟨134, true, ((mkRat (108769) 200000))⟩,
    ⟨138, true, ((mkRat (162669) 250000))⟩,
    ⟨147, true, ((mkRat (7597) 15625))⟩,
    ⟨148, true, ((mkRat (21607) 62500))⟩,
    ⟨278, true, ((mkRat (192359) 500000))⟩,
    ⟨348, true, ((mkRat (120649) 250000))⟩,
    ⟨478, true, ((mkRat (361107) 1000000))⟩,
    ⟨124, false, ((mkRat (110193) 200000))⟩,
    ⟨234, false, ((mkRat (124157) 200000))⟩,
    ⟨346, true, ((mkRat (21941) 125000))⟩,
    ⟨369, true, ((mkRat (241901) 1000000))⟩,
    ⟨678, true, ((mkRat (402149) 1000000))⟩,
    ⟨679, true, ((mkRat (136271) 1000000))⟩,
    ⟨26, true, ((mkRat (300079) 1000000))⟩,
    ⟨489, true, ((mkRat (88737) 500000))⟩,
    ⟨689, true, ((mkRat (75871) 500000))⟩,
    ⟨467, true, ((mkRat (33949) 200000))⟩,
    ⟨16, true, ((mkRat (48691) 500000))⟩,
    ⟨468, true, ((mkRat (160683) 1000000))⟩,
    ⟨36, true, ((mkRat (148889) 250000))⟩,
    ⟨236, true, ((mkRat (314999) 1000000))⟩,
    ⟨267, true, ((mkRat (379239) 1000000))⟩,
    ⟨467, false, ((mkRat (5737) 20000))⟩,
    ⟨49, true, ((mkRat (295041) 500000))⟩,
    ⟨149, true, ((mkRat (38307) 100000))⟩,
    ⟨239, true, ((mkRat (216433) 1000000))⟩,
    ⟨24, true, ((mkRat (486079) 1000000))⟩,
    ⟨134, true, ((mkRat (136063) 250000))⟩,
    ⟨147, true, ((mkRat (488117) 1000000))⟩,
    ⟨148, true, ((mkRat (346683) 1000000))⟩,
    ⟨238, true, ((mkRat (402433) 1000000))⟩,
    ⟨348, true, ((mkRat (484963) 1000000))⟩,
    ⟨368, true, ((mkRat (486643) 1000000))⟩,
    ⟨478, true, ((mkRat (181737) 500000))⟩,
    ⟨26, true, ((mkRat (150709) 500000))⟩,
    ⟨27, true, ((mkRat (162127) 1000000))⟩,
    ⟨47, true, ((mkRat (774403) 1000000))⟩,
    ⟨39, true, ((mkRat (435959) 1000000))⟩,
    ⟨19, true, ((mkRat (144691) 500000))⟩,
    ⟨123, true, ((mkRat (238897) 1000000))⟩,
    ⟨234, true, ((mkRat (225237) 500000))⟩,
    ⟨238, false, ((mkRat (286277) 500000))⟩,
    ⟨347, true, ((mkRat (103629) 500000))⟩,
    ⟨48, true, ((mkRat (5693) 10000))⟩,
    ⟨346, true, ((mkRat (175709) 1000000))⟩,
    ⟨349, true, ((mkRat (217031) 1000000))⟩,
    ⟨248, true, ((mkRat (258823) 500000))⟩,
    ⟨467, true, ((mkRat (42517) 250000))⟩,
    ⟨468, true, ((mkRat (161373) 1000000))⟩,
    ⟨126, true, ((mkRat (196021) 1000000))⟩,
    ⟨489, true, ((mkRat (17841) 100000))⟩,
    ⟨127, true, ((mkRat (66513) 200000))⟩,
    ⟨136, true, ((mkRat (17349) 62500))⟩,
    ⟨167, true, ((mkRat (45483) 200000))⟩,
    ⟨139, true, ((mkRat (352191) 1000000))⟩,
    ⟨247, true, ((mkRat (261991) 500000))⟩,
    ⟨68, true, ((mkRat (152221) 500000))⟩,
    ⟨368, true, ((mkRat (488821) 1000000))⟩,
    ⟨79, true, ((mkRat (333377) 1000000))⟩,
    ⟨279, true, ((mkRat (200209) 1000000))⟩,
    ⟨189, true, ((mkRat (107429) 500000))⟩,
    ⟨89, true, ((mkRat (241677) 1000000))⟩,
    ⟨24, false, ((mkRat (739139) 1000000))⟩,
    ⟨24, true, ((mkRat (243709) 500000))⟩,
    ⟨37, true, ((mkRat (23243) 125000))⟩,
    ⟨38, true, ((mkRat (192659) 250000))⟩,
    ⟨39, false, ((mkRat (613001) 1000000))⟩,
    ⟨78, true, ((mkRat (334027) 500000))⟩,
    ⟨124, true, ((mkRat (382021) 1000000))⟩,
    ⟨138, true, ((mkRat (660049) 1000000))⟩,
    ⟨147, true, ((mkRat (490483) 1000000))⟩,
    ⟨148, true, ((mkRat (347373) 1000000))⟩,
    ⟨278, true, ((mkRat (386209) 1000000))⟩,
    ⟨348, true, ((mkRat (488441) 1000000))⟩,
    ⟨478, true, ((mkRat (36441) 100000))⟩,
    ⟨124, false, ((mkRat (274763) 500000))⟩,
    ⟨234, false, ((mkRat (617979) 1000000))⟩,
    ⟨346, true, ((mkRat (176051) 1000000))⟩,
    ⟨369, true, ((mkRat (122149) 500000))⟩,
    ⟨679, true, ((mkRat (136733) 1000000))⟩,
    ⟨26, true, ((mkRat (18889) 62500))⟩,
    ⟨489, true, ((mkRat (18043) 100000))⟩,
    ⟨689, true, ((mkRat (30907) 200000))⟩,
    ⟨467, true, ((mkRat (42921) 250000))⟩,
    ⟨16, true, ((mkRat (48823) 500000))⟩,
    ⟨136, false, ((mkRat (387917) 1000000))⟩,
    ⟨468, true, ((mkRat (16223) 100000))⟩,
    ⟨346, false, ((mkRat (283561) 1000000))⟩,
    ⟨36, true, ((mkRat (298449) 500000))⟩,
    ⟨236, true, ((mkRat (316309) 1000000))⟩,
    ⟨267, true, ((mkRat (191569) 500000))⟩,
    ⟨467, false, ((mkRat (286169) 1000000))⟩,
    ⟨49, true, ((mkRat (296651) 500000))⟩,
    ⟨239, true, ((mkRat (108589) 500000))⟩,
    ⟨24, true, ((mkRat (15257) 31250))⟩,
    ⟨134, true, ((mkRat (109327) 200000))⟩,
    ⟨147, true, ((mkRat (492099) 1000000))⟩,
    ⟨148, true, ((mkRat (34823) 100000))⟩,
    ⟨238, true, ((mkRat (201589) 500000))⟩,
    ⟨348, true, ((mkRat (490461) 1000000))⟩,
    ⟨368, true, ((mkRat (491833) 1000000))⟩,
    ⟨478, true, ((mkRat (36643) 100000))⟩,
    ⟨18, true, ((mkRat (309709) 1000000))⟩,
    ⟨17, true, ((mkRat (175673) 500000))⟩,
    ⟨26, true, ((mkRat (75843) 250000))⟩,
    ⟨47, true, ((mkRat (390251) 500000))⟩,
    ⟨39, true, ((mkRat (439779) 1000000))⟩,
    ⟨123, true, ((mkRat (12007) 50000))⟩,
    ⟨234, true, ((mkRat (451759) 1000000))⟩,
    ⟨238, false, ((mkRat (569213) 1000000))⟩,
    ⟨347, true, ((mkRat (26221) 125000))⟩,
    ⟨48, true, ((mkRat (572313) 1000000))⟩,
    ⟨346, true, ((mkRat (176213) 1000000))⟩,
    ⟨349, true, ((mkRat (43851) 200000))⟩,
    ⟨248, true, ((mkRat (32791) 62500))⟩,
    ⟨467, true, ((mkRat (85979) 500000))⟩,
    ⟨468, true, ((mkRat (10177) 62500))⟩,
    ⟨126, true, ((mkRat (198419) 1000000))⟩,
    ⟨146, false, ((mkRat (175411) 1000000))⟩,
    ⟨489, true, ((mkRat (181241) 1000000))⟩,
    ⟨136, true, ((mkRat (27929) 100000))⟩,
    ⟨167, true, ((mkRat (5729) 25000))⟩,
    ⟨28, true, ((mkRat (219191) 500000))⟩,
    ⟨68, true, ((mkRat (76523) 250000))⟩,
    ⟨79, true, ((mkRat (334767) 1000000))⟩,
    ⟨279, true, ((mkRat (201529) 1000000))⟩,
    ⟨89, true, ((mkRat (243523) 1000000))⟩,
    ⟨13, false, ((mkRat (645491) 1000000))⟩,
    ⟨24, false, ((mkRat (368927) 500000))⟩,
    ⟨24, true, ((mkRat (122343) 250000))⟩,
    ⟨38, true, ((mkRat (388151) 500000))⟩,
    ⟨78, true, ((mkRat (67129) 100000))⟩,
    ⟨124, true, ((mkRat (384419) 1000000))⟩,
    ⟨134, true, ((mkRat (548503) 1000000))⟩,
    ⟨147, true, ((mkRat (247059) 500000))⟩,
    ⟨148, true, ((mkRat (10901) 31250))⟩,
    ⟨278, true, ((mkRat (387529) 1000000))⟩,
    ⟨348, true, ((mkRat (61687) 125000))⟩,
    ⟨478, true, ((mkRat (367241) 1000000))⟩,
    ⟨346, true, ((mkRat (4413) 25000))⟩,
    ⟨678, true, ((mkRat (10203) 25000))⟩,
    ⟨26, true, ((mkRat (60813) 200000))⟩,
    ⟨489, true, ((mkRat (2859) 15625))⟩,
    ⟨16, true, ((mkRat (97887) 1000000))⟩,
    ⟨468, true, ((mkRat (81793) 500000))⟩,
    ⟨36, true, ((mkRat (598067) 1000000))⟩,
    ⟨67, true, ((mkRat (252969) 500000))⟩,
    ⟨236, true, ((mkRat (158729) 500000))⟩,
    ⟨69, true, ((mkRat (352873) 1000000))⟩,
    ⟨149, true, ((mkRat (387269) 1000000))⟩]
theorem ppmp_node_rmmmmpmpmStage0Records_eq : ppmp_node_rmmmmpmpmStage0Records = ppmp_node_rmmmmpmpmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmmmmpmpmStage0Area0_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area1_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area2_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area3_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area4_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area5_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area6_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area7_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area8_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area9_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area10_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area11_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area12_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area13_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area14_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area15_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area16_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (192,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area17_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (204,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area18_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (216,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area19_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (228,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area20_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (240,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area21_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (252,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area22_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (264,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area23_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (276,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area24_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (288,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area25_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (300,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area26_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (312,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area27_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (324,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area28_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (336,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area29_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (348,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area30_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (360,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area31_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (372,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area32_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (384,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area33_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (396,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area34_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (408,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area35_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (420,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area36_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (432,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area37_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (444,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area38_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (456,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area39_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (468,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area40_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (480,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area41_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (492,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area42_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (504,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area43_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (516,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area44_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (528,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area45_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (540,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area46_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (552,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area47_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (564,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area48_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (576,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area49_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (588,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area50_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (600,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area51_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (612,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area52_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (624,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area53_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (636,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area54_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (648,12) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area55_checked :
    ppmp_node_rmmmmpmpmStage0.area.checkSlice .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records (660,3) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Area_checked :
    ppmp_node_rmmmmpmpmStage0.area.check .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmmmmpmpmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 12), (576, 12), (588, 12), (600, 12), (612, 12), (624, 12), (636, 12), (648, 12), (660, 3)] ppmp_node_rmmmmpmpmStage0Records_eq (by decide +kernel) ppmp_node_rmmmmpmpmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmpmpmStage0Area0_checked, ppmp_node_rmmmmpmpmStage0Area1_checked, ppmp_node_rmmmmpmpmStage0Area2_checked, ppmp_node_rmmmmpmpmStage0Area3_checked, ppmp_node_rmmmmpmpmStage0Area4_checked, ppmp_node_rmmmmpmpmStage0Area5_checked, ppmp_node_rmmmmpmpmStage0Area6_checked, ppmp_node_rmmmmpmpmStage0Area7_checked, ppmp_node_rmmmmpmpmStage0Area8_checked, ppmp_node_rmmmmpmpmStage0Area9_checked, ppmp_node_rmmmmpmpmStage0Area10_checked, ppmp_node_rmmmmpmpmStage0Area11_checked, ppmp_node_rmmmmpmpmStage0Area12_checked, ppmp_node_rmmmmpmpmStage0Area13_checked, ppmp_node_rmmmmpmpmStage0Area14_checked, ppmp_node_rmmmmpmpmStage0Area15_checked, ppmp_node_rmmmmpmpmStage0Area16_checked, ppmp_node_rmmmmpmpmStage0Area17_checked, ppmp_node_rmmmmpmpmStage0Area18_checked, ppmp_node_rmmmmpmpmStage0Area19_checked, ppmp_node_rmmmmpmpmStage0Area20_checked, ppmp_node_rmmmmpmpmStage0Area21_checked, ppmp_node_rmmmmpmpmStage0Area22_checked, ppmp_node_rmmmmpmpmStage0Area23_checked, ppmp_node_rmmmmpmpmStage0Area24_checked, ppmp_node_rmmmmpmpmStage0Area25_checked, ppmp_node_rmmmmpmpmStage0Area26_checked, ppmp_node_rmmmmpmpmStage0Area27_checked, ppmp_node_rmmmmpmpmStage0Area28_checked, ppmp_node_rmmmmpmpmStage0Area29_checked, ppmp_node_rmmmmpmpmStage0Area30_checked, ppmp_node_rmmmmpmpmStage0Area31_checked, ppmp_node_rmmmmpmpmStage0Area32_checked, ppmp_node_rmmmmpmpmStage0Area33_checked, ppmp_node_rmmmmpmpmStage0Area34_checked, ppmp_node_rmmmmpmpmStage0Area35_checked, ppmp_node_rmmmmpmpmStage0Area36_checked, ppmp_node_rmmmmpmpmStage0Area37_checked, ppmp_node_rmmmmpmpmStage0Area38_checked, ppmp_node_rmmmmpmpmStage0Area39_checked, ppmp_node_rmmmmpmpmStage0Area40_checked, ppmp_node_rmmmmpmpmStage0Area41_checked, ppmp_node_rmmmmpmpmStage0Area42_checked, ppmp_node_rmmmmpmpmStage0Area43_checked, ppmp_node_rmmmmpmpmStage0Area44_checked, ppmp_node_rmmmmpmpmStage0Area45_checked, ppmp_node_rmmmmpmpmStage0Area46_checked, ppmp_node_rmmmmpmpmStage0Area47_checked, ppmp_node_rmmmmpmpmStage0Area48_checked, ppmp_node_rmmmmpmpmStage0Area49_checked, ppmp_node_rmmmmpmpmStage0Area50_checked, ppmp_node_rmmmmpmpmStage0Area51_checked, ppmp_node_rmmmmpmpmStage0Area52_checked, ppmp_node_rmmmmpmpmStage0Area53_checked, ppmp_node_rmmmmpmpmStage0Area54_checked, ppmp_node_rmmmmpmpmStage0Area55_checked]

theorem ppmp_node_rmmmmpmpmStage0Factors0_checked :
    (listSlice ppmp_node_rmmmmpmpmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Factors1_checked :
    (listSlice ppmp_node_rmmmmpmpmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Factors2_checked :
    (listSlice ppmp_node_rmmmmpmpmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Factors3_checked :
    (listSlice ppmp_node_rmmmmpmpmStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Factors4_checked :
    (listSlice ppmp_node_rmmmmpmpmStage0.coordinate.factors (32,6)).all (CoordinateFactor.check .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records) = true := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Factors_checked : ppmp_node_rmmmmpmpmStage0.coordinate.factors.all (CoordinateFactor.check .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmmmmpmpmStage0Factors0_checked, ppmp_node_rmmmmpmpmStage0Factors1_checked, ppmp_node_rmmmmpmpmStage0Factors2_checked, ppmp_node_rmmmmpmpmStage0Factors3_checked, ppmp_node_rmmmmpmpmStage0Factors4_checked]

def ppmp_node_rmmmmpmpmStage0CutData1 : List Cut := (ppmp_node_rmmmmpmpmStage0.coordinate.updates.drop 0).take 5
def ppmp_node_rmmmmpmpmStage0CutBox1 : Box := [((mkRat (103051) 250000), (mkRat (112543) 125000)), ((mkRat (122343) 250000), (mkRat (368927) 500000)), ((mkRat (26363) 250000), (mkRat (227349) 1000000)), ((mkRat (103283) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (31551) 40000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (99247) 200000), (mkRat (814963) 1000000)), ((mkRat (687049) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]
theorem ppmp_node_rmmmmpmpmStage0Cut1_checked : fastRefineBox (ppmp_node_rmmmmpmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0CutData1 = some ppmp_node_rmmmmpmpmStage0CutBox1 := by
  decide +kernel

def ppmp_node_rmmmmpmpmStage0CutData2 : List Cut := (ppmp_node_rmmmmpmpmStage0.coordinate.updates.drop 5).take 5
def ppmp_node_rmmmmpmpmStage0CutBox2 : Box := [((mkRat (10311) 25000), (mkRat (645491) 1000000)), ((mkRat (122343) 250000), (mkRat (368927) 500000)), ((mkRat (26363) 250000), (mkRat (227349) 1000000)), ((mkRat (103283) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (815193) 1000000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (82237) 125000), (mkRat (814963) 1000000)), ((mkRat (82863) 100000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]
theorem ppmp_node_rmmmmpmpmStage0Cut2_checked : fastRefineBox (ppmp_node_rmmmmpmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmpmStage0CutBox1 ppmp_node_rmmmmpmpmStage0CutData2 = some ppmp_node_rmmmmpmpmStage0CutBox2 := by
  decide +kernel

def ppmp_node_rmmmmpmpmStage0CutData3 : List Cut := (ppmp_node_rmmmmpmpmStage0.coordinate.updates.drop 10).take 5
def ppmp_node_rmmmmpmpmStage0CutBox3 : Box := [((mkRat (10311) 25000), (mkRat (645491) 1000000)), ((mkRat (122343) 250000), (mkRat (589623) 1000000)), ((mkRat (26363) 250000), (mkRat (227349) 1000000)), ((mkRat (36019) 250000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (925771) 1000000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (167183) 250000), (mkRat (814963) 1000000)), ((mkRat (106829) 125000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]
theorem ppmp_node_rmmmmpmpmStage0Cut3_checked : fastRefineBox (ppmp_node_rmmmmpmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmpmStage0CutBox2 ppmp_node_rmmmmpmpmStage0CutData3 = some ppmp_node_rmmmmpmpmStage0CutBox3 := by
  decide +kernel

def ppmp_node_rmmmmpmpmStage0CutData4 : List Cut := (ppmp_node_rmmmmpmpmStage0.coordinate.updates.drop 15).take 5
def ppmp_node_rmmmmpmpmStage0CutBox4 : Box := [((mkRat (10311) 25000), (mkRat (563537) 1000000)), ((mkRat (495981) 1000000), (mkRat (589623) 1000000)), ((mkRat (26363) 250000), (mkRat (227349) 1000000)), ((mkRat (36019) 250000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (925771) 1000000), 1), ((mkRat (386191) 1000000), (mkRat (60797) 100000)), ((mkRat (347873) 500000), (mkRat (814933) 1000000)), ((mkRat (106829) 125000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]
theorem ppmp_node_rmmmmpmpmStage0Cut4_checked : fastRefineBox (ppmp_node_rmmmmpmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmpmStage0CutBox3 ppmp_node_rmmmmpmpmStage0CutData4 = some ppmp_node_rmmmmpmpmStage0CutBox4 := by
  decide +kernel

def ppmp_node_rmmmmpmpmStage0CutData5 : List Cut := (ppmp_node_rmmmmpmpmStage0.coordinate.updates.drop 20).take 5
def ppmp_node_rmmmmpmpmStage0CutBox5 : Box := [((mkRat (10311) 25000), (mkRat (552243) 1000000)), ((mkRat (495981) 1000000), (mkRat (589623) 1000000)), ((mkRat (26363) 250000), (mkRat (227349) 1000000)), ((mkRat (36019) 250000), (mkRat (43327) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (925771) 1000000), 1), ((mkRat (386191) 1000000), (mkRat (22629) 50000)), ((mkRat (371187) 500000), (mkRat (814933) 1000000)), ((mkRat (175087) 200000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]
theorem ppmp_node_rmmmmpmpmStage0Cut5_checked : fastRefineBox (ppmp_node_rmmmmpmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmpmStage0CutBox4 ppmp_node_rmmmmpmpmStage0CutData5 = some ppmp_node_rmmmmpmpmStage0CutBox5 := by
  decide +kernel

def ppmp_node_rmmmmpmpmStage0CutData6 : List Cut := (ppmp_node_rmmmmpmpmStage0.coordinate.updates.drop 25).take 5
def ppmp_node_rmmmmpmpmStage0CutBox6 : Box := [((mkRat (10311) 25000), (mkRat (492257) 1000000)), ((mkRat (495981) 1000000), (mkRat (589623) 1000000)), ((mkRat (26363) 250000), (mkRat (227349) 1000000)), ((mkRat (36019) 250000), (mkRat (43327) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (532477) 1000000)), ((mkRat (463143) 1000000), (mkRat (44747) 50000)), ((mkRat (925771) 1000000), 1), ((mkRat (386191) 1000000), (mkRat (22629) 50000)), ((mkRat (371187) 500000), (mkRat (814933) 1000000)), ((mkRat (37721) 40000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]
theorem ppmp_node_rmmmmpmpmStage0Cut6_checked : fastRefineBox (ppmp_node_rmmmmpmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmpmStage0CutBox5 ppmp_node_rmmmmpmpmStage0CutData6 = some ppmp_node_rmmmmpmpmStage0CutBox6 := by
  decide +kernel

def ppmp_node_rmmmmpmpmStage0CutData7 : List Cut := (ppmp_node_rmmmmpmpmStage0.coordinate.updates.drop 30).take 5
def ppmp_node_rmmmmpmpmStage0CutBox7 : Box := [((mkRat (10311) 25000), (mkRat (492257) 1000000)), ((mkRat (495981) 1000000), (mkRat (589623) 1000000)), ((mkRat (26363) 250000), (mkRat (227349) 1000000)), ((mkRat (36019) 250000), (mkRat (43327) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (85357) 500000), (mkRat (148029) 500000)), ((mkRat (515693) 1000000), (mkRat (54857) 62500)), ((mkRat (925771) 1000000), 1), ((mkRat (386191) 1000000), (mkRat (22629) 50000)), ((mkRat (371187) 500000), (mkRat (814933) 1000000)), ((mkRat (37721) 40000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))]
theorem ppmp_node_rmmmmpmpmStage0Cut7_checked : fastRefineBox (ppmp_node_rmmmmpmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmpmStage0CutBox6 ppmp_node_rmmmmpmpmStage0CutData7 = some ppmp_node_rmmmmpmpmStage0CutBox7 := by
  decide +kernel

def ppmp_node_rmmmmpmpmStage0CutData8 : List Cut := (ppmp_node_rmmmmpmpmStage0.coordinate.updates.drop 35).take 5
def ppmp_node_rmmmmpmpmStage0CutBox8 : Box := [((mkRat (10311) 25000), (mkRat (492257) 1000000)), ((mkRat (495981) 1000000), (mkRat (589623) 1000000)), ((mkRat (26363) 250000), (mkRat (227349) 1000000)), ((mkRat (36019) 250000), (mkRat (43327) 200000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (198853) 1000000), (mkRat (148029) 500000)), ((mkRat (515693) 1000000), (mkRat (378077) 500000)), ((mkRat (925771) 1000000), 1), ((mkRat (386191) 1000000), (mkRat (22629) 50000)), ((mkRat (371187) 500000), (mkRat (814933) 1000000)), ((mkRat (37721) 40000), 1), ((mkRat (650149) 1000000), (mkRat (91511) 125000)), ((mkRat (4463) 10000), (mkRat (727251) 1000000))]
theorem ppmp_node_rmmmmpmpmStage0Cut8_checked : fastRefineBox (ppmp_node_rmmmmpmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmpmStage0CutBox7 ppmp_node_rmmmmpmpmStage0CutData8 = some ppmp_node_rmmmmpmpmStage0CutBox8 := by
  decide +kernel

def ppmp_node_rmmmmpmpmStage0CutData9 : List Cut := (ppmp_node_rmmmmpmpmStage0.coordinate.updates.drop 40).take 5
def ppmp_node_rmmmmpmpmStage0CutBox9 : Box := [((mkRat (10311) 25000), (mkRat (85841) 200000)), ((mkRat (495981) 1000000), (mkRat (589623) 1000000)), ((mkRat (26363) 250000), (mkRat (227349) 1000000)), ((mkRat (36019) 250000), (mkRat (46773) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (198853) 1000000), (mkRat (148029) 500000)), ((mkRat (515693) 1000000), (mkRat (378077) 500000)), ((mkRat (925771) 1000000), 1), ((mkRat (386191) 1000000), (mkRat (22629) 50000)), ((mkRat (371187) 500000), (mkRat (814933) 1000000)), ((mkRat (37721) 40000), 1), ((mkRat (71531) 100000), (mkRat (91511) 125000)), ((mkRat (128323) 200000), (mkRat (355019) 500000))]
theorem ppmp_node_rmmmmpmpmStage0Cut9_checked : fastRefineBox (ppmp_node_rmmmmpmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmpmStage0CutBox8 ppmp_node_rmmmmpmpmStage0CutData9 = some ppmp_node_rmmmmpmpmStage0CutBox9 := by
  decide +kernel

def ppmp_node_rmmmmpmpmStage0CutData10 : List Cut := (ppmp_node_rmmmmpmpmStage0.coordinate.updates.drop 45).take 5
def ppmp_node_rmmmmpmpmStage0CutBox10 : Box := [((mkRat (10311) 25000), (mkRat (85841) 200000)), ((mkRat (495981) 1000000), (mkRat (589623) 1000000)), ((mkRat (26363) 250000), (mkRat (227349) 1000000)), ((mkRat (36019) 250000), (mkRat (46773) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (198853) 1000000), (mkRat (148029) 500000)), ((mkRat (660533) 1000000), (mkRat (378077) 500000)), ((mkRat (925771) 1000000), 1), ((mkRat (386191) 1000000), (mkRat (22629) 50000)), ((mkRat (371187) 500000), (mkRat (14867) 20000)), ((mkRat (37721) 40000), 1), ((mkRat (71531) 100000), (mkRat (91511) 125000)), ((mkRat (20539) 31250), (mkRat (355019) 500000))]
theorem ppmp_node_rmmmmpmpmStage0Cut10_checked : fastRefineBox (ppmp_node_rmmmmpmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmpmStage0CutBox9 ppmp_node_rmmmmpmpmStage0CutData10 = some ppmp_node_rmmmmpmpmStage0CutBox10 := by
  decide +kernel

def ppmp_node_rmmmmpmpmStage0CutData11 : List Cut := (ppmp_node_rmmmmpmpmStage0.coordinate.updates.drop 50).take 5
def ppmp_node_rmmmmpmpmStage0CutBox11 : Box := [((mkRat (10311) 25000), (mkRat (85841) 200000)), ((mkRat (495981) 1000000), (mkRat (589623) 1000000)), ((mkRat (26363) 250000), (mkRat (227349) 1000000)), ((mkRat (36019) 250000), (mkRat (46773) 250000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (198853) 1000000), (mkRat (115369) 500000)), ((mkRat (660533) 1000000), (mkRat (147949) 200000)), ((mkRat (925771) 1000000), 1), ((mkRat (386191) 1000000), (mkRat (22629) 50000)), ((mkRat (371187) 500000), (mkRat (14867) 20000)), ((mkRat (249781) 250000), 1), ((mkRat (365723) 500000), (mkRat (91511) 125000)), ((mkRat (20539) 31250), (mkRat (10283) 15625))]
theorem ppmp_node_rmmmmpmpmStage0Cut11_checked : fastRefineBox (ppmp_node_rmmmmpmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmpmStage0CutBox10 ppmp_node_rmmmmpmpmStage0CutData11 = some ppmp_node_rmmmmpmpmStage0CutBox11 := by
  decide +kernel

theorem ppmp_node_rmmmmpmpmStage0Cuts_checked :
    fastRefineBox (ppmp_node_rmmmmpmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0.coordinate.updates = some ppmp_node_rmmmmpmpmStage0.coordinate.final := by
  let chunks := ppmp_node_rmmmmpmpmStage0CutData1 ++ (ppmp_node_rmmmmpmpmStage0CutData2 ++ (ppmp_node_rmmmmpmpmStage0CutData3 ++ (ppmp_node_rmmmmpmpmStage0CutData4 ++ (ppmp_node_rmmmmpmpmStage0CutData5 ++ (ppmp_node_rmmmmpmpmStage0CutData6 ++ (ppmp_node_rmmmmpmpmStage0CutData7 ++ (ppmp_node_rmmmmpmpmStage0CutData8 ++ (ppmp_node_rmmmmpmpmStage0CutData9 ++ (ppmp_node_rmmmmpmpmStage0CutData10 ++ (ppmp_node_rmmmmpmpmStage0CutData11))))))))))
  have hUpdates : chunks = ppmp_node_rmmmmpmpmStage0.coordinate.updates := by rfl
  have hFinal : ppmp_node_rmmmmpmpmStage0CutBox11 = ppmp_node_rmmmmpmpmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (ppmp_node_rmmmmpmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmpmStage0Input updates = some ppmp_node_rmmmmpmpmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (ppmp_node_rmmmmpmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) ppmp_node_rmmmmpmpmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose ppmp_node_rmmmmpmpmStage0Cut1_checked (fastRefineBox_compose ppmp_node_rmmmmpmpmStage0Cut2_checked (fastRefineBox_compose ppmp_node_rmmmmpmpmStage0Cut3_checked (fastRefineBox_compose ppmp_node_rmmmmpmpmStage0Cut4_checked (fastRefineBox_compose ppmp_node_rmmmmpmpmStage0Cut5_checked (fastRefineBox_compose ppmp_node_rmmmmpmpmStage0Cut6_checked (fastRefineBox_compose ppmp_node_rmmmmpmpmStage0Cut7_checked (fastRefineBox_compose ppmp_node_rmmmmpmpmStage0Cut8_checked (fastRefineBox_compose ppmp_node_rmmmmpmpmStage0Cut9_checked (fastRefineBox_compose ppmp_node_rmmmmpmpmStage0Cut10_checked (ppmp_node_rmmmmpmpmStage0Cut11_checked))))))))))))

theorem ppmp_node_rmmmmpmpmStage0Coordinate_checked :
    ppmp_node_rmmmmpmpmStage0.coordinate.check .ppmp ppmp_node_rmmmmpmpmStage0Input ppmp_node_rmmmmpmpmStage0Facts3 ppmp_node_rmmmmpmpmStage0Records = true := by
  exact CoordinateStage.check_of_parts ppmp_node_rmmmmpmpmStage0Factors_checked ppmp_node_rmmmmpmpmStage0Cuts_checked

theorem ppmp_node_rmmmmpmpmStage0_checked : ppmp_node_rmmmmpmpmStage0.check .ppmp ppmp_node_rmmmmpmpmStage0Input (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  exact Stage.check_of_parts ppmp_node_rmmmmpmpmStage0Signs_checked ppmp_node_rmmmmpmpmStage0Area_checked (ppmp_node_rmmmmpmpmStage0Records_eq ▸ ppmp_node_rmmmmpmpmStage0Coordinate_checked)

theorem ppmp_node_rmmmmpmpmEnd_checked : ppmp_node_rmmmmpmpmEnd.check .ppmp [((mkRat (103051) 250000), (mkRat (112543) 125000)), ((mkRat (204503) 500000), (mkRat (176383) 200000)), ((mkRat (105439) 1000000), (mkRat (227349) 1000000)), ((mkRat (103283) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (31551) 40000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (99247) 200000), (mkRat (814963) 1000000)), ((mkRat (687049) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))] (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  apply CoordinateLeaf.check_of_parts ppmp_node_rmmmmpmpmStage0_checked
  decide +kernel

def ppmp_node_rmmmmpmpm : Branch :=
  .coordinateEnd ppmp_node_rmmmmpmpmEnd

theorem ppmp_node_rmmmmpmpm_checked : ppmp_node_rmmmmpmpm.check .ppmp [((mkRat (103051) 250000), (mkRat (112543) 125000)), ((mkRat (204503) 500000), (mkRat (176383) 200000)), ((mkRat (105439) 1000000), (mkRat (227349) 1000000)), ((mkRat (103283) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (31551) 40000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (99247) 200000), (mkRat (814963) 1000000)), ((mkRat (687049) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))] (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  change ppmp_node_rmmmmpmpmEnd.check .ppmp [((mkRat (103051) 250000), (mkRat (112543) 125000)), ((mkRat (204503) 500000), (mkRat (176383) 200000)), ((mkRat (105439) 1000000), (mkRat (227349) 1000000)), ((mkRat (103283) 1000000), (mkRat (225487) 1000000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (31599) 250000), (mkRat (148177) 250000)), ((mkRat (40419) 125000), (mkRat (44747) 50000)), ((mkRat (31551) 40000), 1), ((mkRat (28999) 100000), (mkRat (60797) 100000)), ((mkRat (99247) 200000), (mkRat (814963) 1000000)), ((mkRat (687049) 1000000), 1), ((mkRat (390893) 1000000), (mkRat (814937) 1000000)), ((mkRat (4463) 10000), (mkRat (217331) 250000))] (Bracket.fact (2, 8, 9) false :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true
  rw [ppmp_node_rmmmmpmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
