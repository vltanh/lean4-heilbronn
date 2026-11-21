module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmpppmmmpppp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpppmmmppppStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-35630285837) 200000000000)),
    .box (0, 3, 9) true ((mkRat (-15088484491) 125000000000)),
    .box (0, 4, 5) false ((mkRat (-7263635703) 40000000000)),
    .box (0, 4, 6) false ((mkRat (-17523419103) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-289561859641) 1000000000000)),
    .box (0, 5, 8) true ((mkRat (-6191111959) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (2771016039) 62500000000)),
    .box (1, 3, 5) false ((mkRat (-1622678527) 62500000000)),
    .box (1, 5, 7) true ((mkRat (-108279426757) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-10176165277) 50000000000)),
    .box (1, 5, 9) true ((mkRat (417424553) 125000000000)),
    .box (2, 6, 7) false ((mkRat (218604059) 15625000000)),
    .box (3, 4, 5) true ((mkRat (-24740283119) 100000000000)),
    .box (3, 5, 8) false ((mkRat (-109760420149) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-10403472809) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-65211838933) 200000000000)),
    .box (4, 5, 9) true ((mkRat (27055045481) 500000000000)),
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 3, 6), [], 8, ((3, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (534986223) 781250000)),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), false),
    .plucker ⟨8, 0, 3, 5, 9⟩ ((0, 8, 9), false),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), false),
    .plucker ⟨8, 1, 3, 5, 9⟩ ((1, 8, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (445989) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (106380418203) 1000000000000))),
    (.floor (0, 1, 7) false, ((mkRat (202238617929) 500000000000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (939024834877) 1000000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 7) false, ((mkRat (719898326803) 1000000000000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (17908240429) 125000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.floor (1, 4, 5) false, ((mkRat (48302448963) 500000000000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (1, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (22929037111) 125000000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (787288867849) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (887293) 1000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (188564846481) 1000000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (887293) 1000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (780855993599) 1000000000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (95482487023) 125000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (887293) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989014235031) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (92423557211) 500000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (392491892207) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (189885859939) 200000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (9495144651) 15625000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (95269894123) 100000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (792027436193) 1000000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (106782568821) 125000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (704394624803) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (69397581801) 100000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (138307263103) 200000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (776217547149) 1000000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (534986223) 781250000)))], #[⟨.relation (.fan (0, 3, 8) 9), [65, 40, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (76343) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [69, 40, 23], ⟨areaIndex (1, 8, 9), false, ((mkRat (482261) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [73, 47, 50], ⟨areaIndex (4, 5, 9), false, ((mkRat (295109) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [6, 3, 0, 10, 64], ⟨areaIndex (0, 1, 5), true, ((mkRat (100757) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [5, 10, 6, 8, 64], ⟨areaIndex (0, 4, 5), true, ((mkRat (98269) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [7, 10, 6, 14, 64], ⟨areaIndex (0, 5, 8), true, ((mkRat (57637) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [37, 79, 41, 5, 70], ⟨areaIndex (0, 4, 6), true, ((mkRat (74963) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [46, 24, 42, 26, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (107371) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [36, 10, 42, 6, 66], ⟨areaIndex (3, 5, 7), true, ((mkRat (74453) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 5, 9⟩), [40, 80, 7, 51, 72], ⟨areaIndex (0, 8, 9), true, ((mkRat (108833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 7⟩), [38, 26, 46, 22, 71], ⟨areaIndex (1, 7, 8), true, ((mkRat (52733) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 5, 9⟩), [40, 28, 22, 51, 72], ⟨areaIndex (1, 8, 9), true, ((mkRat (32713) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 8⟩), [40, 29, 23, 51, 76], ⟨areaIndex (3, 5, 9), true, ((mkRat (21521) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [17, 79, 33, 1, 18, 5, 61], ⟨areaIndex (1, 3, 5), true, ((mkRat (139903) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [20, 14, 30, 7, 21, 12, 59], ⟨areaIndex (3, 6, 7), true, ((mkRat (149113) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 84, 31, 7, 23, 12, 59], ⟨areaIndex (3, 6, 9), true, ((mkRat (64423) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [36, 12, 41, 7, 37, 80, 68], ⟨areaIndex (3, 5, 6), true, ((mkRat (25557) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [7, 31, 40, 2, 84, 20, 75], ⟨areaIndex (1, 6, 8), true, ((mkRat (110759) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 4 5 7), [79, 52, 42, 12, 10, 44, 67], ⟨areaIndex (5, 6, 8), true, ((mkRat (9601) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [79, 54, 10, 48, 8, 51, 73], ⟨areaIndex (0, 8, 9), true, ((mkRat (60471) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [62, 6, 79], ⟨areaIndex (3, 4, 5), false, ((mkRat (699477) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [91, 6, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (62757) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [83, 6, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (167453) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [87, 6, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (58721) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [40, 65, 94], ⟨areaIndex (0, 3, 9), false, ((mkRat (11492) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [44, 81, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (167963) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [45, 81, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (167963) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [15, 94, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (153471) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [89, 20, 30], ⟨areaIndex (1, 3, 7), true, ((mkRat (335113) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [90, 20, 31], ⟨areaIndex (1, 3, 9), true, ((mkRat (157423) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [27, 92, 93], ⟨areaIndex (1, 5, 8), true, ((mkRat (299769) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [37, 91, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (62757) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 90, 53], ⟨areaIndex (3, 6, 8), true, ((mkRat (157423) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [55, 18, 4, 78, 97, 103, 34], ⟨areaIndex (3, 5, 7), true, ((mkRat (6007) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [55, 18, 4, 78, 98, 104, 35], ⟨areaIndex (3, 5, 9), true, ((mkRat (71451) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 3, 7, false⟩, [59, 92, 12, 2, 97, 103, 38], ⟨areaIndex (3, 6, 7), true, ((mkRat (39037) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 9, false⟩, [59, 92, 12, 2, 11, 29, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (7197) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 4, 8, true⟩, [60, 31, 13, 2, 100, 26, 48], ⟨areaIndex (4, 6, 8), true, ((mkRat (7661) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [60, 31, 13, 2, 102, 85, 54], ⟨areaIndex (6, 7, 8), true, ((mkRat (24113) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [62, 106, 79, 6, 62], ⟨areaIndex (0, 4, 5), false, ((mkRat (58223) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 3, false⟩, [62, 106, 79, 6, 56, 19], ⟨areaIndex (1, 3, 5), false, ((mkRat (6013) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 1, 8, false⟩, [62, 106, 79, 6, 59, 69, 26], ⟨areaIndex (1, 5, 8), false, ((mkRat (370949) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [64, 108, 10, 6, 7, 102], ⟨areaIndex (0, 5, 8), true, ((mkRat (23717) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [64, 108, 10, 6, 12, 107, 113], ⟨areaIndex (5, 6, 8), true, ((mkRat (30637) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 3, true⟩, [65, 40, 94, 98, 0, 69], ⟨areaIndex (1, 3, 9), false, ((mkRat (309039) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [65, 40, 94, 98, 1, 19, 26], ⟨areaIndex (1, 4, 9), true, ((mkRat (116693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [99, 109, 11, 6, 1, 19, 120], ⟨areaIndex (1, 4, 5), true, ((mkRat (59757) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 1, false⟩, [67, 47, 15, 101, 57, 58], ⟨areaIndex (0, 1, 9), false, ((mkRat (73247) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [68, 112, 12, 81, 10, 42, 49], ⟨areaIndex (5, 6, 7), true, ((mkRat (99389) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 1, 5, true⟩, [69, 40, 86, 104, 115, 116], ⟨areaIndex (1, 5, 9), false, ((mkRat (127919) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 8, true⟩, [119, 90, 31, 20, 22, 86], ⟨areaIndex (1, 6, 8), true, ((mkRat (7757) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 7, true⟩, [124, 111, 31, 27, 82, 42, 47], ⟨areaIndex (4, 6, 7), true, ((mkRat (7319) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [95, 41, 91, 37, 0, 1, 78], ⟨areaIndex (0, 1, 6), true, ((mkRat (140963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [95, 41, 91, 37, 5, 79], ⟨areaIndex (0, 4, 6), true, ((mkRat (7549) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [95, 41, 91, 37, 71, 72], ⟨areaIndex (3, 6, 8), false, ((mkRat (601383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 3, true⟩, [72, 51, 40, 109, 63, 65], ⟨areaIndex (0, 3, 9), false, ((mkRat (179731) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [72, 51, 40, 109, 96, 9, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (122691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 3, true⟩, [72, 51, 40, 109, 88, 69], ⟨areaIndex (1, 3, 9), false, ((mkRat (605679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 8, true⟩, [72, 51, 40, 109, 22, 105], ⟨areaIndex (1, 8, 9), true, ((mkRat (26729) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [129, 53, 40, 90, 19, 25, 26], ⟨areaIndex (1, 4, 9), true, ((mkRat (121763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [73, 123, 126, 41, 5, 6, 97], ⟨areaIndex (0, 3, 6), true, ((mkRat (338637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [73, 123, 126, 41, 71, 72, 38], ⟨areaIndex (3, 6, 8), false, ((mkRat (74889) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [73, 50, 47, 43, 32, 33, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (51917) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 7, 8, false⟩, [77, 111, 45, 41, 46, 49, 54], ⟨areaIndex (6, 7, 8), true, ((mkRat (122307) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [31, 127, 131], ⟨areaIndex (0, 1, 9), true, ((mkRat (178327) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [109, 6, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (164451) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [112, 128, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (91639) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [110, 20, 30], ⟨areaIndex (1, 3, 7), true, ((mkRat (85537) 250000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [27, 125, 118], ⟨areaIndex (1, 5, 8), true, ((mkRat (16983) 50000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [27, 31, 111], ⟨areaIndex (1, 5, 9), true, ((mkRat (9411) 31250))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 112, 118], ⟨areaIndex (4, 5, 8), true, ((mkRat (84531) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [6, 139, 0, 11, 130], ⟨areaIndex (0, 1, 5), true, ((mkRat (103829) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 8, 9⟩), [22, 31, 20, 133, 132], ⟨areaIndex (1, 6, 8), true, ((mkRat (63541) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [46, 121, 42, 26, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (55241) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [106, 10, 42, 6, 114], ⟨areaIndex (3, 5, 7), true, ((mkRat (80487) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 5, 9⟩), [40, 143, 22, 51, 72], ⟨areaIndex (1, 8, 9), true, ((mkRat (139009) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [20, 102, 30, 7, 142, 12, 59], ⟨areaIndex (3, 6, 7), true, ((mkRat (79981) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 94, 31, 7, 104, 12, 59], ⟨areaIndex (3, 6, 9), true, ((mkRat (134557) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [106, 12, 41, 7, 37, 117, 68], ⟨areaIndex (3, 5, 6), true, ((mkRat (66129) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [149, 6, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (173487) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [151, 20, 30], ⟨areaIndex (1, 3, 7), true, ((mkRat (172981) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [152, 20, 31], ⟨areaIndex (1, 3, 9), true, ((mkRat (320557) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [27, 147, 118], ⟨areaIndex (1, 5, 8), true, ((mkRat (34263) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [37, 153, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (159129) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 152, 53], ⟨areaIndex (3, 6, 8), true, ((mkRat (320557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [55, 18, 4, 146, 140, 156, 137], ⟨areaIndex (3, 5, 9), true, ((mkRat (156021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 9, false⟩, [59, 147, 12, 127, 11, 144, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (11779) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 7, false⟩, [122, 31, 131, 127, 154, 155, 39], ⟨areaIndex (3, 6, 7), true, ((mkRat (83809) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 4, 8, true⟩, [122, 31, 131, 127, 141, 26, 48], ⟨areaIndex (4, 6, 8), true, ((mkRat (31933) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [62, 158, 79, 6, 62], ⟨areaIndex (0, 4, 5), false, ((mkRat (577757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [64, 149, 10, 6, 12, 159, 138], ⟨areaIndex (5, 6, 8), true, ((mkRat (123431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [130, 160, 11, 6, 1, 19, 134], ⟨areaIndex (1, 4, 5), true, ((mkRat (120781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 9, false⟩, [130, 160, 11, 6, 122, 132], ⟨areaIndex (1, 5, 9), false, ((mkRat (621317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [68, 163, 12, 128, 10, 42, 49], ⟨areaIndex (5, 6, 7), true, ((mkRat (7961) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 8, true⟩, [132, 152, 31, 20, 22, 150], ⟨areaIndex (1, 6, 8), true, ((mkRat (25581) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 7, true⟩, [167, 161, 31, 27, 148, 42, 47], ⟨areaIndex (4, 6, 7), true, ((mkRat (186273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 8, true⟩, [167, 161, 31, 27, 26, 145, 48], ⟨areaIndex (4, 6, 8), true, ((mkRat (12969) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 7, 8, false⟩, [167, 161, 31, 27, 85, 49, 54], ⟨areaIndex (6, 7, 8), true, ((mkRat (30801) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [95, 41, 153, 37, 0, 1, 146], ⟨areaIndex (0, 1, 6), true, ((mkRat (141371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [72, 51, 40, 160, 135, 9, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (63017) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 8, true⟩, [72, 51, 40, 160, 22, 157], ⟨areaIndex (1, 8, 9), true, ((mkRat (139409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [136, 53, 40, 152, 19, 25, 26], ⟨areaIndex (1, 4, 9), true, ((mkRat (7617) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [73, 168, 170, 41, 5, 6, 154], ⟨areaIndex (0, 3, 6), true, ((mkRat (5318) 15625))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [31, 173, 174], ⟨areaIndex (0, 1, 9), true, ((mkRat (72081) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [160, 6, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (342021) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [162, 20, 30], ⟨areaIndex (1, 3, 7), true, ((mkRat (176809) 500000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [27, 169, 165], ⟨areaIndex (1, 5, 8), true, ((mkRat (21521) 62500))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [27, 31, 161], ⟨areaIndex (1, 5, 9), true, ((mkRat (30379) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 171, 165], ⟨areaIndex (4, 5, 8), true, ((mkRat (346121) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [6, 178, 0, 11, 130], ⟨areaIndex (0, 1, 5), true, ((mkRat (20863) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 8, 9⟩), [22, 31, 20, 175, 132], ⟨areaIndex (1, 6, 8), true, ((mkRat (127967) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [46, 166, 42, 26, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (22131) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [158, 10, 42, 6, 164], ⟨areaIndex (3, 5, 7), true, ((mkRat (8147) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 5, 9⟩), [40, 181, 22, 51, 72], ⟨areaIndex (1, 8, 9), true, ((mkRat (69819) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 94, 31, 7, 156, 12, 59], ⟨areaIndex (3, 6, 9), true, ((mkRat (67619) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [158, 12, 41, 7, 37, 117, 68], ⟨areaIndex (3, 5, 6), true, ((mkRat (132783) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [187, 6, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (17447) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [189, 20, 31], ⟨areaIndex (1, 3, 9), true, ((mkRat (160619) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [27, 185, 165], ⟨areaIndex (1, 5, 8), true, ((mkRat (172199) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [37, 190, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (318783) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 189, 53], ⟨areaIndex (3, 6, 8), true, ((mkRat (160619) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [55, 18, 4, 184, 179, 192, 137], ⟨areaIndex (3, 5, 9), true, ((mkRat (157651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 9, false⟩, [59, 185, 12, 173, 11, 182, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (23621) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 7, false⟩, [122, 31, 174, 173, 191, 180, 39], ⟨areaIndex (3, 6, 7), true, ((mkRat (170339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [62, 194, 79, 6, 62], ⟨areaIndex (0, 4, 5), false, ((mkRat (36077) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [64, 187, 10, 6, 12, 195, 172], ⟨areaIndex (5, 6, 8), true, ((mkRat (61809) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [130, 196, 11, 6, 1, 19, 176], ⟨areaIndex (1, 4, 5), true, ((mkRat (24159) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 8, true⟩, [132, 189, 31, 20, 22, 188], ⟨areaIndex (1, 6, 8), true, ((mkRat (64001) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 7, true⟩, [167, 197, 31, 27, 186, 42, 47], ⟨areaIndex (4, 6, 7), true, ((mkRat (93157) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 8, true⟩, [167, 197, 31, 27, 26, 183, 48], ⟨areaIndex (4, 6, 8), true, ((mkRat (130887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 7, 8, false⟩, [167, 197, 31, 27, 85, 49, 54], ⟨areaIndex (6, 7, 8), true, ((mkRat (12321) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [95, 41, 190, 37, 0, 1, 184], ⟨areaIndex (0, 1, 6), true, ((mkRat (35359) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [72, 51, 40, 196, 177, 9, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (15783) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 8, true⟩, [72, 51, 40, 196, 22, 193], ⟨areaIndex (1, 8, 9), true, ((mkRat (139647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [73, 168, 203, 41, 5, 6, 191], ⟨areaIndex (0, 3, 6), true, ((mkRat (85147) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [31, 206, 207], ⟨areaIndex (0, 1, 9), true, ((mkRat (3607) 10000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [196, 6, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (343651) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [198, 20, 30], ⟨areaIndex (1, 3, 7), true, ((mkRat (356339) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [27, 202, 200], ⟨areaIndex (1, 5, 8), true, ((mkRat (17231) 50000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [27, 31, 197], ⟨areaIndex (1, 5, 9), true, ((mkRat (60821) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 204, 200], ⟨areaIndex (4, 5, 8), true, ((mkRat (69501) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [6, 210, 0, 11, 130], ⟨areaIndex (0, 1, 5), true, ((mkRat (104353) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 8, 9⟩), [22, 31, 20, 208, 132], ⟨areaIndex (1, 6, 8), true, ((mkRat (128003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [46, 201, 42, 26, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (1729) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [194, 10, 42, 6, 199], ⟨areaIndex (3, 5, 7), true, ((mkRat (163173) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 5, 9⟩), [40, 213, 22, 51, 72], ⟨areaIndex (1, 8, 9), true, ((mkRat (34919) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 94, 31, 7, 192, 12, 59], ⟨areaIndex (3, 6, 9), true, ((mkRat (135319) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [194, 12, 41, 7, 37, 117, 68], ⟨areaIndex (3, 5, 6), true, ((mkRat (26569) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [219, 6, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (349173) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [221, 20, 31], ⟨areaIndex (1, 3, 9), true, ((mkRat (321319) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [37, 222, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (63769) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 221, 53], ⟨areaIndex (3, 6, 8), true, ((mkRat (321319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [55, 18, 4, 216, 211, 224, 137], ⟨areaIndex (3, 5, 9), true, ((mkRat (157853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 9, false⟩, [59, 217, 12, 206, 11, 214, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (59071) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 7, false⟩, [122, 31, 207, 206, 223, 212, 39], ⟨areaIndex (3, 6, 7), true, ((mkRat (4273) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [62, 225, 79, 6, 62], ⟨areaIndex (0, 4, 5), false, ((mkRat (57717) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [64, 219, 10, 6, 12, 226, 205], ⟨areaIndex (5, 6, 8), true, ((mkRat (30907) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 8, true⟩, [132, 221, 31, 20, 22, 220], ⟨areaIndex (1, 6, 8), true, ((mkRat (16001) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 7, true⟩, [167, 228, 31, 27, 218, 42, 47], ⟨areaIndex (4, 6, 7), true, ((mkRat (46579) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 8, true⟩, [167, 228, 31, 27, 26, 215, 48], ⟨areaIndex (4, 6, 8), true, ((mkRat (65547) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 7, 8, false⟩, [167, 228, 31, 27, 85, 49, 54], ⟨areaIndex (6, 7, 8), true, ((mkRat (123211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [95, 41, 222, 37, 0, 1, 216], ⟨areaIndex (0, 1, 6), true, ((mkRat (141441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [72, 51, 40, 227, 209, 9, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (15787) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [73, 168, 233, 41, 5, 6, 223], ⟨areaIndex (0, 3, 6), true, ((mkRat (42577) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [31, 236, 237], ⟨areaIndex (0, 1, 9), true, ((mkRat (360737) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [227, 6, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (343853) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [229, 20, 30], ⟨areaIndex (1, 3, 7), true, ((mkRat (8923) 25000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [27, 31, 228], ⟨areaIndex (1, 5, 9), true, ((mkRat (152071) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 234, 231], ⟨areaIndex (4, 5, 8), true, ((mkRat (173861) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [6, 239, 0, 11, 130], ⟨areaIndex (0, 1, 5), true, ((mkRat (52179) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [225, 10, 42, 6, 230], ⟨areaIndex (3, 5, 7), true, ((mkRat (102) 625))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 94, 31, 7, 224, 12, 59], ⟨areaIndex (3, 6, 9), true, ((mkRat (4229) 31250))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [225, 12, 41, 7, 37, 117, 68], ⟨areaIndex (3, 5, 6), true, ((mkRat (33213) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [245, 6, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (873) 2500))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [246, 20, 31], ⟨areaIndex (1, 3, 9), true, ((mkRat (20083) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [37, 247, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (79713) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 246, 53], ⟨areaIndex (3, 6, 8), true, ((mkRat (20083) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [55, 18, 4, 244, 240, 249, 137], ⟨areaIndex (3, 5, 9), true, ((mkRat (78939) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 9, false⟩, [59, 232, 12, 236, 11, 242, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (118147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 7, false⟩, [122, 31, 237, 236, 248, 241, 39], ⟨areaIndex (3, 6, 7), true, ((mkRat (34207) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [62, 250, 79, 6, 62], ⟨areaIndex (0, 4, 5), false, ((mkRat (577163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [64, 245, 10, 6, 12, 251, 235], ⟨areaIndex (5, 6, 8), true, ((mkRat (12363) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 8, true⟩, [167, 253, 31, 27, 26, 243, 48], ⟨areaIndex (4, 6, 8), true, ((mkRat (131127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [95, 41, 247, 37, 0, 1, 244], ⟨areaIndex (0, 1, 6), true, ((mkRat (70721) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [72, 51, 40, 252, 238, 9, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (1263) 10000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [252, 6, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (171939) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [254, 20, 30], ⟨areaIndex (1, 3, 7), true, ((mkRat (71407) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 257, 256], ⟨areaIndex (4, 5, 8), true, ((mkRat (347757) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [41, 45, 253], ⟨areaIndex (4, 5, 9), true, ((mkRat (304147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [250, 10, 42, 6, 255], ⟨areaIndex (3, 5, 7), true, ((mkRat (163203) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 94, 31, 7, 249, 12, 59], ⟨areaIndex (3, 6, 9), true, ((mkRat (135329) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [250, 12, 41, 7, 37, 117, 68], ⟨areaIndex (3, 5, 6), true, ((mkRat (132853) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [264, 6, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (349203) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [265, 20, 31], ⟨areaIndex (1, 3, 9), true, ((mkRat (321329) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [37, 266, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (318853) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 265, 53], ⟨areaIndex (3, 6, 8), true, ((mkRat (321329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [55, 18, 4, 244, 260, 268, 137], ⟨areaIndex (3, 5, 9), true, ((mkRat (157881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 7, false⟩, [122, 31, 259, 258, 267, 261, 39], ⟨areaIndex (3, 6, 7), true, ((mkRat (171057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [62, 269, 79, 6, 62], ⟨areaIndex (0, 4, 5), false, ((mkRat (288581) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 8, true⟩, [167, 253, 31, 27, 26, 262, 48], ⟨areaIndex (4, 6, 8), true, ((mkRat (32783) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [271, 6, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (343881) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [272, 20, 30], ⟨areaIndex (1, 3, 7), true, ((mkRat (357057) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 274, 256], ⟨areaIndex (4, 5, 8), true, ((mkRat (173881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [269, 10, 42, 6, 273], ⟨areaIndex (3, 5, 7), true, ((mkRat (40801) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [278, 6, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (87301) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [55, 18, 4, 244, 275, 268, 137], ⟨areaIndex (3, 5, 9), true, ((mkRat (78941) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 7, false⟩, [122, 31, 259, 258, 279, 276, 39], ⟨areaIndex (3, 6, 7), true, ((mkRat (171061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 8, true⟩, [167, 253, 31, 27, 26, 277, 48], ⟨areaIndex (4, 6, 8), true, ((mkRat (131133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [73, 168, 233, 41, 5, 6, 279], ⟨areaIndex (0, 3, 6), true, ((mkRat (17031) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [280, 6, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (171941) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [281, 20, 30], ⟨areaIndex (1, 3, 7), true, ((mkRat (357061) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 282, 256], ⟨areaIndex (4, 5, 8), true, ((mkRat (347763) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 285 (1, 3, 7) true, [((mkRat (-357061) 1000000), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 286 (4, 5, 8) true, [((mkRat (-347763) 1000000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 284 (0, 3, 9) true, [((mkRat (-171941) 500000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 263 (4, 5, 9) true, [((mkRat (-304147) 1000000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 270 (3, 6, 8) false, [((mkRat (-321329) 1000000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 233 (4, 6, 7) true, [((mkRat (-46579) 250000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 268 (1, 3, 9) true, [((mkRat (-321329) 1000000), []), (-1, [0]), (1, [0, 12]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.relation (.quad (2, 3, 8, 5) [9] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 10]), (-1, [4, 11]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 47 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 40 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 41 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 31 (1, 6, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 6]), (1, [0, 12]), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.endpoint 283 (0, 3, 6) true, [((mkRat (-17031) 50000), []), (-1, [2, 6]), (1, [7])]⟩],
    [⟨0, 9, true, ((mkRat (230937) 500000))⟩,
    ⟨1, 10, true, ((mkRat (498509) 1000000))⟩,
    ⟨2, 13, true, ((mkRat (393103) 1000000))⟩,
    ⟨3, 12, true, ((mkRat (18803) 40000))⟩,
    ⟨4, 6, false, ((mkRat (6061) 10000))⟩,
    ⟨5, 7, false, ((mkRat (773951) 1000000))⟩,
    ⟨6, 13, true, ((mkRat (473603) 1000000))⟩,
    ⟨7, 4, false, ((mkRat (61719) 100000))⟩,
    ⟨8, 13, false, ((mkRat (169433) 200000))⟩,
    ⟨9, 12, false, ((mkRat (846693) 1000000))⟩,
    ⟨10, 6, true, ((mkRat (48217) 200000))⟩,
    ⟨11, 7, false, ((mkRat (191507) 250000))⟩,
    ⟨12, 7, true, ((mkRat (5717) 15625))⟩,
    ⟨4, 6, false, ((mkRat (37879) 62500))⟩,
    ⟨6, 13, true, ((mkRat (239223) 500000))⟩,
    ⟨9, 12, false, ((mkRat (211511) 250000))⟩,
    ⟨10, 6, true, ((mkRat (242171) 1000000))⟩,
    ⟨11, 7, false, ((mkRat (191471) 250000))⟩,
    ⟨12, 7, true, ((mkRat (183001) 500000))⟩,
    ⟨4, 6, false, ((mkRat (606049) 1000000))⟩,
    ⟨6, 13, true, ((mkRat (119667) 250000))⟩],
    [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (104813) 1000000), (mkRat (286919) 1000000)), ((mkRat (104813) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (61719) 100000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (242171) 1000000), (mkRat (606049) 1000000)), ((mkRat (183001) 500000), (mkRat (191471) 250000)), ((mkRat (453461) 500000), 1), ((mkRat (230937) 500000), (mkRat (880041) 1000000)), ((mkRat (498509) 1000000), (mkRat (880043) 1000000)), ((mkRat (839739) 1000000), 1), ((mkRat (18803) 40000), (mkRat (211511) 250000)), ((mkRat (119667) 250000), (mkRat (169433) 200000))]⟩⟩

def bittt_node_rpmpmmpppmmmppppStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-192115026969) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-58980475391) 250000000000)),
    .box (0, 4, 5) false ((mkRat (-7263635703) 40000000000)),
    .box (0, 4, 6) false ((mkRat (-19851907493) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-58007607139) 200000000000)),
    .box (0, 5, 8) true ((mkRat (-6191111959) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-1090483097) 20000000000)),
    .box (1, 3, 5) false ((mkRat (-336169807) 12500000000)),
    .box (1, 5, 7) true ((mkRat (-109474921309) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-51832107169) 250000000000)),
    .box (1, 5, 9) true ((mkRat (-1337452077) 20000000000)),
    .box (2, 6, 7) false ((mkRat (-13921518703) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-124922450663) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-110514466629) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-42736330677) 500000000000)),
    .box (3, 6, 8) false ((mkRat (8399264847) 200000000000)),
    .box (4, 5, 7) true ((mkRat (-331839134577) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (3559133193) 500000000000)),
    .box (4, 6, 7) true ((mkRat (20485393273) 250000000000)),
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(0, 2, 6), [5], 9, ((2, 6, 9), false)⟩ true ((mkRat (169890878003) 250000000000)),
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (534986223) 781250000)),
    .plucker ⟨8, 0, 3, 5, 9⟩ ((0, 8, 9), false),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), false),
    .plucker ⟨8, 1, 3, 5, 9⟩ ((1, 8, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (445989) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (108005602119) 1000000000000))),
    (.floor (0, 1, 7) false, ((mkRat (202238617929) 500000000000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (939024834877) 1000000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 7) false, ((mkRat (719898326803) 1000000000000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (17908240429) 125000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.floor (1, 4, 5) false, ((mkRat (48302448963) 500000000000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (1, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (22929037111) 125000000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (787288867849) 1000000000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (188564846481) 1000000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (887293) 1000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (780855993599) 1000000000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (187672229723) 250000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (887293) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989014235031) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (92423557211) 500000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (392491892207) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (947749776183) 1000000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (9452519651) 15625000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (475794800219) 500000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (792027436193) 1000000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (106782568821) 125000000000))),
    (.cap (1, 8, 9) false .box, ((mkRat (454962651983) 1000000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (704394624803) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (69397581801) 100000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (138307263103) 200000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (776217547149) 1000000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (534986223) 781250000)))], #[⟨.relation (.fan (0, 3, 8) 9), [64, 40, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (3047) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [6, 3, 0, 10, 63], ⟨areaIndex (0, 1, 5), true, ((mkRat (100757) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [5, 10, 6, 8, 63], ⟨areaIndex (0, 4, 5), true, ((mkRat (98269) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [7, 10, 6, 14, 63], ⟨areaIndex (0, 5, 8), true, ((mkRat (57637) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [37, 77, 41, 5, 70], ⟨areaIndex (0, 4, 6), true, ((mkRat (74963) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [46, 24, 42, 26, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (107371) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [36, 10, 42, 6, 65], ⟨areaIndex (3, 5, 7), true, ((mkRat (74789) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 5, 9⟩), [40, 78, 7, 51, 72], ⟨areaIndex (0, 8, 9), true, ((mkRat (108833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 7⟩), [38, 26, 46, 22, 71], ⟨areaIndex (1, 7, 8), true, ((mkRat (52733) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 5, 9⟩), [40, 28, 22, 51, 72], ⟨areaIndex (1, 8, 9), true, ((mkRat (32713) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 8⟩), [40, 29, 23, 51, 69], ⟨areaIndex (3, 5, 9), true, ((mkRat (57031) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [17, 77, 33, 1, 18, 5, 60], ⟨areaIndex (1, 3, 5), true, ((mkRat (139903) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [20, 14, 30, 7, 21, 12, 58], ⟨areaIndex (3, 6, 7), true, ((mkRat (149113) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 82, 31, 7, 23, 12, 58], ⟨areaIndex (3, 6, 9), true, ((mkRat (64423) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [36, 12, 41, 7, 37, 78, 67], ⟨areaIndex (3, 5, 6), true, ((mkRat (25557) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [7, 31, 40, 2, 82, 20, 75], ⟨areaIndex (1, 6, 8), true, ((mkRat (111201) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 4 5 7), [77, 52, 42, 12, 10, 44, 66], ⟨areaIndex (5, 6, 8), true, ((mkRat (48061) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [77, 54, 10, 48, 8, 51, 73], ⟨areaIndex (0, 8, 9), true, ((mkRat (60471) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [61, 6, 77], ⟨areaIndex (3, 4, 5), false, ((mkRat (699477) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [89, 6, 9], ⟨areaIndex (0, 3, 6), true, ((mkRat (62757) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [81, 6, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (167789) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [85, 6, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (150031) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [40, 64, 92], ⟨areaIndex (0, 3, 9), false, ((mkRat (45863) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [44, 79, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (167963) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [45, 79, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (167963) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [15, 92, 54], ⟨areaIndex (0, 7, 8), true, ((mkRat (153471) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [87, 20, 30], ⟨areaIndex (1, 3, 7), true, ((mkRat (335113) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [88, 20, 31], ⟨areaIndex (1, 3, 9), true, ((mkRat (157423) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [27, 90, 91], ⟨areaIndex (1, 5, 8), true, ((mkRat (300323) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [37, 89, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (62757) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 88, 53], ⟨areaIndex (3, 6, 8), true, ((mkRat (157423) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [55, 18, 4, 76, 95, 101, 34], ⟨areaIndex (3, 5, 7), true, ((mkRat (30051) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [55, 18, 4, 76, 96, 102, 35], ⟨areaIndex (3, 5, 9), true, ((mkRat (28733) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 3, 7, false⟩, [58, 90, 12, 2, 95, 101, 38], ⟨areaIndex (3, 6, 7), true, ((mkRat (7819) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 9, false⟩, [58, 90, 12, 2, 11, 29, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (7197) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 4, 8, true⟩, [59, 31, 13, 2, 98, 26, 48], ⟨areaIndex (4, 6, 8), true, ((mkRat (24619) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [59, 31, 13, 2, 100, 83, 54], ⟨areaIndex (6, 7, 8), true, ((mkRat (15131) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [61, 104, 77, 6, 61], ⟨areaIndex (0, 4, 5), false, ((mkRat (58223) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [63, 106, 10, 6, 7, 100], ⟨areaIndex (0, 5, 8), true, ((mkRat (23717) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [63, 106, 10, 6, 12, 105, 111], ⟨areaIndex (5, 6, 8), true, ((mkRat (24521) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 3, true⟩, [64, 40, 92, 96, 0, 68], ⟨areaIndex (1, 3, 9), false, ((mkRat (617659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [64, 40, 92, 96, 1, 19, 26], ⟨areaIndex (1, 4, 9), true, ((mkRat (23347) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [97, 107, 11, 6, 1, 19, 116], ⟨areaIndex (1, 4, 5), true, ((mkRat (119581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 9, false⟩, [97, 107, 11, 6, 59, 115], ⟨areaIndex (1, 5, 9), false, ((mkRat (63869) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 1, false⟩, [66, 47, 15, 99, 56, 57], ⟨areaIndex (0, 1, 9), false, ((mkRat (73229) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [67, 110, 12, 79, 10, 42, 49], ⟨areaIndex (5, 6, 7), true, ((mkRat (99389) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 8, true⟩, [115, 88, 31, 20, 22, 84], ⟨areaIndex (1, 6, 8), true, ((mkRat (31049) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 7, true⟩, [118, 109, 31, 27, 80, 42, 47], ⟨areaIndex (4, 6, 7), true, ((mkRat (91551) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 7, 8, false⟩, [118, 109, 31, 27, 83, 49, 54], ⟨areaIndex (6, 7, 8), true, ((mkRat (122331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [93, 41, 89, 37, 0, 1, 76], ⟨areaIndex (0, 1, 6), true, ((mkRat (140963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [93, 41, 89, 37, 5, 77], ⟨areaIndex (0, 4, 6), true, ((mkRat (7549) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [93, 41, 89, 37, 71, 72], ⟨areaIndex (3, 6, 8), false, ((mkRat (601383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 3, true⟩, [72, 51, 40, 107, 62, 64], ⟨areaIndex (0, 3, 9), false, ((mkRat (11214) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [72, 51, 40, 107, 94, 9, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (122691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 3, true⟩, [72, 51, 40, 107, 86, 68], ⟨areaIndex (1, 3, 9), false, ((mkRat (605679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 8, true⟩, [72, 51, 40, 107, 22, 103], ⟨areaIndex (1, 8, 9), true, ((mkRat (133719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [126, 53, 40, 88, 19, 25, 26], ⟨areaIndex (1, 4, 9), true, ((mkRat (121763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [73, 120, 122, 41, 5, 6, 95], ⟨areaIndex (0, 3, 6), true, ((mkRat (169359) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [73, 120, 122, 41, 71, 72, 38], ⟨areaIndex (3, 6, 8), false, ((mkRat (74889) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [73, 50, 47, 43, 32, 33, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (51917) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [31, 124, 128], ⟨areaIndex (0, 1, 9), true, ((mkRat (178327) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [107, 6, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (65933) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [110, 125, 12], ⟨areaIndex (0, 4, 8), true, ((mkRat (14683) 40000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [108, 20, 30], ⟨areaIndex (1, 3, 7), true, ((mkRat (17119) 50000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [27, 121, 114], ⟨areaIndex (1, 5, 8), true, ((mkRat (339801) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [27, 31, 109], ⟨areaIndex (1, 5, 9), true, ((mkRat (9411) 31250))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 110, 114], ⟨areaIndex (4, 5, 8), true, ((mkRat (3387) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [6, 135, 0, 11, 127], ⟨areaIndex (0, 1, 5), true, ((mkRat (104007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 8, 9⟩), [22, 31, 20, 130, 129], ⟨areaIndex (1, 6, 8), true, ((mkRat (127093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [46, 117, 42, 26, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (27623) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [104, 10, 42, 6, 112], ⟨areaIndex (3, 5, 7), true, ((mkRat (80487) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 5, 9⟩), [40, 139, 22, 51, 72], ⟨areaIndex (1, 8, 9), true, ((mkRat (34757) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [20, 100, 30, 7, 138, 12, 58], ⟨areaIndex (3, 6, 7), true, ((mkRat (159989) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 92, 31, 7, 102, 12, 58], ⟨areaIndex (3, 6, 9), true, ((mkRat (134557) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [104, 12, 41, 7, 37, 113, 67], ⟨areaIndex (3, 5, 6), true, ((mkRat (66129) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [145, 6, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (173487) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [147, 20, 30], ⟨areaIndex (1, 3, 7), true, ((mkRat (345989) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [148, 20, 31], ⟨areaIndex (1, 3, 9), true, ((mkRat (320557) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [27, 143, 114], ⟨areaIndex (1, 5, 8), true, ((mkRat (171349) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [37, 149, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (159129) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 148, 53], ⟨areaIndex (3, 6, 8), true, ((mkRat (320557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [55, 18, 4, 142, 136, 152, 134], ⟨areaIndex (3, 5, 9), true, ((mkRat (156111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 9, false⟩, [58, 143, 12, 124, 11, 140, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (11779) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 7, false⟩, [119, 31, 128, 124, 150, 151, 39], ⟨areaIndex (3, 6, 7), true, ((mkRat (167641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 4, 8, true⟩, [119, 31, 128, 124, 137, 26, 48], ⟨areaIndex (4, 6, 8), true, ((mkRat (127807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [61, 154, 77, 6, 61], ⟨areaIndex (0, 4, 5), false, ((mkRat (577757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [63, 145, 10, 6, 12, 155, 123], ⟨areaIndex (5, 6, 8), true, ((mkRat (61717) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [127, 156, 11, 6, 1, 19, 131], ⟨areaIndex (1, 4, 5), true, ((mkRat (120829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 9, false⟩, [127, 156, 11, 6, 119, 129], ⟨areaIndex (1, 5, 9), false, ((mkRat (620993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [67, 159, 12, 125, 10, 42, 49], ⟨areaIndex (5, 6, 7), true, ((mkRat (7961) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 8, true⟩, [129, 148, 31, 20, 22, 146], ⟨areaIndex (1, 6, 8), true, ((mkRat (31977) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 7, true⟩, [163, 157, 31, 27, 144, 42, 47], ⟨areaIndex (4, 6, 7), true, ((mkRat (186323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 8, true⟩, [163, 157, 31, 27, 26, 141, 48], ⟨areaIndex (4, 6, 8), true, ((mkRat (32449) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 7, 8, false⟩, [163, 157, 31, 27, 83, 49, 54], ⟨areaIndex (6, 7, 8), true, ((mkRat (123219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [93, 41, 149, 37, 0, 1, 142], ⟨areaIndex (0, 1, 6), true, ((mkRat (28279) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [72, 51, 40, 156, 132, 9, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (31511) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 8, true⟩, [72, 51, 40, 156, 22, 153], ⟨areaIndex (1, 8, 9), true, ((mkRat (69709) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [133, 53, 40, 148, 19, 25, 26], ⟨areaIndex (1, 4, 9), true, ((mkRat (7617) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [73, 164, 166, 41, 5, 6, 150], ⟨areaIndex (0, 3, 6), true, ((mkRat (5318) 15625))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [31, 169, 170], ⟨areaIndex (0, 1, 9), true, ((mkRat (360439) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [156, 6, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (342111) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [158, 20, 30], ⟨areaIndex (1, 3, 7), true, ((mkRat (353641) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [27, 165, 161], ⟨areaIndex (1, 5, 8), true, ((mkRat (172171) 500000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [27, 31, 157], ⟨areaIndex (1, 5, 9), true, ((mkRat (30379) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 167, 161], ⟨areaIndex (4, 5, 8), true, ((mkRat (34623) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [6, 174, 0, 11, 127], ⟨areaIndex (0, 1, 5), true, ((mkRat (52249) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 8, 9⟩), [22, 31, 20, 171, 129], ⟨areaIndex (1, 6, 8), true, ((mkRat (3999) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [46, 162, 42, 26, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (110661) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [154, 10, 42, 6, 160], ⟨areaIndex (3, 5, 7), true, ((mkRat (8147) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 5, 9⟩), [40, 177, 22, 51, 72], ⟨areaIndex (1, 8, 9), true, ((mkRat (139639) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 92, 31, 7, 152, 12, 58], ⟨areaIndex (3, 6, 9), true, ((mkRat (67619) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [154, 12, 41, 7, 37, 113, 67], ⟨areaIndex (3, 5, 6), true, ((mkRat (132783) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [183, 6, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (17447) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [185, 20, 31], ⟨areaIndex (1, 3, 9), true, ((mkRat (160619) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [27, 181, 161], ⟨areaIndex (1, 5, 8), true, ((mkRat (172201) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [37, 186, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (318783) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 185, 53], ⟨areaIndex (3, 6, 8), true, ((mkRat (160619) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [55, 18, 4, 180, 175, 188, 134], ⟨areaIndex (3, 5, 9), true, ((mkRat (78831) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 9, false⟩, [58, 181, 12, 169, 11, 178, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (23621) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 7, false⟩, [119, 31, 170, 169, 187, 176, 39], ⟨areaIndex (3, 6, 7), true, ((mkRat (85183) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [61, 190, 77, 6, 61], ⟨areaIndex (0, 4, 5), false, ((mkRat (36077) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [63, 183, 10, 6, 12, 191, 168], ⟨areaIndex (5, 6, 8), true, ((mkRat (6181) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [127, 192, 11, 6, 1, 19, 172], ⟨areaIndex (1, 4, 5), true, ((mkRat (120843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 8, true⟩, [129, 185, 31, 20, 22, 184], ⟨areaIndex (1, 6, 8), true, ((mkRat (64001) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 7, true⟩, [163, 193, 31, 27, 182, 42, 47], ⟨areaIndex (4, 6, 7), true, ((mkRat (46591) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 8, true⟩, [163, 193, 31, 27, 26, 179, 48], ⟨areaIndex (4, 6, 8), true, ((mkRat (130923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 7, 8, false⟩, [163, 193, 31, 27, 83, 49, 54], ⟨areaIndex (6, 7, 8), true, ((mkRat (61613) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [93, 41, 186, 37, 0, 1, 180], ⟨areaIndex (0, 1, 6), true, ((mkRat (7073) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [72, 51, 40, 192, 173, 9, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (15783) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 8, true⟩, [72, 51, 40, 192, 22, 189], ⟨areaIndex (1, 8, 9), true, ((mkRat (139647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [73, 164, 199, 41, 5, 6, 187], ⟨areaIndex (0, 3, 6), true, ((mkRat (85147) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [31, 202, 203], ⟨areaIndex (0, 1, 9), true, ((mkRat (90181) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [192, 6, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (171831) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [194, 20, 30], ⟨areaIndex (1, 3, 7), true, ((mkRat (178183) 500000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [27, 198, 196], ⟨areaIndex (1, 5, 8), true, ((mkRat (172311) 500000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [27, 31, 193], ⟨areaIndex (1, 5, 9), true, ((mkRat (60821) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 200, 196], ⟨areaIndex (4, 5, 8), true, ((mkRat (347543) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [6, 206, 0, 11, 127], ⟨areaIndex (0, 1, 5), true, ((mkRat (52267) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 8, 9⟩), [22, 31, 20, 204, 129], ⟨areaIndex (1, 6, 8), true, ((mkRat (128003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [46, 197, 42, 26, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (110663) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [190, 10, 42, 6, 195], ⟨areaIndex (3, 5, 7), true, ((mkRat (163173) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 5, 9⟩), [40, 209, 22, 51, 72], ⟨areaIndex (1, 8, 9), true, ((mkRat (139677) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 92, 31, 7, 188, 12, 58], ⟨areaIndex (3, 6, 9), true, ((mkRat (135319) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [190, 12, 41, 7, 37, 113, 67], ⟨areaIndex (3, 5, 6), true, ((mkRat (26569) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [215, 6, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (349173) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [217, 20, 31], ⟨areaIndex (1, 3, 9), true, ((mkRat (321319) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [37, 218, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (63769) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 217, 53], ⟨areaIndex (3, 6, 8), true, ((mkRat (321319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [55, 18, 4, 212, 207, 220, 134], ⟨areaIndex (3, 5, 9), true, ((mkRat (78927) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 9, false⟩, [58, 213, 12, 202, 11, 210, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (59071) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 7, false⟩, [119, 31, 203, 202, 219, 208, 39], ⟨areaIndex (3, 6, 7), true, ((mkRat (2671) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [61, 221, 77, 6, 61], ⟨areaIndex (0, 4, 5), false, ((mkRat (57717) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [63, 215, 10, 6, 12, 222, 201], ⟨areaIndex (5, 6, 8), true, ((mkRat (12363) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 8, true⟩, [129, 217, 31, 20, 22, 216], ⟨areaIndex (1, 6, 8), true, ((mkRat (16001) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 7, true⟩, [163, 224, 31, 27, 214, 42, 47], ⟨areaIndex (4, 6, 7), true, ((mkRat (93183) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 8, true⟩, [163, 224, 31, 27, 26, 211, 48], ⟨areaIndex (4, 6, 8), true, ((mkRat (1639) 12500))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 7, 8, false⟩, [163, 224, 31, 27, 83, 49, 54], ⟨areaIndex (6, 7, 8), true, ((mkRat (123227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [93, 41, 218, 37, 0, 1, 212], ⟨areaIndex (0, 1, 6), true, ((mkRat (28293) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [72, 51, 40, 223, 205, 9, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (15787) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [73, 164, 229, 41, 5, 6, 219], ⟨areaIndex (0, 3, 6), true, ((mkRat (42577) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [31, 232, 233], ⟨areaIndex (0, 1, 9), true, ((mkRat (360761) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [223, 6, 11], ⟨areaIndex (0, 3, 9), true, ((mkRat (171927) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [225, 20, 30], ⟨areaIndex (1, 3, 7), true, ((mkRat (22309) 62500))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [27, 31, 224], ⟨areaIndex (1, 5, 9), true, ((mkRat (152071) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 230, 227], ⟨areaIndex (4, 5, 8), true, ((mkRat (1391) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [6, 235, 0, 11, 127], ⟨areaIndex (0, 1, 5), true, ((mkRat (104539) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [221, 10, 42, 6, 226], ⟨areaIndex (3, 5, 7), true, ((mkRat (102) 625))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 92, 31, 7, 220, 12, 58], ⟨areaIndex (3, 6, 9), true, ((mkRat (4229) 31250))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [221, 12, 41, 7, 37, 113, 67], ⟨areaIndex (3, 5, 6), true, ((mkRat (33213) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [241, 6, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (873) 2500))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [242, 20, 31], ⟨areaIndex (1, 3, 9), true, ((mkRat (20083) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [37, 243, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (79713) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 242, 53], ⟨areaIndex (3, 6, 8), true, ((mkRat (20083) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [55, 18, 4, 240, 236, 245, 134], ⟨areaIndex (3, 5, 9), true, ((mkRat (78939) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 9, false⟩, [58, 228, 12, 232, 11, 238, 51], ⟨areaIndex (5, 6, 9), true, ((mkRat (118147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 7, false⟩, [119, 31, 233, 232, 244, 237, 39], ⟨areaIndex (3, 6, 7), true, ((mkRat (85529) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [61, 246, 77, 6, 61], ⟨areaIndex (0, 4, 5), false, ((mkRat (577163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [63, 241, 10, 6, 12, 247, 231], ⟨areaIndex (5, 6, 8), true, ((mkRat (123631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 8, true⟩, [163, 249, 31, 27, 26, 239, 48], ⟨areaIndex (4, 6, 8), true, ((mkRat (131151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [93, 41, 243, 37, 0, 1, 240], ⟨areaIndex (0, 1, 6), true, ((mkRat (70733) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [72, 51, 40, 248, 234, 9, 12], ⟨areaIndex (0, 6, 9), true, ((mkRat (1263) 10000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [250, 20, 30], ⟨areaIndex (1, 3, 7), true, ((mkRat (178529) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 253, 252], ⟨areaIndex (4, 5, 8), true, ((mkRat (173891) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [246, 10, 42, 6, 251], ⟨areaIndex (3, 5, 7), true, ((mkRat (163203) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 92, 31, 7, 245, 12, 58], ⟨areaIndex (3, 6, 9), true, ((mkRat (135329) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [246, 12, 41, 7, 37, 113, 67], ⟨areaIndex (3, 5, 6), true, ((mkRat (132853) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [258, 6, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (349203) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [259, 20, 31], ⟨areaIndex (1, 3, 9), true, ((mkRat (321329) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [37, 260, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (318853) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 259, 53], ⟨areaIndex (3, 6, 8), true, ((mkRat (321329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 7, false⟩, [119, 31, 255, 254, 261, 256, 39], ⟨areaIndex (3, 6, 7), true, ((mkRat (4277) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [61, 263, 77, 6, 61], ⟨areaIndex (0, 4, 5), false, ((mkRat (288581) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [63, 258, 10, 6, 12, 264, 231], ⟨areaIndex (5, 6, 8), true, ((mkRat (7727) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 8, true⟩, [163, 249, 31, 27, 26, 257, 48], ⟨areaIndex (4, 6, 8), true, ((mkRat (32789) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [265, 20, 30], ⟨areaIndex (1, 3, 7), true, ((mkRat (8927) 25000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 268, 267], ⟨areaIndex (4, 5, 8), true, ((mkRat (86947) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [263, 10, 42, 6, 266], ⟨areaIndex (3, 5, 7), true, ((mkRat (40801) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [271, 6, 10], ⟨areaIndex (0, 3, 7), true, ((mkRat (87301) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 3, 7, false⟩, [119, 31, 255, 254, 272, 269, 39], ⟨areaIndex (3, 6, 7), true, ((mkRat (42771) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 8, true⟩, [163, 249, 31, 27, 26, 270, 48], ⟨areaIndex (4, 6, 8), true, ((mkRat (131157) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [273, 20, 30], ⟨areaIndex (1, 3, 7), true, ((mkRat (89271) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 274, 267], ⟨areaIndex (4, 5, 8), true, ((mkRat (347789) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 275 (1, 3, 7) true, [((mkRat (-89271) 250000), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 276 (4, 5, 8) true, [((mkRat (-347789) 1000000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 40 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 41 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 262 (1, 3, 9) true, [((mkRat (-321329) 1000000), []), (-1, [0]), (1, [0, 12]), (-1, [2, 12]), (1, [13])]⟩],
    [⟨0, 9, true, ((mkRat (461897) 1000000))⟩,
    ⟨1, 10, true, ((mkRat (249269) 500000))⟩,
    ⟨2, 12, false, ((mkRat (423007) 500000))⟩,
    ⟨3, 6, true, ((mkRat (24219) 100000))⟩,
    ⟨4, 13, true, ((mkRat (239339) 500000))⟩],
    [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (104813) 1000000), (mkRat (286919) 1000000)), ((mkRat (104813) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (61719) 100000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (24219) 100000), (mkRat (606049) 1000000)), ((mkRat (183001) 500000), (mkRat (191471) 250000)), ((mkRat (453461) 500000), 1), ((mkRat (461897) 1000000), (mkRat (880041) 1000000)), ((mkRat (249269) 500000), (mkRat (880043) 1000000)), ((mkRat (839739) 1000000), 1), ((mkRat (18803) 40000), (mkRat (423007) 500000)), ((mkRat (239339) 500000), (mkRat (169433) 200000))]⟩⟩

def bittt_node_rpmpmmpppmmmppppEnd : WeightedLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-192115026969) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-117970254567) 500000000000)),
    .box (0, 4, 5) false ((mkRat (-7263635703) 40000000000)),
    .box (0, 4, 6) false ((mkRat (-19856657493) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-58007607139) 200000000000)),
    .box (0, 5, 8) true ((mkRat (-6191111959) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-2726651389) 50000000000)),
    .box (1, 3, 5) false ((mkRat (-336169807) 12500000000)),
    .box (1, 5, 7) true ((mkRat (-27369379807) 125000000000)),
    .box (1, 5, 8) true ((mkRat (-51833828783) 250000000000)),
    .box (1, 5, 9) true ((mkRat (-267515103) 4000000000)),
    .box (2, 6, 7) false ((mkRat (-13921518703) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-124922450663) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-110514466629) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-42739420637) 500000000000)),
    .box (3, 6, 8) false ((mkRat (5247144147) 125000000000)),
    .box (4, 5, 7) true ((mkRat (-41481055257) 125000000000)),
    .box (4, 5, 9) true ((mkRat (889277457) 125000000000)),
    .box (4, 6, 7) true ((mkRat (10241255583) 125000000000)),
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 7), [], 2, ((2, 5, 7), false)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(1, 5, 9), [], 2, ((2, 5, 9), false)⟩ 0 2 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(0, 2, 6), [5], 9, ((2, 6, 9), false)⟩ true ((mkRat (169890878003) 250000000000)),
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (534986223) 781250000)),
    .plucker ⟨8, 0, 3, 5, 9⟩ ((0, 8, 9), false),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), false),
    .plucker ⟨8, 1, 3, 5, 9⟩ ((1, 8, 9), false)], ⟨[(.floor (0, 1, 3) false, ((mkRat (445989) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (10801407591) 100000000000))),
    (.floor (0, 1, 7) false, ((mkRat (202238617929) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (939024834877) 1000000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 7) false, ((mkRat (719898326803) 1000000000000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (17908240429) 125000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.floor (1, 4, 5) false, ((mkRat (48302448963) 500000000000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 8) true [6], ((mkRat (279) 1000))),
    (.cost (1, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (22929037111) 125000000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (787288867849) 1000000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (887293) 1000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (188564846481) 1000000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (887293) 1000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (780855993599) 1000000000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (375331150051) 500000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (887293) 1000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (887293) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989014235031) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (92423557211) 500000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (392491892207) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (473873368303) 500000000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (9452519651) 15625000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (951587189739) 1000000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (792027436193) 1000000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (3536238319) 4000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (193807) 250000))),
    (.cap (1, 3, 8) true .box, ((mkRat (106782568821) 125000000000))),
    (.cap (1, 4, 5) false .box, ((mkRat (411915509979) 1000000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (138085908699) 250000000000))),
    (.cap (1, 8, 9) false .box, ((mkRat (454950470343) 1000000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (81487609593) 125000000000))),
    (.cap (2, 3, 5) true .box, ((mkRat (53316680957) 250000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (548503181663) 1000000000000))),
    (.cap (2, 4, 5) true .box, ((mkRat (9104055227) 15625000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (106782483527) 125000000000))),
    (.cap (2, 7, 8) true .box, ((mkRat (529738774547) 1000000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (704394624803) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (69397581801) 100000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (138307263103) 200000000000))),
    (.cap (3, 7, 8) true .box, ((mkRat (48593422917) 125000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (776217547149) 1000000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (534986223) 781250000))),
    (.cap (5, 7, 8) true .box, ((mkRat (73707440329) 125000000000))),
    (.cap (6, 7, 8) true .box, ((mkRat (11396688323) 25000000000)))], #[⟨.relation (.fan (0, 3, 8) 9), [69, 43, 17], ⟨areaIndex (0, 3, 9), false, ((mkRat (761747) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [71, 50, 16], ⟨areaIndex (0, 4, 9), false, ((mkRat (191397) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 7) 9), [89, 50, 53], ⟨areaIndex (4, 5, 9), false, ((mkRat (295109) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 7⟩), [7, 3, 0, 11, 68], ⟨areaIndex (0, 1, 5), true, ((mkRat (100757) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 7⟩), [6, 11, 7, 9, 68], ⟨areaIndex (0, 4, 5), true, ((mkRat (98269) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 8⟩), [8, 11, 7, 15, 68], ⟨areaIndex (0, 5, 8), true, ((mkRat (57637) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [35, 23, 42, 18, 74], ⟨areaIndex (2, 3, 8), true, ((mkRat (50221) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 97, 44, 6, 85], ⟨areaIndex (0, 4, 6), true, ((mkRat (74963) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [49, 25, 45, 27, 90], ⟨areaIndex (1, 4, 7), true, ((mkRat (107371) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [38, 11, 45, 7, 70], ⟨areaIndex (3, 5, 7), true, ((mkRat (74789) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 5, 9⟩), [43, 98, 8, 54, 87], ⟨areaIndex (0, 8, 9), true, ((mkRat (108833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 4, 7⟩), [42, 27, 49, 23, 86], ⟨areaIndex (1, 7, 8), true, ((mkRat (52733) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 5, 9⟩), [43, 29, 23, 54, 87], ⟨areaIndex (1, 8, 9), true, ((mkRat (32713) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 8⟩), [43, 30, 24, 54, 78], ⟨areaIndex (3, 5, 9), true, ((mkRat (22813) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [18, 97, 34, 1, 19, 6, 64], ⟨areaIndex (1, 3, 5), true, ((mkRat (139903) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 7), [21, 15, 31, 8, 22, 13, 62], ⟨areaIndex (3, 6, 7), true, ((mkRat (149113) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [21, 103, 32, 8, 24, 13, 62], ⟨areaIndex (3, 6, 9), true, ((mkRat (64423) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [38, 13, 44, 8, 39, 98, 72], ⟨areaIndex (3, 5, 6), true, ((mkRat (25557) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [8, 32, 43, 2, 103, 21, 93], ⟨areaIndex (1, 6, 8), true, ((mkRat (111203) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [20, 5, 6, 19, 1, 34, 59], ⟨areaIndex (2, 4, 5), true, ((mkRat (34353) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 4 5 7), [97, 55, 45, 13, 11, 47, 71], ⟨areaIndex (5, 6, 8), true, ((mkRat (48061) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 5 7), [97, 57, 11, 51, 9, 54, 89], ⟨areaIndex (0, 8, 9), true, ((mkRat (60471) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [66, 7, 97], ⟨areaIndex (3, 4, 5), false, ((mkRat (699477) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [110, 7, 10], ⟨areaIndex (0, 3, 6), true, ((mkRat (62757) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [102, 7, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (167789) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 9)), [106, 7, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (60013) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [43, 69, 114], ⟨areaIndex (0, 3, 9), false, ((mkRat (146761) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [47, 100, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (167963) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [48, 100, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (167963) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [16, 114, 57], ⟨areaIndex (0, 7, 8), true, ((mkRat (153471) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [108, 21, 31], ⟨areaIndex (1, 3, 7), true, ((mkRat (335113) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [109, 21, 32], ⟨areaIndex (1, 3, 9), true, ((mkRat (157423) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [28, 111, 113], ⟨areaIndex (1, 5, 8), true, ((mkRat (12013) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [39, 110, 44], ⟨areaIndex (3, 4, 5), true, ((mkRat (62757) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [43, 109, 56], ⟨areaIndex (3, 6, 8), true, ((mkRat (157423) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 7, false⟩, [58, 19, 5, 96, 117, 123, 35], ⟨areaIndex (3, 5, 7), true, ((mkRat (30051) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [58, 19, 5, 96, 118, 124, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (28733) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 9, false⟩, [62, 111, 13, 2, 12, 30, 54], ⟨areaIndex (5, 6, 9), true, ((mkRat (7197) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 4, 8, true⟩, [63, 32, 14, 2, 120, 27, 51], ⟨areaIndex (4, 6, 8), true, ((mkRat (15387) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [63, 32, 14, 2, 122, 104, 57], ⟨areaIndex (6, 7, 8), true, ((mkRat (121049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [66, 126, 97, 7, 66], ⟨areaIndex (0, 4, 5), false, ((mkRat (58223) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 0, 8, true⟩, [68, 128, 11, 7, 8, 122], ⟨areaIndex (0, 5, 8), true, ((mkRat (23717) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [68, 128, 11, 7, 13, 127, 132], ⟨areaIndex (5, 6, 8), true, ((mkRat (61303) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 3, true⟩, [69, 43, 114, 118, 0, 75], ⟨areaIndex (1, 3, 9), false, ((mkRat (617659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [69, 43, 114, 118, 1, 20, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (23347) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [119, 129, 12, 7, 1, 20, 137], ⟨areaIndex (1, 4, 5), true, ((mkRat (119581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 9, false⟩, [119, 129, 12, 7, 63, 136], ⟨areaIndex (1, 5, 9), false, ((mkRat (63867) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 0, 1, false⟩, [71, 50, 16, 121, 60, 61], ⟨areaIndex (0, 1, 9), false, ((mkRat (732289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 4, false⟩, [71, 50, 16, 121, 60, 77], ⟨areaIndex (1, 4, 9), false, ((mkRat (46281) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [72, 131, 13, 100, 11, 45, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (99389) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 8, true⟩, [136, 109, 32, 21, 23, 105], ⟨areaIndex (1, 6, 8), true, ((mkRat (31049) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 7, true⟩, [139, 130, 32, 28, 101, 45, 50], ⟨areaIndex (4, 6, 7), true, ((mkRat (36621) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 7, 8, false⟩, [139, 130, 32, 28, 104, 52, 57], ⟨areaIndex (6, 7, 8), true, ((mkRat (30583) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [115, 44, 110, 39, 0, 1, 96], ⟨areaIndex (0, 1, 6), true, ((mkRat (140963) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [115, 44, 110, 39, 6, 97], ⟨areaIndex (0, 4, 6), true, ((mkRat (7549) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, true⟩, [115, 44, 110, 39, 86, 87], ⟨areaIndex (3, 6, 8), false, ((mkRat (601383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 3, true⟩, [87, 54, 43, 129, 67, 69], ⟨areaIndex (0, 3, 9), false, ((mkRat (358847) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [87, 54, 43, 129, 116, 10, 13], ⟨areaIndex (0, 6, 9), true, ((mkRat (122691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 3, true⟩, [87, 54, 43, 129, 107, 75], ⟨areaIndex (1, 3, 9), false, ((mkRat (605679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 8, true⟩, [87, 54, 43, 129, 23, 125], ⟨areaIndex (1, 8, 9), true, ((mkRat (133719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 2, 3, true⟩, [87, 54, 43, 129, 80, 81], ⟨areaIndex (2, 3, 9), false, ((mkRat (53707) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [148, 56, 43, 109, 20, 26, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (121763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [89, 142, 144, 44, 6, 7, 117], ⟨areaIndex (0, 3, 6), true, ((mkRat (169359) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [89, 142, 144, 44, 86, 87, 42], ⟨areaIndex (3, 6, 8), false, ((mkRat (74889) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 3, false⟩, [89, 53, 50, 46, 33, 34, 35], ⟨areaIndex (2, 3, 9), true, ((mkRat (51917) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 2, 4, false⟩, [89, 53, 50, 46, 112, 83], ⟨areaIndex (2, 4, 9), false, ((mkRat (79137) 125000))⟩⟩,
    ⟨.support (.pentagon ⟨(4, 7, 3, 2, 5), false, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (2, 3, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 5, 7) true [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (2, 4, 7) false .box), ((mkRat (106782483527) 125000000000))⟩, ⟨.seed (.cost (2, 4, 5) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 5, 7) false .box), ((mkRat (302774952021) 500000000000))⟩⟩) ⟨areaIndex (4, 5, 7), areaIndex (2, 4, 5), areaIndex (2, 4, 7), (mkRat (20164) 15625)⟩, [45, 82], ⟨areaIndex (2, 4, 7), true, ((mkRat (190329) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [32, 146, 150], ⟨areaIndex (0, 1, 9), true, ((mkRat (178327) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [129, 7, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (65933) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [131, 147, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (91769) 250000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [28, 143, 135], ⟨areaIndex (1, 5, 8), true, ((mkRat (169901) 500000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [28, 32, 130], ⟨areaIndex (1, 5, 9), true, ((mkRat (9411) 31250))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [44, 131, 135], ⟨areaIndex (4, 5, 8), true, ((mkRat (169351) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [7, 160, 0, 12, 149], ⟨areaIndex (0, 1, 5), true, ((mkRat (104007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 8, 9⟩), [23, 32, 21, 152, 151], ⟨areaIndex (1, 6, 8), true, ((mkRat (127093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [49, 138, 45, 27, 90], ⟨areaIndex (1, 4, 7), true, ((mkRat (27623) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [126, 11, 45, 7, 133], ⟨areaIndex (3, 5, 7), true, ((mkRat (80487) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 5, 9⟩), [43, 163, 23, 54, 87], ⟨areaIndex (1, 8, 9), true, ((mkRat (34757) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [21, 114, 32, 8, 124, 13, 62], ⟨areaIndex (3, 6, 9), true, ((mkRat (134557) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [126, 13, 44, 8, 39, 134, 72], ⟨areaIndex (3, 5, 6), true, ((mkRat (66129) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [169, 7, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (173487) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [171, 21, 32], ⟨areaIndex (1, 3, 9), true, ((mkRat (320557) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [28, 167, 135], ⟨areaIndex (1, 5, 8), true, ((mkRat (342699) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [39, 172, 44], ⟨areaIndex (3, 4, 5), true, ((mkRat (159129) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [43, 171, 56], ⟨areaIndex (3, 6, 8), true, ((mkRat (320557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [58, 19, 5, 166, 161, 174, 157], ⟨areaIndex (3, 5, 9), true, ((mkRat (156111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 9, false⟩, [62, 167, 13, 146, 12, 164, 54], ⟨areaIndex (5, 6, 9), true, ((mkRat (11779) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 4, 8, true⟩, [140, 32, 150, 146, 162, 27, 51], ⟨areaIndex (4, 6, 8), true, ((mkRat (127807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [66, 176, 97, 7, 66], ⟨areaIndex (0, 4, 5), false, ((mkRat (577757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [68, 169, 11, 7, 13, 177, 145], ⟨areaIndex (5, 6, 8), true, ((mkRat (61717) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [149, 178, 12, 7, 1, 20, 154], ⟨areaIndex (1, 4, 5), true, ((mkRat (120829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 9, false⟩, [149, 178, 12, 7, 140, 151], ⟨areaIndex (1, 5, 9), false, ((mkRat (9703) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 7, false⟩, [72, 180, 13, 147, 11, 45, 52], ⟨areaIndex (5, 6, 7), true, ((mkRat (7961) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 8, true⟩, [151, 171, 32, 21, 23, 170], ⟨areaIndex (1, 6, 8), true, ((mkRat (31977) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 7, true⟩, [184, 179, 32, 28, 168, 45, 50], ⟨areaIndex (4, 6, 7), true, ((mkRat (186323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 8, true⟩, [184, 179, 32, 28, 27, 165, 51], ⟨areaIndex (4, 6, 8), true, ((mkRat (32449) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 7, 8, false⟩, [184, 179, 32, 28, 104, 52, 57], ⟨areaIndex (6, 7, 8), true, ((mkRat (123219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [115, 44, 172, 39, 0, 1, 166], ⟨areaIndex (0, 1, 6), true, ((mkRat (28279) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [87, 54, 43, 178, 155, 10, 13], ⟨areaIndex (0, 6, 9), true, ((mkRat (31511) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 8, true⟩, [87, 54, 43, 178, 23, 175], ⟨areaIndex (1, 8, 9), true, ((mkRat (69709) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 1, 4, true⟩, [156, 56, 43, 171, 20, 26, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (7617) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [89, 185, 187, 44, 6, 7, 173], ⟨areaIndex (0, 3, 6), true, ((mkRat (5318) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 4, true⟩, [89, 185, 187, 44, 115, 40], ⟨areaIndex (3, 4, 6), false, ((mkRat (25181) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 3, 8, true⟩, [89, 185, 187, 44, 86, 87, 42], ⟨areaIndex (3, 6, 8), false, ((mkRat (299551) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 4, 9, false⟩, [89, 185, 187, 44, 95, 50], ⟨areaIndex (4, 6, 9), false, ((mkRat (357027) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [32, 190, 191], ⟨areaIndex (0, 1, 9), true, ((mkRat (360439) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [178, 7, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (342111) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [28, 186, 182], ⟨areaIndex (1, 5, 8), true, ((mkRat (172171) 500000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [28, 32, 179], ⟨areaIndex (1, 5, 9), true, ((mkRat (30379) 100000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [196, 43, 56], ⟨areaIndex (3, 6, 9), false, ((mkRat (206551) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [44, 188, 182], ⟨areaIndex (4, 5, 8), true, ((mkRat (34623) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [7, 198, 0, 12, 149], ⟨areaIndex (0, 1, 5), true, ((mkRat (52249) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 8, 9⟩), [23, 32, 21, 192, 151], ⟨areaIndex (1, 6, 8), true, ((mkRat (3999) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [49, 183, 45, 27, 90], ⟨areaIndex (1, 4, 7), true, ((mkRat (110661) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [176, 11, 45, 7, 181], ⟨areaIndex (3, 5, 7), true, ((mkRat (8147) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 5, 9⟩), [43, 200, 23, 54, 87], ⟨areaIndex (1, 8, 9), true, ((mkRat (139639) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [21, 114, 32, 8, 174, 13, 62], ⟨areaIndex (3, 6, 9), true, ((mkRat (67619) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [176, 13, 44, 8, 39, 134, 72], ⟨areaIndex (3, 5, 6), true, ((mkRat (132783) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [207, 7, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (17447) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [209, 21, 32], ⟨areaIndex (1, 3, 9), true, ((mkRat (160619) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [28, 205, 182], ⟨areaIndex (1, 5, 8), true, ((mkRat (172201) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [39, 210, 44], ⟨areaIndex (3, 4, 5), true, ((mkRat (318783) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [43, 209, 56], ⟨areaIndex (3, 6, 8), true, ((mkRat (160619) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [58, 19, 5, 204, 199, 212, 157], ⟨areaIndex (3, 5, 9), true, ((mkRat (78831) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 9, false⟩, [62, 205, 13, 190, 12, 201, 54], ⟨areaIndex (5, 6, 9), true, ((mkRat (23621) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [66, 214, 97, 7, 66], ⟨areaIndex (0, 4, 5), false, ((mkRat (36077) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [68, 207, 11, 7, 13, 215, 189], ⟨areaIndex (5, 6, 8), true, ((mkRat (6181) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 1, 4, true⟩, [149, 216, 12, 7, 1, 20, 193], ⟨areaIndex (1, 4, 5), true, ((mkRat (120843) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 8, true⟩, [151, 209, 32, 21, 23, 208], ⟨areaIndex (1, 6, 8), true, ((mkRat (64001) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 7, true⟩, [184, 217, 32, 28, 206, 45, 50], ⟨areaIndex (4, 6, 7), true, ((mkRat (46591) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 8, true⟩, [184, 217, 32, 28, 27, 203, 51], ⟨areaIndex (4, 6, 8), true, ((mkRat (130923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 7, 8, false⟩, [184, 217, 32, 28, 104, 52, 57], ⟨areaIndex (6, 7, 8), true, ((mkRat (61613) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [115, 44, 210, 39, 0, 1, 204], ⟨areaIndex (0, 1, 6), true, ((mkRat (7073) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [87, 54, 43, 216, 194, 10, 13], ⟨areaIndex (0, 6, 9), true, ((mkRat (15783) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 8, true⟩, [87, 54, 43, 216, 23, 213], ⟨areaIndex (1, 8, 9), true, ((mkRat (139647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [89, 185, 222, 44, 6, 7, 211], ⟨areaIndex (0, 3, 6), true, ((mkRat (85147) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [221, 225, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (181231) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [32, 225, 226], ⟨areaIndex (0, 1, 9), true, ((mkRat (90181) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [216, 7, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (171831) 500000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [28, 221, 219], ⟨areaIndex (1, 5, 8), true, ((mkRat (172311) 500000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [28, 32, 217], ⟨areaIndex (1, 5, 9), true, ((mkRat (60821) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [44, 223, 219], ⟨areaIndex (4, 5, 8), true, ((mkRat (347543) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [7, 230, 0, 12, 149], ⟨areaIndex (0, 1, 5), true, ((mkRat (20907) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 8, 9⟩), [23, 32, 21, 227, 151], ⟨areaIndex (1, 6, 8), true, ((mkRat (128003) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 5, 7, 8⟩), [49, 220, 45, 27, 90], ⟨areaIndex (1, 4, 7), true, ((mkRat (110663) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [214, 11, 45, 7, 218], ⟨areaIndex (3, 5, 7), true, ((mkRat (163173) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 5, 9⟩), [43, 232, 23, 54, 87], ⟨areaIndex (1, 8, 9), true, ((mkRat (139677) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [21, 114, 32, 8, 212, 13, 62], ⟨areaIndex (3, 6, 9), true, ((mkRat (135319) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [214, 13, 44, 8, 39, 134, 72], ⟨areaIndex (3, 5, 6), true, ((mkRat (26569) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [23, 5, 8, 19, 229, 34, 59], ⟨areaIndex (2, 5, 8), true, ((mkRat (183471) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 6 7 8), [224, 97, 122, 44, 13, 45, 90], ⟨areaIndex (0, 6, 7), true, ((mkRat (21413) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [238, 7, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (349173) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [240, 21, 32], ⟨areaIndex (1, 3, 9), true, ((mkRat (321319) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [39, 241, 44], ⟨areaIndex (3, 4, 5), true, ((mkRat (63769) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [43, 240, 56], ⟨areaIndex (3, 6, 8), true, ((mkRat (321319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [58, 19, 5, 235, 231, 245, 157], ⟨areaIndex (3, 5, 9), true, ((mkRat (78927) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 9, false⟩, [62, 236, 13, 225, 12, 233, 54], ⟨areaIndex (5, 6, 9), true, ((mkRat (59071) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [66, 246, 97, 7, 66], ⟨areaIndex (0, 4, 5), false, ((mkRat (57717) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [68, 238, 11, 7, 13, 247, 224], ⟨areaIndex (5, 6, 8), true, ((mkRat (12363) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 5, true⟩, [75, 247, 236, 21, 19, 34, 242], ⟨areaIndex (2, 5, 6), true, ((mkRat (102849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 8, true⟩, [151, 240, 32, 21, 23, 239], ⟨areaIndex (1, 6, 8), true, ((mkRat (16001) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 7, true⟩, [184, 249, 32, 28, 237, 45, 50], ⟨areaIndex (4, 6, 7), true, ((mkRat (93183) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 8, true⟩, [184, 249, 32, 28, 27, 234, 51], ⟨areaIndex (4, 6, 8), true, ((mkRat (1639) 12500))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 7, 8, false⟩, [184, 249, 32, 28, 104, 52, 57], ⟨areaIndex (6, 7, 8), true, ((mkRat (123227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [115, 44, 241, 39, 0, 1, 235], ⟨areaIndex (0, 1, 6), true, ((mkRat (28293) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [87, 54, 43, 248, 228, 10, 13], ⟨areaIndex (0, 6, 9), true, ((mkRat (15787) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 6, 0, 3, false⟩, [89, 185, 254, 44, 6, 7, 244], ⟨areaIndex (0, 3, 6), true, ((mkRat (42577) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [253, 257, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (362473) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [32, 257, 258], ⟨areaIndex (0, 1, 9), true, ((mkRat (360761) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [252, 5, 10], ⟨areaIndex (0, 2, 6), true, ((mkRat (288849) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [248, 7, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (171927) 500000))⟩⟩,
    ⟨.relation (.fan (1, 5, 8) 6), [28, 253, 251], ⟨areaIndex (1, 5, 8), true, ((mkRat (172319) 500000))⟩⟩,
    ⟨.relation (.fan (1, 5, 9) 6), [28, 32, 249], ⟨areaIndex (1, 5, 9), true, ((mkRat (152071) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [44, 255, 251], ⟨areaIndex (4, 5, 8), true, ((mkRat (1391) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [7, 261, 0, 12, 149], ⟨areaIndex (0, 1, 5), true, ((mkRat (5227) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [246, 11, 45, 7, 250], ⟨areaIndex (3, 5, 7), true, ((mkRat (102) 625))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 3, 5, 9⟩), [43, 264, 23, 54, 87], ⟨areaIndex (1, 8, 9), true, ((mkRat (139679) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [21, 114, 32, 8, 245, 13, 62], ⟨areaIndex (3, 6, 9), true, ((mkRat (4229) 31250))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [246, 13, 44, 8, 39, 134, 72], ⟨areaIndex (3, 5, 6), true, ((mkRat (33213) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 8), [23, 5, 8, 19, 260, 34, 59], ⟨areaIndex (2, 5, 8), true, ((mkRat (11467) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [270, 21, 32], ⟨areaIndex (1, 3, 9), true, ((mkRat (20083) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [39, 271, 44], ⟨areaIndex (3, 4, 5), true, ((mkRat (79713) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [43, 270, 56], ⟨areaIndex (3, 6, 8), true, ((mkRat (20083) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [58, 19, 5, 267, 263, 273, 157], ⟨areaIndex (3, 5, 9), true, ((mkRat (78939) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 9, false⟩, [62, 253, 13, 257, 12, 265, 54], ⟨areaIndex (5, 6, 9), true, ((mkRat (118147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [66, 274, 97, 7, 66], ⟨areaIndex (0, 4, 5), false, ((mkRat (577163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [68, 268, 11, 7, 13, 275, 256], ⟨areaIndex (5, 6, 8), true, ((mkRat (123631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 2, 8, true⟩, [75, 275, 253, 21, 73, 99], ⟨areaIndex (2, 6, 8), false, ((mkRat (160073) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 8, true⟩, [184, 277, 32, 28, 27, 266, 51], ⟨areaIndex (4, 6, 8), true, ((mkRat (131151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [115, 44, 271, 39, 0, 1, 267], ⟨areaIndex (0, 1, 6), true, ((mkRat (70733) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [87, 54, 43, 276, 259, 10, 13], ⟨areaIndex (0, 6, 9), true, ((mkRat (1263) 10000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [253, 282, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (181237) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [276, 7, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (171939) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [44, 281, 279], ⟨areaIndex (4, 5, 8), true, ((mkRat (173891) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [44, 48, 277], ⟨areaIndex (4, 5, 9), true, ((mkRat (304147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 7⟩), [274, 11, 45, 7, 278], ⟨areaIndex (3, 5, 7), true, ((mkRat (163203) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [21, 114, 32, 8, 273, 13, 62], ⟨areaIndex (3, 6, 9), true, ((mkRat (135329) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [274, 13, 44, 8, 39, 134, 72], ⟨areaIndex (3, 5, 6), true, ((mkRat (132853) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 7)), [288, 7, 11], ⟨areaIndex (0, 3, 7), true, ((mkRat (349203) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [289, 21, 32], ⟨areaIndex (1, 3, 9), true, ((mkRat (321329) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [39, 290, 44], ⟨areaIndex (3, 4, 5), true, ((mkRat (318853) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [43, 289, 56], ⟨areaIndex (3, 6, 8), true, ((mkRat (321329) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 9, 3, 2, 5) false)) ⟨areaIndex (4, 5, 9), areaIndex (2, 4, 5), areaIndex (2, 4, 9), (mkRat (1023) 1000)⟩, [287, 82], ⟨areaIndex (2, 4, 9), true, ((mkRat (130917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [58, 19, 5, 267, 285, 292, 157], ⟨areaIndex (3, 5, 9), true, ((mkRat (157881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 4, false⟩, [66, 293, 97, 7, 66], ⟨areaIndex (0, 4, 5), false, ((mkRat (288581) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 6, 8, true⟩, [68, 288, 11, 7, 13, 294, 256], ⟨areaIndex (5, 6, 8), true, ((mkRat (7727) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 6, 1, 8, false⟩, [75, 294, 253, 21, 75], ⟨areaIndex (1, 6, 8), false, ((mkRat (109983) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 8, false⟩, [75, 43, 269, 292, 284, 69], ⟨areaIndex (0, 8, 9), false, ((mkRat (89723) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 8, true⟩, [184, 277, 32, 28, 27, 286, 51], ⟨areaIndex (4, 6, 8), true, ((mkRat (32789) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 7, true⟩, [89, 53, 50, 287, 71, 11], ⟨areaIndex (0, 7, 9), false, ((mkRat (453571) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [296, 7, 12], ⟨areaIndex (0, 3, 9), true, ((mkRat (343881) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [44, 301, 298], ⟨areaIndex (4, 5, 8), true, ((mkRat (86947) 250000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 5 7), [112, 291, 45, 4, 159, 7, 66], ⟨areaIndex (2, 5, 7), true, ((mkRat (149571) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 7)), [305, 5, 11], ⟨areaIndex (0, 2, 7), true, ((mkRat (335571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [58, 19, 5, 267, 303, 292, 157], ⟨areaIndex (3, 5, 9), true, ((mkRat (78941) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 9), 6, 4, 8, true⟩, [184, 277, 32, 28, 27, 304, 51], ⟨areaIndex (4, 6, 8), true, ((mkRat (131157) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [43, 307, 54], ⟨areaIndex (3, 5, 8), true, ((mkRat (171941) 500000))⟩⟩]⟩, .unit ⟨[.physical ⟨.order, [(1, [0]), (-1, [1])]⟩,
    .endpoint 2 true,
    .endpoint 3 true,
    .endpoint 5 false,
    .endpoint 6 true,
    .endpoint 7 true,
    .endpoint 9 true,
    .endpoint 10 false,
    .endpoint 12 false,
    .endpoint 13 false,
    .physical ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    .physical ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    .endpoint 0 true,
    .endpoint 1 true,
    .endpoint 8 false,
    .physical ⟨.endpoint 282 (0, 1, 6) false, [((mkRat (-70733) 500000), []), (1, [0, 6])]⟩,
    .endpoint 11 false,
    .physical ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    .endpoint 1 false,
    .endpoint 4 true,
    .endpoint 8 true,
    .physical ⟨.endpoint 5 (0, 2, 5) true, [((mkRat (-93) 1000), []), (1, [1, 5])]⟩,
    .physical ⟨.endpoint 306 (0, 2, 7) true, [((mkRat (-335571) 1000000), []), (1, [1, 9])]⟩,
    .physical ⟨.endpoint 7 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    .endpoint 9 false,
    .physical ⟨.endpoint 297 (0, 4, 5) false, [((mkRat (288581) 500000), []), (1, [3, 5]), (-1, [4])]⟩,
    .physical ⟨.endpoint 11 (0, 5, 7) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    .endpoint 0 false,
    .endpoint 7 false,
    .endpoint 10 true,
    .endpoint 13 true,
    .physical ⟨.endpoint 13 (0, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    .endpoint 3 false,
    .endpoint 6 false,
    .endpoint 12 true,
    .physical ⟨.endpoint 283 (0, 6, 9) false, [((mkRat (-1263) 10000), []), (-1, [6, 13]), (1, [7, 12])]⟩,
    .physical ⟨.endpoint 16 (0, 7, 9) true, [((mkRat (-93) 1000), []), (1, [8, 13]), (-1, [9, 12])]⟩,
    .endpoint 5 true,
    .physical ⟨.endpoint 300 (0, 8, 9) false, [((mkRat (89723) 200000), []), (1, [10, 13]), (-1, [11, 12])]⟩,
    .physical ⟨.endpoint 19 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    .physical ⟨.endpoint 21 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    .endpoint 2 false,
    .endpoint 11 true,
    .physical ⟨.endpoint 23 (1, 3, 8) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 10]), (-1, [2, 10]), (1, [11])]⟩,
    .physical ⟨.endpoint 76 (1, 4, 5) false, [((mkRat (411915509979) 1000000000000), []), (-1, [0, 3]), (1, [0, 4]), (1, [3, 5]), (-1, [4])]⟩,
    .physical ⟨.endpoint 27 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    .physical ⟨.endpoint 141 (1, 4, 9) false, [((mkRat (46281) 100000), []), (-1, [0, 3]), (1, [0, 12]), (1, [3, 13]), (-1, [12])]⟩,
    .physical ⟨.endpoint 31 (1, 6, 7) true, [((mkRat (-93) 1000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    .physical ⟨.endpoint 32 (1, 6, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 6]), (1, [0, 12]), (1, [6, 13]), (-1, [7, 12])]⟩,
    .endpoint 4 false,
    .physical ⟨.endpoint 34 (2, 3, 5) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    .physical ⟨.endpoint 153 (2, 3, 9) true, [((mkRat (53707) 125000), []), (-1, [1, 2]), (1, [1, 13]), (1, [2, 12]), (-1, [13])]⟩,
    .physical ⟨.endpoint 158 (2, 4, 9) false, [((mkRat (79137) 125000), []), (1, [1]), (-1, [1, 13]), (1, [3, 13]), (-1, [12])]⟩,
    .physical ⟨.endpoint 84 (2, 7, 8) true, [((mkRat (529738774547) 1000000000000), []), (-1, [1, 9]), (1, [1, 11]), (-1, [8, 11]), (1, [9, 10])]⟩,
    .physical ⟨.endpoint 202 (3, 6, 9) false, [((mkRat (206551) 500000), []), (-1, [2, 6]), (1, [2, 12]), (1, [6, 13]), (1, [7]), (-1, [7, 12]), (-1, [13])]⟩,
    .physical ⟨.endpoint 43 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    .physical ⟨.endpoint 44 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    .physical ⟨.endpoint 45 (4, 5, 7) true, [((mkRat (-347) 500), []), (1, [3, 5]), (-1, [3, 9]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8])]⟩,
    .physical ⟨.endpoint 197 (4, 6, 9) true, [((mkRat (357027) 1000000), []), (-1, [3, 7]), (1, [3, 13]), (1, [6]), (-1, [6, 13]), (1, [7, 12]), (-1, [12])]⟩,
    .physical ⟨.endpoint 50 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    .physical ⟨.endpoint 51 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    .physical ⟨.endpoint 53 (5, 7, 9) true, [((mkRat (-93) 1000), []), (1, [4, 9]), (-1, [4, 13]), (-1, [5, 8]), (1, [5, 12]), (1, [8, 13]), (-1, [9, 12])]⟩,
    .physical ⟨.endpoint 54 (5, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [4, 13]), (1, [5, 10]), (-1, [5, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    .physical ⟨.endpoint 56 (6, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [6, 13]), (1, [7, 10]), (-1, [7, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    .physical ⟨.endpoint 57 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    .physical ⟨.relation (.quad (0, 3, 7, 1) [5, 6] false), [((mkRat (-93) 125), []), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    .physical ⟨.relation (.quad (0, 7, 8, 4) [6, 9] false), [((mkRat (-93) 125), []), (-1, [3, 11]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    .physical ⟨.relation (.quad (2, 8, 4, 5) [6] true), [((mkRat (-449) 1000), []), (-1, [1, 5]), (1, [1, 11]), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [10])]⟩,
    .physical ⟨.relation (.quad (3, 7, 8, 4) [9] true), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    .physical ⟨.relation (.quad (4, 5, 7, 8) [6, 9] false), [((mkRat (-93) 125), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 9]), (-1, [5, 8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    .physical ⟨.relation (.quad (5, 7, 8, 6) [9] true), [((mkRat (-449) 1000), []), (-1, [4, 7]), (1, [4, 9]), (1, [5, 6]), (-1, [5, 8]), (-1, [6, 11]), (1, [7, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    .physical ⟨.relation (.contact 1), [(1, [0, 1]), (-1, [1, 2])]⟩,
    .envelope ⟨[⟨1, (1, 3, 6), (0, 4, 8), true, false, 21, 72⟩, ⟨1, (0, 1, 3), (4, 6, 8), false, true, 59, 308⟩, ⟨-1, (1, 3, 4), (0, 6, 8), true, false, 20, 13⟩, ⟨-1, (1, 3, 8), (0, 4, 6), true, false, 23, 147⟩], [], none⟩,
    .envelope ⟨[⟨1, (0, 1, 3), (4, 6, 8), false, true, 59, 308⟩, ⟨-1, (1, 3, 4), (0, 6, 8), true, false, 20, 13⟩, ⟨-1, (0, 3, 4), (1, 6, 8), true, true, 66, 299⟩, ⟨1, (0, 1, 4), (3, 6, 8), false, false, 1, 196⟩], [], none⟩,
    .envelope ⟨[⟨1, (0, 1, 3), (4, 6, 9), false, true, 59, 48⟩, ⟨-1, (1, 3, 4), (0, 6, 9), true, false, 20, 283⟩, ⟨-1, (0, 3, 4), (1, 6, 9), true, true, 6, 32⟩, ⟨1, (0, 1, 4), (3, 6, 9), false, false, 1, 202⟩], [], none⟩,
    .envelope ⟨[⟨-1, (1, 3, 4), (0, 6, 8), true, false, 20, 13⟩, ⟨1, (3, 4, 6), (0, 1, 8), true, false, 39, 62⟩, ⟨-1, (1, 4, 6), (0, 3, 8), false, true, 26, 8⟩, ⟨1, (1, 3, 6), (0, 4, 8), true, false, 21, 72⟩], [], none⟩,
    .envelope ⟨[⟨-1, (0, 6, 8), (1, 3, 9), false, true, 13, 292⟩, ⟨1, (0, 1, 8), (3, 6, 9), false, false, 62, 289⟩, ⟨-1, (0, 3, 8), (1, 6, 9), true, true, 8, 32⟩, ⟨-1, (0, 8, 9), (1, 3, 6), false, true, 114, 21⟩], [], none⟩,
    .envelope ⟨[⟨-1, (5, 7, 8), (1, 3, 9), true, true, 52, 292⟩, ⟨-1, (7, 8, 9), (1, 3, 5), true, false, 57, 107⟩, ⟨1, (5, 8, 9), (1, 3, 7), false, true, 54, 74⟩, ⟨1, (5, 7, 9), (1, 3, 8), true, true, 53, 75⟩], [], none⟩,
    .envelope ⟨[⟨1, (1, 3, 6), (0, 1, 8), true, false, 21, 62⟩, ⟨1, (0, 1, 3), (1, 6, 8), false, true, 59, 253⟩, ⟨-1, (1, 3, 8), (0, 1, 6), true, false, 23, 282⟩], [], none⟩,
    .envelope ⟨[⟨-1, (0, 6, 8), (3, 4, 9), false, false, 13, 41⟩, ⟨-1, (6, 8, 9), (0, 3, 4), false, true, 56, 6⟩, ⟨1, (0, 8, 9), (3, 4, 6), false, true, 300, 39⟩, ⟨1, (0, 6, 9), (3, 4, 8), false, false, 283, 86⟩], [], none⟩,
    .envelope ⟨[⟨1, (1, 8, 9), (0, 3, 8), false, true, 269, 69⟩, ⟨-1, (3, 8, 9), (0, 1, 8), true, false, 43, 284⟩, ⟨-1, (1, 3, 8), (0, 8, 9), true, false, 23, 114⟩], [], none⟩,
    .envelope ⟨[⟨1, (0, 2, 6), (3, 4, 8), true, false, 262, 86⟩, ⟨-1, (2, 6, 8), (0, 3, 4), false, true, 280, 66⟩, ⟨1, (0, 6, 8), (2, 3, 4), false, true, 13, 79⟩, ⟨1, (0, 2, 8), (3, 4, 6), true, true, 65, 39⟩], [], none⟩,
    .envelope ⟨[⟨1, (0, 6, 7), (3, 4, 8), false, false, 243, 86⟩, ⟨-1, (6, 7, 8), (0, 3, 4), true, true, 92, 66⟩, ⟨1, (0, 7, 8), (3, 4, 6), true, true, 122, 195⟩, ⟨-1, (0, 6, 8), (3, 4, 7), false, false, 13, 40⟩], [], none⟩,
    .envelope ⟨[⟨-1, (0, 4, 7), (1, 6, 9), false, true, 9, 32⟩, ⟨-1, (4, 7, 9), (0, 1, 6), false, false, 50, 282⟩, ⟨1, (0, 7, 9), (1, 4, 6), true, false, 302, 26⟩, ⟨1, (0, 4, 9), (1, 6, 7), false, true, 94, 31⟩], [], none⟩,
    .envelope ⟨[⟨1, (2, 4, 7), (5, 8, 9), false, false, 83, 54⟩, ⟨-1, (4, 7, 9), (2, 5, 8), false, false, 50, 272⟩, ⟨1, (2, 7, 9), (4, 5, 8), true, true, 37, 90⟩, ⟨-1, (2, 4, 9), (5, 7, 8), false, true, 295, 52⟩], [], none⟩,
    .envelope ⟨[⟨-1, (4, 5, 7), (0, 2, 7), true, true, 45, 306⟩, ⟨1, (2, 4, 7), (0, 5, 7), false, true, 83, 11⟩, ⟨1, (2, 5, 7), (0, 4, 7), false, false, 305, 71⟩], [], none⟩,
    .envelope ⟨[⟨-1, (1, 6, 9), (0, 3, 8), true, true, 32, 8⟩, ⟨-1, (0, 1, 6), (3, 8, 9), false, true, 282, 43⟩, ⟨-1, (1, 3, 6), (0, 8, 9), true, false, 21, 114⟩, ⟨1, (1, 6, 8), (0, 3, 9), true, true, 253, 149⟩], [], none⟩,
    .envelope ⟨[⟨1, (2, 7, 9), (4, 5, 7), true, true, 37, 89⟩, ⟨-1, (2, 4, 7), (5, 7, 9), false, true, 159, 53⟩, ⟨-1, (2, 5, 7), (4, 7, 9), false, false, 305, 50⟩], [], none⟩,
    .envelope ⟨[⟨1, (3, 8, 9), (5, 7, 8), true, true, 43, 91⟩, ⟨-1, (3, 5, 8), (7, 8, 9), false, true, 309, 57⟩, ⟨1, (3, 7, 8), (5, 8, 9), true, false, 88, 54⟩], [], none⟩], [(39136, [0, 1]), (1615, [0, 2]), (4032, [0, 3]), (7801, [0, 4]), (13412, [0, 5]), (4843, [0, 6]), (35227, [0, 7]), (9058, [0, 8]), (1229, [0, 9]), (1333, [10, 1]), (17331, [11, 12]), (3058, [11, 13]), (2222, [11, 14]), (53396, [11, 8]), (4105, [15, 16]), (96584, [17]), (18640, [17, 12]), (91062, [17, 18]), (19263, [17, 1]), (3260, [17, 2]), (22165, [17, 19]), (638, [17, 3]), (10254, [17, 4]), (26068, [17, 5]), (13845, [17, 20]), (18421, [17, 6]), (236013, [17, 7]), (845, [17, 8]), (11729, [17, 9]), (45772, [21, 13]), (2268, [21, 2]), (65920, [21, 7]), (211, [21, 16]), (17430, [21, 8]), (2447, [22, 14]), (24998, [23, 13]), (115112, [23, 24]), (8095, [23, 16]), (32592, [25, 16]), (32009, [26, 27]), (411, [26, 18]), (18049, [26, 1]), (1415, [26, 2]), (2394, [26, 19]), (741, [26, 3]), (31149, [26, 28]), (277376, [26, 24]), (30658, [26, 29]), (21579, [26, 8]), (4779, [26, 30]), (99216, [31]), (140105, [31, 27]), (509, [31, 32]), (6309, [31, 19]), (5566, [31, 3]), (179184, [31, 33]), (9920, [31, 20]), (58947, [31, 6]), (122783, [31, 7]), (43254, [31, 34]), (193, [31, 30]), (828, [35, 14]), (12235, [36, 37]), (29424, [36, 16]), (13272, [38, 16]), (9882, [39, 8]), (306722, [40]), (27181, [40, 27]), (11445, [40, 13]), (2682, [40, 41]), (201, [40, 2]), (9545, [40, 19]), (418, [40, 3]), (456424, [40, 33]), (6858, [40, 20]), (10006, [40, 29]), (34467, [40, 42]), (335204, [40, 34]), (6745, [43, 27]), (52596, [43, 1]), (15510, [44, 16]), (38209, [45, 1]), (3443, [46, 14]), (68766, [47, 8]), (1000000, [48]), (153220, [48, 27]), (1432, [48, 13]), (448, [48, 2]), (10286, [48, 49]), (6236, [48, 3]), (758575, [48, 33]), (20469, [48, 20]), (30361, [48, 42]), (193, [48, 30]), (18640, [50, 27]), (7692, [50, 1]), (1782, [50, 2]), (26068, [50, 28]), (80006, [50, 24]), (236013, [50, 29]), (170, [51, 14]), (170, [52, 14]), (2447, [53, 14]), (4683, [54, 14]), (35575, [54, 16]), (30954, [55, 12]), (7178, [55, 14]), (1369, [55, 16]), (136118, [55, 9]), (15861, [56, 7]), (3015, [57, 18]), (1333, [57, 1]), (9857, [57, 2]), (940, [57, 37]), (37149, [57, 29]), (45239, [57, 8]), (41213, [57, 30]), (412, [58, 14]), (5213, [58, 16]), (30364, [59, 2]), (10273, [59, 3]), (1610, [59, 4]), (35701, [59, 6]), (144376, [59, 29]), (64014, [59, 9]), (16793, [60, 14]), (82468, [61, 16]), (124248, [62, 27]), (24396, [62, 1]), (3192, [62, 32]), (13782, [62, 19]), (412759, [62, 24]), (44341, [62, 7]), (25018, [62, 9]), (10286, [63, 19]), (25861, [63, 37]), (62947, [63, 4]), (43895, [63, 29]), (193, [63, 9]), (742789, [64]), (73216, [64, 41]), (61522, [64, 32]), (69546, [64, 19]), (20035, [64, 3]), (64947, [64, 4]), (30289, [64, 6]), (104968, [64, 7]), (14642, [64, 42]), (534128, [64, 30]), (4414, [65, 14]), (1266, [66, 16]), (211, [67, 16]), (2447, [68, 14]), (13376, [69, 16]), (68056, [70, 24]), (1530, [71, 14]), (11240, [27, 27, 34]), (405, [27, 18, 3]), (298, [27, 13, 14]), (588, [27, 18, 24]), (26, [27, 18, 34]), (2114, [27, 1, 2]), (757, [27, 1, 33]), (316, [12, 41, 14]), (5882, [27, 1, 34]), (13, [27, 32, 32]), (326, [27, 32, 19]), (30, [27, 32, 37]), (99, [27, 32, 4]), (8108, [27, 2, 28]), (38, [27, 32, 24]), (318, [27, 32, 29]), (326, [12, 2, 16]), (1173, [27, 32, 16]), (1598, [27, 32, 34]), (2831, [27, 32, 9]), (3184, [27, 19, 4]), (5881, [27, 19, 24]), (5113, [27, 49, 16]), (10321, [27, 19, 9]), (307, [27, 3, 14]), (937, [27, 37, 7]), (2186, [12, 33, 14]), (3518, [27, 4, 7]), (599, [12, 4, 8]), (31, [27, 4, 9]), (181, [12, 14, 14]), (1806, [27, 14, 9]), (850, [27, 16, 8]), (7318, [18, 18, 1]), (1855, [18, 18, 3]), (2166, [18, 1, 1]), (370, [18, 1, 2]), (363, [18, 1, 3]), (1249, [18, 41, 14]), (4949, [18, 1, 24]), (943, [18, 1, 9]), (470, [18, 32, 24]), (95, [13, 32, 16]), (561, [18, 19, 24]), (1057, [13, 37, 28]), (29, [18, 3, 14]), (3243, [13, 37, 24]), (12239, [18, 37, 7]), (306, [18, 37, 8]), (173, [18, 20, 16]), (15, [18, 42, 16]), (178, [1, 1, 33]), (130, [41, 41, 14]), (1, [1, 32, 32]), (8, [1, 32, 19]), (13, [1, 32, 37]), (67, [1, 32, 4]), (16, [41, 2, 14]), (77, [1, 32, 7]), (683, [1, 32, 16]), (388, [1, 32, 8]), (1857, [1, 19, 28]), (8591, [1, 19, 24]), (1401, [41, 49, 16]), (1326, [1, 19, 9]), (254, [1, 37, 33]), (211, [41, 3, 14]), (144, [41, 4, 14]), (73, [1, 4, 16]), (116, [41, 14, 14]), (302, [41, 14, 6]), (435, [41, 14, 7]), (523, [41, 14, 42]), (824, [41, 14, 34]), (1054, [1, 14, 9]), (9163, [1, 24, 34]), (482, [1, 29, 7]), (177, [1, 29, 16]), (1208, [1, 16, 8]), (3163, [1, 34, 9]), (100, [2, 32, 37]), (40, [32, 32, 28]), (946, [2, 32, 24]), (9, [2, 32, 16]), (418, [2, 2, 9]), (777, [32, 32, 9]), (738, [32, 49, 16]), (9, [32, 37, 37]), (420, [2, 37, 24]), (202, [32, 37, 7]), (610, [32, 37, 16]), (448, [32, 37, 8]), (57, [2, 4, 16]), (64, [2, 4, 9]), (225, [32, 28, 16]), (448, [32, 20, 16]), (382, [2, 14, 9]), (1466, [2, 24, 24]), (2444, [32, 24, 9]), (120, [2, 29, 16]), (256, [2, 42, 16]), (2456, [32, 16, 8]), (207, [2, 16, 9]), (2541, [2, 9, 9]), (392, [19, 19, 24]), (864, [19, 49, 16]), (1987, [19, 19, 9]), (20, [19, 3, 14]), (33, [19, 37, 24]), (483, [19, 37, 7]), (968, [49, 4, 16]), (5552, [19, 5, 24]), (50, [19, 5, 7]), (943, [19, 14, 42]), (95, [49, 14, 16]), (2385, [19, 14, 9]), (53597, [19, 24, 24]), (5524, [49, 24, 16]), (2781, [49, 7, 16]), (2740, [49, 16, 34]), (8996, [19, 9, 9]), (2, [37, 3, 14]), (2275, [37, 33, 24]), (530, [37, 4, 7]), (266, [3, 28, 14]), (2801, [3, 14, 24]), (580, [3, 14, 29]), (2582, [37, 20, 16]), (2062, [3, 14, 42]), (571, [3, 14, 8]), (836, [37, 14, 9]), (252, [3, 14, 30]), (8654, [37, 24, 7]), (4989, [37, 24, 34]), (1554, [37, 7, 7]), (1531, [37, 7, 34]), (2154, [37, 8, 30]), (390, [4, 20, 16]), (531, [4, 6, 16]), (1608, [4, 29, 16]), (244, [5, 14, 7]), (778, [28, 14, 29]), (1390, [5, 24, 7]), (4208, [5, 7, 7]), (1015, [20, 24, 16]), (1212, [14, 29, 16]), (579, [20, 16, 8]), (374, [14, 16, 9]), (10858, [24, 24, 7]), (12962, [24, 7, 7]), (6195, [24, 7, 8]), (8013, [24, 7, 9]), (5149, [6, 16, 8]), (14694, [7, 7, 30]), (6297, [7, 16, 8]), (10703, [7, 9, 9]), (4587, [16, 8, 30]), (27802, [72, 27]), (3528, [73, 27]), (10664, [74, 18]), (10133, [75, 27]), (471658, [76, 33]), (91023, [74, 27]), (82708, [77, 41]), (39807, [78, 4]), (101312, [79, 27]), (139003, [80, 9]), (1372, [81, 2]), (40462, [82, 7]), (472874, [77, 30]), (20312, [77, 32]), (622, [83, 2]), (1191, [84, 2]), (9095, [85, 12]), (28278, [86, 37]), (1496, [87, 2]), (191896, [88, 6])]⟩⟩

def bittt_node_rpmpmmpppmmmppppStage0Input : Box := [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (104813) 1000000), (mkRat (286919) 1000000)), ((mkRat (104813) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (309959) 500000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (238527) 1000000), (mkRat (130677) 200000)), ((mkRat (18281) 50000), (mkRat (198141) 250000)), ((mkRat (453461) 500000), 1), ((mkRat (45129) 100000), (mkRat (880041) 1000000)), ((mkRat (96497) 200000), (mkRat (880043) 1000000)), ((mkRat (839739) 1000000), 1), ((mkRat (117403) 250000), (mkRat (107611) 125000)), ((mkRat (367713) 1000000), (mkRat (847227) 1000000))]

def bittt_node_rpmpmmpppmmmppppStage0Facts0 : List SFact := (Bracket.fact (1, 6, 9) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))))

def bittt_node_rpmpmmpppmmmppppStage0SignData1 : List SignStep := (bittt_node_rpmpmmpppmmmppppStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmppppStage0Facts1 : List SFact := bittt_node_rpmpmmpppmmmppppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppppStage0Facts0
theorem bittt_node_rpmpmmpppmmmppppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts0 bittt_node_rpmpmmpppmmmppppStage0SignData1 = some bittt_node_rpmpmmpppmmmppppStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppppStage0SignData2 : List SignStep := (bittt_node_rpmpmmpppmmmppppStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmppppStage0Facts2 : List SFact := bittt_node_rpmpmmpppmmmppppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppppStage0Facts1
theorem bittt_node_rpmpmmpppmmmppppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts1 bittt_node_rpmpmmpppmmmppppStage0SignData2 = some bittt_node_rpmpmmpppmmmppppStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppppStage0SignData3 : List SignStep := (bittt_node_rpmpmmpppmmmppppStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmppppStage0Facts3 : List SFact := bittt_node_rpmpmmpppmmmppppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppppStage0Facts2
theorem bittt_node_rpmpmmpppmmmppppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts2 bittt_node_rpmpmmpppmmmppppStage0SignData3 = some bittt_node_rpmpmmpppmmmppppStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppppStage0SignData4 : List SignStep := (bittt_node_rpmpmmpppmmmppppStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmppppStage0Facts4 : List SFact := bittt_node_rpmpmmpppmmmppppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppppStage0Facts3
theorem bittt_node_rpmpmmpppmmmppppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts3 bittt_node_rpmpmmpppmmmppppStage0SignData4 = some bittt_node_rpmpmmpppmmmppppStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppppStage0SignData5 : List SignStep := (bittt_node_rpmpmmpppmmmppppStage0.signs.drop 32).take 7
def bittt_node_rpmpmmpppmmmppppStage0Facts5 : List SFact := bittt_node_rpmpmmpppmmmppppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppppStage0Facts4
theorem bittt_node_rpmpmmpppmmmppppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts4 bittt_node_rpmpmmpppmmmppppStage0SignData5 = some bittt_node_rpmpmmpppmmmppppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts0 bittt_node_rpmpmmpppmmmppppStage0.signs = some bittt_node_rpmpmmpppmmmppppStage0Facts5 := by
  let chunks := bittt_node_rpmpmmpppmmmppppStage0SignData1 ++ (bittt_node_rpmpmmpppmmmppppStage0SignData2 ++ (bittt_node_rpmpmmpppmmmppppStage0SignData3 ++ (bittt_node_rpmpmmpppmmmppppStage0SignData4 ++ (bittt_node_rpmpmmpppmmmppppStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmppppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts0 steps = some bittt_node_rpmpmmpppmmmppppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmppppStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmppppStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmppppStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmppppStage0Signs4_checked (bittt_node_rpmpmmpppmmmppppStage0Signs5_checked)))))

theorem bittt_node_rpmpmmpppmmmppppStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Seeds7_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Seeds8_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppStage0.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Seeds9_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppStage0.area.seeds (72,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Seeds_checked : bittt_node_rpmpmmpppmmmppppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmppppStage0Seeds0_checked, bittt_node_rpmpmmpppmmmppppStage0Seeds1_checked, bittt_node_rpmpmmpppmmmppppStage0Seeds2_checked, bittt_node_rpmpmmpppmmmppppStage0Seeds3_checked, bittt_node_rpmpmmpppmmmppppStage0Seeds4_checked, bittt_node_rpmpmmpppmmmppppStage0Seeds5_checked, bittt_node_rpmpmmpppmmmppppStage0Seeds6_checked, bittt_node_rpmpmmpppmmmppppStage0Seeds7_checked, bittt_node_rpmpmmpppmmmppppStage0Seeds8_checked, bittt_node_rpmpmmpppmmmppppStage0Seeds9_checked]

def bittt_node_rpmpmmpppmmmppppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (445989) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (106380418203) 1000000000000))⟩,
    ⟨17, true, ((mkRat (202238617929) 500000000000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (939024834877) 1000000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (719898326803) 1000000000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (17908240429) 125000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (48302448963) 500000000000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨158, true, ((mkRat (279) 1000))⟩,
    ⟨159, true, ((mkRat (279) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (22929037111) 125000000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (787288867849) 1000000000000))⟩,
    ⟨13, false, ((mkRat (887293) 1000000))⟩,
    ⟨14, false, ((mkRat (188564846481) 1000000000000))⟩,
    ⟨17, false, ((mkRat (887293) 1000000))⟩,
    ⟨18, false, ((mkRat (780855993599) 1000000000000))⟩,
    ⟨19, false, ((mkRat (95482487023) 125000000000))⟩,
    ⟨24, false, ((mkRat (887293) 1000000))⟩,
    ⟨34, false, ((mkRat (989014235031) 1000000000000))⟩,
    ⟨35, false, ((mkRat (92423557211) 500000000000))⟩,
    ⟨37, false, ((mkRat (392491892207) 500000000000))⟩,
    ⟨38, false, ((mkRat (189885859939) 200000000000))⟩,
    ⟨45, false, ((mkRat (9495144651) 15625000000))⟩,
    ⟨47, false, ((mkRat (95269894123) 100000000000))⟩,
    ⟨48, false, ((mkRat (792027436193) 1000000000000))⟩,
    ⟨138, false, ((mkRat (106782568821) 125000000000))⟩,
    ⟨345, false, ((mkRat (704394624803) 1000000000000))⟩,
    ⟨348, false, ((mkRat (69397581801) 100000000000))⟩,
    ⟨358, false, ((mkRat (138307263103) 200000000000))⟩,
    ⟨457, false, ((mkRat (776217547149) 1000000000000))⟩,
    ⟨458, false, ((mkRat (534986223) 781250000))⟩,
    ⟨39, false, ((mkRat (76343) 100000))⟩,
    ⟨189, false, ((mkRat (482261) 1000000))⟩,
    ⟨459, false, ((mkRat (295109) 500000))⟩,
    ⟨15, true, ((mkRat (100757) 1000000))⟩,
    ⟨45, true, ((mkRat (98269) 500000))⟩,
    ⟨58, true, ((mkRat (57637) 500000))⟩,
    ⟨46, true, ((mkRat (74963) 500000))⟩,
    ⟨147, true, ((mkRat (107371) 1000000))⟩,
    ⟨357, true, ((mkRat (74453) 500000))⟩,
    ⟨89, true, ((mkRat (108833) 1000000))⟩,
    ⟨178, true, ((mkRat (52733) 500000))⟩,
    ⟨189, true, ((mkRat (32713) 250000))⟩,
    ⟨359, true, ((mkRat (21521) 200000))⟩,
    ⟨135, true, ((mkRat (139903) 1000000))⟩,
    ⟨367, true, ((mkRat (149113) 1000000))⟩,
    ⟨369, true, ((mkRat (64423) 500000))⟩,
    ⟨356, true, ((mkRat (25557) 200000))⟩,
    ⟨168, true, ((mkRat (110759) 1000000))⟩,
    ⟨568, true, ((mkRat (9601) 100000))⟩,
    ⟨89, true, ((mkRat (60471) 500000))⟩,
    ⟨345, false, ((mkRat (699477) 1000000))⟩,
    ⟨36, true, ((mkRat (62757) 200000))⟩,
    ⟨37, true, ((mkRat (167453) 500000))⟩,
    ⟨39, true, ((mkRat (58721) 200000))⟩,
    ⟨39, false, ((mkRat (11492) 15625))⟩,
    ⟨48, true, ((mkRat (167963) 500000))⟩,
    ⟨49, true, ((mkRat (167963) 500000))⟩,
    ⟨78, true, ((mkRat (153471) 500000))⟩,
    ⟨137, true, ((mkRat (335113) 1000000))⟩,
    ⟨139, true, ((mkRat (157423) 500000))⟩,
    ⟨158, true, ((mkRat (299769) 1000000))⟩,
    ⟨345, true, ((mkRat (62757) 200000))⟩,
    ⟨368, true, ((mkRat (157423) 500000))⟩,
    ⟨357, true, ((mkRat (6007) 40000))⟩,
    ⟨359, true, ((mkRat (71451) 500000))⟩,
    ⟨367, true, ((mkRat (39037) 250000))⟩,
    ⟨569, true, ((mkRat (7197) 62500))⟩,
    ⟨468, true, ((mkRat (7661) 62500))⟩,
    ⟨678, true, ((mkRat (24113) 200000))⟩,
    ⟨45, false, ((mkRat (58223) 100000))⟩,
    ⟨135, false, ((mkRat (6013) 10000))⟩,
    ⟨158, false, ((mkRat (370949) 500000))⟩,
    ⟨58, true, ((mkRat (23717) 200000))⟩,
    ⟨568, true, ((mkRat (30637) 250000))⟩,
    ⟨139, false, ((mkRat (309039) 500000))⟩,
    ⟨149, true, ((mkRat (116693) 1000000))⟩,
    ⟨145, true, ((mkRat (59757) 500000))⟩,
    ⟨19, false, ((mkRat (73247) 100000))⟩,
    ⟨567, true, ((mkRat (99389) 500000))⟩,
    ⟨159, false, ((mkRat (127919) 200000))⟩,
    ⟨168, true, ((mkRat (7757) 62500))⟩,
    ⟨467, true, ((mkRat (7319) 40000))⟩,
    ⟨16, true, ((mkRat (140963) 1000000))⟩,
    ⟨46, true, ((mkRat (7549) 50000))⟩,
    ⟨368, false, ((mkRat (601383) 1000000))⟩,
    ⟨39, false, ((mkRat (179731) 250000))⟩,
    ⟨69, true, ((mkRat (122691) 1000000))⟩,
    ⟨139, false, ((mkRat (605679) 1000000))⟩,
    ⟨189, true, ((mkRat (26729) 200000))⟩,
    ⟨149, true, ((mkRat (121763) 1000000))⟩,
    ⟨36, true, ((mkRat (338637) 1000000))⟩,
    ⟨368, false, ((mkRat (74889) 125000))⟩,
    ⟨239, true, ((mkRat (51917) 500000))⟩,
    ⟨678, true, ((mkRat (122307) 1000000))⟩,
    ⟨19, true, ((mkRat (178327) 500000))⟩,
    ⟨39, true, ((mkRat (164451) 500000))⟩,
    ⟨48, true, ((mkRat (91639) 250000))⟩,
    ⟨137, true, ((mkRat (85537) 250000))⟩,
    ⟨158, true, ((mkRat (16983) 50000))⟩,
    ⟨159, true, ((mkRat (9411) 31250))⟩,
    ⟨458, true, ((mkRat (84531) 250000))⟩,
    ⟨15, true, ((mkRat (103829) 1000000))⟩,
    ⟨168, true, ((mkRat (63541) 500000))⟩,
    ⟨147, true, ((mkRat (55241) 500000))⟩,
    ⟨357, true, ((mkRat (80487) 500000))⟩,
    ⟨189, true, ((mkRat (139009) 1000000))⟩,
    ⟨367, true, ((mkRat (79981) 500000))⟩,
    ⟨369, true, ((mkRat (134557) 1000000))⟩,
    ⟨356, true, ((mkRat (66129) 500000))⟩,
    ⟨37, true, ((mkRat (173487) 500000))⟩,
    ⟨137, true, ((mkRat (172981) 500000))⟩,
    ⟨139, true, ((mkRat (320557) 1000000))⟩,
    ⟨158, true, ((mkRat (34263) 100000))⟩,
    ⟨345, true, ((mkRat (159129) 500000))⟩,
    ⟨368, true, ((mkRat (320557) 1000000))⟩,
    ⟨359, true, ((mkRat (156021) 1000000))⟩,
    ⟨569, true, ((mkRat (11779) 100000))⟩,
    ⟨367, true, ((mkRat (83809) 500000))⟩,
    ⟨468, true, ((mkRat (31933) 250000))⟩,
    ⟨45, false, ((mkRat (577757) 1000000))⟩,
    ⟨568, true, ((mkRat (123431) 1000000))⟩,
    ⟨145, true, ((mkRat (120781) 1000000))⟩,
    ⟨159, false, ((mkRat (621317) 1000000))⟩,
    ⟨567, true, ((mkRat (7961) 40000))⟩,
    ⟨168, true, ((mkRat (25581) 200000))⟩,
    ⟨467, true, ((mkRat (186273) 1000000))⟩,
    ⟨468, true, ((mkRat (12969) 100000))⟩,
    ⟨678, true, ((mkRat (30801) 250000))⟩,
    ⟨16, true, ((mkRat (141371) 1000000))⟩,
    ⟨69, true, ((mkRat (63017) 500000))⟩,
    ⟨189, true, ((mkRat (139409) 1000000))⟩,
    ⟨149, true, ((mkRat (7617) 62500))⟩,
    ⟨36, true, ((mkRat (5318) 15625))⟩,
    ⟨19, true, ((mkRat (72081) 200000))⟩,
    ⟨39, true, ((mkRat (342021) 1000000))⟩,
    ⟨137, true, ((mkRat (176809) 500000))⟩,
    ⟨158, true, ((mkRat (21521) 62500))⟩,
    ⟨159, true, ((mkRat (30379) 100000))⟩,
    ⟨458, true, ((mkRat (346121) 1000000))⟩,
    ⟨15, true, ((mkRat (20863) 200000))⟩,
    ⟨168, true, ((mkRat (127967) 1000000))⟩,
    ⟨147, true, ((mkRat (22131) 200000))⟩,
    ⟨357, true, ((mkRat (8147) 50000))⟩,
    ⟨189, true, ((mkRat (69819) 500000))⟩,
    ⟨369, true, ((mkRat (67619) 500000))⟩,
    ⟨356, true, ((mkRat (132783) 1000000))⟩,
    ⟨37, true, ((mkRat (17447) 50000))⟩,
    ⟨139, true, ((mkRat (160619) 500000))⟩,
    ⟨158, true, ((mkRat (172199) 500000))⟩,
    ⟨345, true, ((mkRat (318783) 1000000))⟩,
    ⟨368, true, ((mkRat (160619) 500000))⟩,
    ⟨359, true, ((mkRat (157651) 1000000))⟩,
    ⟨569, true, ((mkRat (23621) 200000))⟩,
    ⟨367, true, ((mkRat (170339) 1000000))⟩,
    ⟨45, false, ((mkRat (36077) 62500))⟩,
    ⟨568, true, ((mkRat (61809) 500000))⟩,
    ⟨145, true, ((mkRat (24159) 200000))⟩,
    ⟨168, true, ((mkRat (64001) 500000))⟩,
    ⟨467, true, ((mkRat (93157) 500000))⟩,
    ⟨468, true, ((mkRat (130887) 1000000))⟩,
    ⟨678, true, ((mkRat (12321) 100000))⟩,
    ⟨16, true, ((mkRat (35359) 250000))⟩,
    ⟨69, true, ((mkRat (15783) 125000))⟩,
    ⟨189, true, ((mkRat (139647) 1000000))⟩,
    ⟨36, true, ((mkRat (85147) 250000))⟩,
    ⟨19, true, ((mkRat (3607) 10000))⟩,
    ⟨39, true, ((mkRat (343651) 1000000))⟩,
    ⟨137, true, ((mkRat (356339) 1000000))⟩,
    ⟨158, true, ((mkRat (17231) 50000))⟩,
    ⟨159, true, ((mkRat (60821) 200000))⟩,
    ⟨458, true, ((mkRat (69501) 200000))⟩,
    ⟨15, true, ((mkRat (104353) 1000000))⟩,
    ⟨168, true, ((mkRat (128003) 1000000))⟩,
    ⟨147, true, ((mkRat (1729) 15625))⟩,
    ⟨357, true, ((mkRat (163173) 1000000))⟩,
    ⟨189, true, ((mkRat (34919) 250000))⟩,
    ⟨369, true, ((mkRat (135319) 1000000))⟩,
    ⟨356, true, ((mkRat (26569) 200000))⟩,
    ⟨37, true, ((mkRat (349173) 1000000))⟩,
    ⟨139, true, ((mkRat (321319) 1000000))⟩,
    ⟨345, true, ((mkRat (63769) 200000))⟩,
    ⟨368, true, ((mkRat (321319) 1000000))⟩,
    ⟨359, true, ((mkRat (157853) 1000000))⟩,
    ⟨569, true, ((mkRat (59071) 500000))⟩,
    ⟨367, true, ((mkRat (4273) 25000))⟩,
    ⟨45, false, ((mkRat (57717) 100000))⟩,
    ⟨568, true, ((mkRat (30907) 250000))⟩,
    ⟨168, true, ((mkRat (16001) 125000))⟩,
    ⟨467, true, ((mkRat (46579) 250000))⟩,
    ⟨468, true, ((mkRat (65547) 500000))⟩,
    ⟨678, true, ((mkRat (123211) 1000000))⟩,
    ⟨16, true, ((mkRat (141441) 1000000))⟩,
    ⟨69, true, ((mkRat (15787) 125000))⟩,
    ⟨36, true, ((mkRat (42577) 125000))⟩,
    ⟨19, true, ((mkRat (360737) 1000000))⟩,
    ⟨39, true, ((mkRat (343853) 1000000))⟩,
    ⟨137, true, ((mkRat (8923) 25000))⟩,
    ⟨159, true, ((mkRat (152071) 500000))⟩,
    ⟨458, true, ((mkRat (173861) 500000))⟩,
    ⟨15, true, ((mkRat (52179) 500000))⟩,
    ⟨357, true, ((mkRat (102) 625))⟩,
    ⟨369, true, ((mkRat (4229) 31250))⟩,
    ⟨356, true, ((mkRat (33213) 250000))⟩,
    ⟨37, true, ((mkRat (873) 2500))⟩,
    ⟨139, true, ((mkRat (20083) 62500))⟩,
    ⟨345, true, ((mkRat (79713) 250000))⟩,
    ⟨368, true, ((mkRat (20083) 62500))⟩,
    ⟨359, true, ((mkRat (78939) 500000))⟩,
    ⟨569, true, ((mkRat (118147) 1000000))⟩,
    ⟨367, true, ((mkRat (34207) 200000))⟩,
    ⟨45, false, ((mkRat (577163) 1000000))⟩,
    ⟨568, true, ((mkRat (12363) 100000))⟩,
    ⟨468, true, ((mkRat (131127) 1000000))⟩,
    ⟨16, true, ((mkRat (70721) 500000))⟩,
    ⟨69, true, ((mkRat (1263) 10000))⟩,
    ⟨39, true, ((mkRat (171939) 500000))⟩,
    ⟨137, true, ((mkRat (71407) 200000))⟩,
    ⟨458, true, ((mkRat (347757) 1000000))⟩,
    ⟨459, true, ((mkRat (304147) 1000000))⟩,
    ⟨357, true, ((mkRat (163203) 1000000))⟩,
    ⟨369, true, ((mkRat (135329) 1000000))⟩,
    ⟨356, true, ((mkRat (132853) 1000000))⟩,
    ⟨37, true, ((mkRat (349203) 1000000))⟩,
    ⟨139, true, ((mkRat (321329) 1000000))⟩,
    ⟨345, true, ((mkRat (318853) 1000000))⟩,
    ⟨368, true, ((mkRat (321329) 1000000))⟩,
    ⟨359, true, ((mkRat (157881) 1000000))⟩,
    ⟨367, true, ((mkRat (171057) 1000000))⟩,
    ⟨45, false, ((mkRat (288581) 500000))⟩,
    ⟨468, true, ((mkRat (32783) 250000))⟩,
    ⟨39, true, ((mkRat (343881) 1000000))⟩,
    ⟨137, true, ((mkRat (357057) 1000000))⟩,
    ⟨458, true, ((mkRat (173881) 500000))⟩,
    ⟨357, true, ((mkRat (40801) 250000))⟩,
    ⟨37, true, ((mkRat (87301) 250000))⟩,
    ⟨359, true, ((mkRat (78941) 500000))⟩,
    ⟨367, true, ((mkRat (171061) 1000000))⟩,
    ⟨468, true, ((mkRat (131133) 1000000))⟩,
    ⟨36, true, ((mkRat (17031) 50000))⟩,
    ⟨39, true, ((mkRat (171941) 500000))⟩,
    ⟨137, true, ((mkRat (357061) 1000000))⟩,
    ⟨458, true, ((mkRat (347763) 1000000))⟩]
theorem bittt_node_rpmpmmpppmmmppppStage0Records_eq : bittt_node_rpmpmmpppmmmppppStage0Records = bittt_node_rpmpmmpppmmmppppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmppppStage0Area0_checked :
    bittt_node_rpmpmmpppmmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 bittt_node_rpmpmmpppmmmppppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Area1_checked :
    bittt_node_rpmpmmpppmmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 bittt_node_rpmpmmpppmmmppppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Area2_checked :
    bittt_node_rpmpmmpppmmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 bittt_node_rpmpmmpppmmmppppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Area3_checked :
    bittt_node_rpmpmmpppmmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 bittt_node_rpmpmmpppmmmppppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Area4_checked :
    bittt_node_rpmpmmpppmmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 bittt_node_rpmpmmpppmmmppppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Area5_checked :
    bittt_node_rpmpmmpppmmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 bittt_node_rpmpmmpppmmmppppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Area6_checked :
    bittt_node_rpmpmmpppmmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 bittt_node_rpmpmmpppmmmppppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Area7_checked :
    bittt_node_rpmpmmpppmmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 bittt_node_rpmpmmpppmmmppppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Area8_checked :
    bittt_node_rpmpmmpppmmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 bittt_node_rpmpmmpppmmmppppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Area9_checked :
    bittt_node_rpmpmmpppmmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 bittt_node_rpmpmmpppmmmppppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Area10_checked :
    bittt_node_rpmpmmpppmmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 bittt_node_rpmpmmpppmmmppppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Area11_checked :
    bittt_node_rpmpmmpppmmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 bittt_node_rpmpmmpppmmmppppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Area12_checked :
    bittt_node_rpmpmmpppmmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 bittt_node_rpmpmmpppmmmppppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Area13_checked :
    bittt_node_rpmpmmpppmmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 bittt_node_rpmpmmpppmmmppppStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Area14_checked :
    bittt_node_rpmpmmpppmmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 bittt_node_rpmpmmpppmmmppppStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Area15_checked :
    bittt_node_rpmpmmpppmmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 bittt_node_rpmpmmpppmmmppppStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Area16_checked :
    bittt_node_rpmpmmpppmmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 bittt_node_rpmpmmpppmmmppppStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Area17_checked :
    bittt_node_rpmpmmpppmmmppppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 bittt_node_rpmpmmpppmmmppppStage0Records (204,8) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Area_checked :
    bittt_node_rpmpmmpppmmmppppStage0.area.check .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmppppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 8)] bittt_node_rpmpmmpppmmmppppStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpppmmmppppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmppppStage0Area0_checked, bittt_node_rpmpmmpppmmmppppStage0Area1_checked, bittt_node_rpmpmmpppmmmppppStage0Area2_checked, bittt_node_rpmpmmpppmmmppppStage0Area3_checked, bittt_node_rpmpmmpppmmmppppStage0Area4_checked, bittt_node_rpmpmmpppmmmppppStage0Area5_checked, bittt_node_rpmpmmpppmmmppppStage0Area6_checked, bittt_node_rpmpmmpppmmmppppStage0Area7_checked, bittt_node_rpmpmmpppmmmppppStage0Area8_checked, bittt_node_rpmpmmpppmmmppppStage0Area9_checked, bittt_node_rpmpmmpppmmmppppStage0Area10_checked, bittt_node_rpmpmmpppmmmppppStage0Area11_checked, bittt_node_rpmpmmpppmmmppppStage0Area12_checked, bittt_node_rpmpmmpppmmmppppStage0Area13_checked, bittt_node_rpmpmmpppmmmppppStage0Area14_checked, bittt_node_rpmpmmpppmmmppppStage0Area15_checked, bittt_node_rpmpmmpppmmmppppStage0Area16_checked, bittt_node_rpmpmmpppmmmppppStage0Area17_checked]

theorem bittt_node_rpmpmmpppmmmppppStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 bittt_node_rpmpmmpppmmmppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppStage0.coordinate.factors (8,5)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 bittt_node_rpmpmmpppmmmppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Factors_checked : bittt_node_rpmpmmpppmmmppppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 bittt_node_rpmpmmpppmmmppppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmppppStage0Factors0_checked, bittt_node_rpmpmmpppmmmppppStage0Factors1_checked]

def bittt_node_rpmpmmpppmmmppppStage0CutData1 : List Cut := (bittt_node_rpmpmmpppmmmppppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmmmppppStage0CutBox1 : Box := [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (104813) 1000000), (mkRat (286919) 1000000)), ((mkRat (104813) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (309959) 500000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (238527) 1000000), (mkRat (6061) 10000)), ((mkRat (18281) 50000), (mkRat (198141) 250000)), ((mkRat (453461) 500000), 1), ((mkRat (230937) 500000), (mkRat (880041) 1000000)), ((mkRat (498509) 1000000), (mkRat (880043) 1000000)), ((mkRat (839739) 1000000), 1), ((mkRat (18803) 40000), (mkRat (107611) 125000)), ((mkRat (393103) 1000000), (mkRat (847227) 1000000))]
theorem bittt_node_rpmpmmpppmmmppppStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0CutData1 = some bittt_node_rpmpmmpppmmmppppStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppppStage0CutData2 : List Cut := (bittt_node_rpmpmmpppmmmppppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmmmppppStage0CutBox2 : Box := [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (104813) 1000000), (mkRat (286919) 1000000)), ((mkRat (104813) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (61719) 100000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (238527) 1000000), (mkRat (6061) 10000)), ((mkRat (18281) 50000), (mkRat (773951) 1000000)), ((mkRat (453461) 500000), 1), ((mkRat (230937) 500000), (mkRat (880041) 1000000)), ((mkRat (498509) 1000000), (mkRat (880043) 1000000)), ((mkRat (839739) 1000000), 1), ((mkRat (18803) 40000), (mkRat (846693) 1000000)), ((mkRat (473603) 1000000), (mkRat (169433) 200000))]
theorem bittt_node_rpmpmmpppmmmppppStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppppStage0CutBox1 bittt_node_rpmpmmpppmmmppppStage0CutData2 = some bittt_node_rpmpmmpppmmmppppStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppppStage0CutData3 : List Cut := (bittt_node_rpmpmmpppmmmppppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmmmppppStage0CutBox3 : Box := [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (104813) 1000000), (mkRat (286919) 1000000)), ((mkRat (104813) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (61719) 100000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (48217) 200000), (mkRat (37879) 62500)), ((mkRat (5717) 15625), (mkRat (191507) 250000)), ((mkRat (453461) 500000), 1), ((mkRat (230937) 500000), (mkRat (880041) 1000000)), ((mkRat (498509) 1000000), (mkRat (880043) 1000000)), ((mkRat (839739) 1000000), 1), ((mkRat (18803) 40000), (mkRat (846693) 1000000)), ((mkRat (239223) 500000), (mkRat (169433) 200000))]
theorem bittt_node_rpmpmmpppmmmppppStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppppStage0CutBox2 bittt_node_rpmpmmpppmmmppppStage0CutData3 = some bittt_node_rpmpmmpppmmmppppStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppppStage0CutData4 : List Cut := (bittt_node_rpmpmmpppmmmppppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmmmppppStage0CutBox4 : Box := [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (104813) 1000000), (mkRat (286919) 1000000)), ((mkRat (104813) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (61719) 100000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (242171) 1000000), (mkRat (606049) 1000000)), ((mkRat (183001) 500000), (mkRat (191471) 250000)), ((mkRat (453461) 500000), 1), ((mkRat (230937) 500000), (mkRat (880041) 1000000)), ((mkRat (498509) 1000000), (mkRat (880043) 1000000)), ((mkRat (839739) 1000000), 1), ((mkRat (18803) 40000), (mkRat (211511) 250000)), ((mkRat (239223) 500000), (mkRat (169433) 200000))]
theorem bittt_node_rpmpmmpppmmmppppStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppppStage0CutBox3 bittt_node_rpmpmmpppmmmppppStage0CutData4 = some bittt_node_rpmpmmpppmmmppppStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppppStage0CutData5 : List Cut := (bittt_node_rpmpmmpppmmmppppStage0.coordinate.updates.drop 20).take 1
def bittt_node_rpmpmmpppmmmppppStage0CutBox5 : Box := [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (104813) 1000000), (mkRat (286919) 1000000)), ((mkRat (104813) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (61719) 100000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (242171) 1000000), (mkRat (606049) 1000000)), ((mkRat (183001) 500000), (mkRat (191471) 250000)), ((mkRat (453461) 500000), 1), ((mkRat (230937) 500000), (mkRat (880041) 1000000)), ((mkRat (498509) 1000000), (mkRat (880043) 1000000)), ((mkRat (839739) 1000000), 1), ((mkRat (18803) 40000), (mkRat (211511) 250000)), ((mkRat (119667) 250000), (mkRat (169433) 200000))]
theorem bittt_node_rpmpmmpppmmmppppStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppppStage0CutBox4 bittt_node_rpmpmmpppmmmppppStage0CutData5 = some bittt_node_rpmpmmpppmmmppppStage0CutBox5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0.coordinate.updates = some bittt_node_rpmpmmpppmmmppppStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmmmppppStage0CutData1 ++ (bittt_node_rpmpmmpppmmmppppStage0CutData2 ++ (bittt_node_rpmpmmpppmmmppppStage0CutData3 ++ (bittt_node_rpmpmmpppmmmppppStage0CutData4 ++ (bittt_node_rpmpmmpppmmmppppStage0CutData5))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmmmppppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmmmppppStage0CutBox5 = bittt_node_rpmpmmpppmmmppppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppppStage0Input updates = some bittt_node_rpmpmmpppmmmppppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmmmppppStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppppStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppppStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmppppStage0Cut4_checked (bittt_node_rpmpmmpppmmmppppStage0Cut5_checked))))))

theorem bittt_node_rpmpmmpppmmmppppStage0Coordinate_checked :
    bittt_node_rpmpmmpppmmmppppStage0.coordinate.check .bittt bittt_node_rpmpmmpppmmmppppStage0Input bittt_node_rpmpmmpppmmmppppStage0Facts5 bittt_node_rpmpmmpppmmmppppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmmppppStage0Factors_checked bittt_node_rpmpmmpppmmmppppStage0Cuts_checked

theorem bittt_node_rpmpmmpppmmmppppStage0_checked : bittt_node_rpmpmmpppmmmppppStage0.check .bittt bittt_node_rpmpmmpppmmmppppStage0Input (Bracket.fact (1, 6, 9) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmmppppStage0Signs_checked bittt_node_rpmpmmpppmmmppppStage0Area_checked (bittt_node_rpmpmmpppmmmppppStage0Records_eq ▸ bittt_node_rpmpmmpppmmmppppStage0Coordinate_checked)

def bittt_node_rpmpmmpppmmmppppStage1Input : Box := [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (104813) 1000000), (mkRat (286919) 1000000)), ((mkRat (104813) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (61719) 100000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (242171) 1000000), (mkRat (606049) 1000000)), ((mkRat (183001) 500000), (mkRat (191471) 250000)), ((mkRat (453461) 500000), 1), ((mkRat (230937) 500000), (mkRat (880041) 1000000)), ((mkRat (498509) 1000000), (mkRat (880043) 1000000)), ((mkRat (839739) 1000000), 1), ((mkRat (18803) 40000), (mkRat (211511) 250000)), ((mkRat (119667) 250000), (mkRat (169433) 200000))]

def bittt_node_rpmpmmpppmmmppppStage1Facts0 : List SFact := (Bracket.fact (1, 6, 9) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))))

def bittt_node_rpmpmmpppmmmppppStage1SignData1 : List SignStep := (bittt_node_rpmpmmpppmmmppppStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmppppStage1Facts1 : List SFact := bittt_node_rpmpmmpppmmmppppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppppStage1Facts0
theorem bittt_node_rpmpmmpppmmmppppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts0 bittt_node_rpmpmmpppmmmppppStage1SignData1 = some bittt_node_rpmpmmpppmmmppppStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppppStage1SignData2 : List SignStep := (bittt_node_rpmpmmpppmmmppppStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmppppStage1Facts2 : List SFact := bittt_node_rpmpmmpppmmmppppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppppStage1Facts1
theorem bittt_node_rpmpmmpppmmmppppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts1 bittt_node_rpmpmmpppmmmppppStage1SignData2 = some bittt_node_rpmpmmpppmmmppppStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppppStage1SignData3 : List SignStep := (bittt_node_rpmpmmpppmmmppppStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmppppStage1Facts3 : List SFact := bittt_node_rpmpmmpppmmmppppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppppStage1Facts2
theorem bittt_node_rpmpmmpppmmmppppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts2 bittt_node_rpmpmmpppmmmppppStage1SignData3 = some bittt_node_rpmpmmpppmmmppppStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppppStage1SignData4 : List SignStep := (bittt_node_rpmpmmpppmmmppppStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmppppStage1Facts4 : List SFact := bittt_node_rpmpmmpppmmmppppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppppStage1Facts3
theorem bittt_node_rpmpmmpppmmmppppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts3 bittt_node_rpmpmmpppmmmppppStage1SignData4 = some bittt_node_rpmpmmpppmmmppppStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppppStage1SignData5 : List SignStep := (bittt_node_rpmpmmpppmmmppppStage1.signs.drop 32).take 7
def bittt_node_rpmpmmpppmmmppppStage1Facts5 : List SFact := bittt_node_rpmpmmpppmmmppppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppppStage1Facts4
theorem bittt_node_rpmpmmpppmmmppppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts4 bittt_node_rpmpmmpppmmmppppStage1SignData5 = some bittt_node_rpmpmmpppmmmppppStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts0 bittt_node_rpmpmmpppmmmppppStage1.signs = some bittt_node_rpmpmmpppmmmppppStage1Facts5 := by
  let chunks := bittt_node_rpmpmmpppmmmppppStage1SignData1 ++ (bittt_node_rpmpmmpppmmmppppStage1SignData2 ++ (bittt_node_rpmpmmpppmmmppppStage1SignData3 ++ (bittt_node_rpmpmmpppmmmppppStage1SignData4 ++ (bittt_node_rpmpmmpppmmmppppStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmppppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts0 steps = some bittt_node_rpmpmmpppmmmppppStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmppppStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmppppStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmppppStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmppppStage1Signs4_checked (bittt_node_rpmpmmpppmmmppppStage1Signs5_checked)))))

theorem bittt_node_rpmpmmpppmmmppppStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Seeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Seeds7_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Seeds8_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppStage1.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Seeds9_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppStage1.area.seeds (72,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Seeds_checked : bittt_node_rpmpmmpppmmmppppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmppppStage1Seeds0_checked, bittt_node_rpmpmmpppmmmppppStage1Seeds1_checked, bittt_node_rpmpmmpppmmmppppStage1Seeds2_checked, bittt_node_rpmpmmpppmmmppppStage1Seeds3_checked, bittt_node_rpmpmmpppmmmppppStage1Seeds4_checked, bittt_node_rpmpmmpppmmmppppStage1Seeds5_checked, bittt_node_rpmpmmpppmmmppppStage1Seeds6_checked, bittt_node_rpmpmmpppmmmppppStage1Seeds7_checked, bittt_node_rpmpmmpppmmmppppStage1Seeds8_checked, bittt_node_rpmpmmpppmmmppppStage1Seeds9_checked]

def bittt_node_rpmpmmpppmmmppppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (445989) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (108005602119) 1000000000000))⟩,
    ⟨17, true, ((mkRat (202238617929) 500000000000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (939024834877) 1000000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (719898326803) 1000000000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (17908240429) 125000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (48302448963) 500000000000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨158, true, ((mkRat (279) 1000))⟩,
    ⟨159, true, ((mkRat (279) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (22929037111) 125000000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (787288867849) 1000000000000))⟩,
    ⟨14, false, ((mkRat (188564846481) 1000000000000))⟩,
    ⟨17, false, ((mkRat (887293) 1000000))⟩,
    ⟨18, false, ((mkRat (780855993599) 1000000000000))⟩,
    ⟨19, false, ((mkRat (187672229723) 250000000000))⟩,
    ⟨24, false, ((mkRat (887293) 1000000))⟩,
    ⟨34, false, ((mkRat (989014235031) 1000000000000))⟩,
    ⟨35, false, ((mkRat (92423557211) 500000000000))⟩,
    ⟨37, false, ((mkRat (392491892207) 500000000000))⟩,
    ⟨38, false, ((mkRat (947749776183) 1000000000000))⟩,
    ⟨45, false, ((mkRat (9452519651) 15625000000))⟩,
    ⟨47, false, ((mkRat (475794800219) 500000000000))⟩,
    ⟨48, false, ((mkRat (792027436193) 1000000000000))⟩,
    ⟨138, false, ((mkRat (106782568821) 125000000000))⟩,
    ⟨189, false, ((mkRat (454962651983) 1000000000000))⟩,
    ⟨345, false, ((mkRat (704394624803) 1000000000000))⟩,
    ⟨348, false, ((mkRat (69397581801) 100000000000))⟩,
    ⟨358, false, ((mkRat (138307263103) 200000000000))⟩,
    ⟨457, false, ((mkRat (776217547149) 1000000000000))⟩,
    ⟨458, false, ((mkRat (534986223) 781250000))⟩,
    ⟨39, false, ((mkRat (3047) 4000))⟩,
    ⟨15, true, ((mkRat (100757) 1000000))⟩,
    ⟨45, true, ((mkRat (98269) 500000))⟩,
    ⟨58, true, ((mkRat (57637) 500000))⟩,
    ⟨46, true, ((mkRat (74963) 500000))⟩,
    ⟨147, true, ((mkRat (107371) 1000000))⟩,
    ⟨357, true, ((mkRat (74789) 500000))⟩,
    ⟨89, true, ((mkRat (108833) 1000000))⟩,
    ⟨178, true, ((mkRat (52733) 500000))⟩,
    ⟨189, true, ((mkRat (32713) 250000))⟩,
    ⟨359, true, ((mkRat (57031) 500000))⟩,
    ⟨135, true, ((mkRat (139903) 1000000))⟩,
    ⟨367, true, ((mkRat (149113) 1000000))⟩,
    ⟨369, true, ((mkRat (64423) 500000))⟩,
    ⟨356, true, ((mkRat (25557) 200000))⟩,
    ⟨168, true, ((mkRat (111201) 1000000))⟩,
    ⟨568, true, ((mkRat (48061) 500000))⟩,
    ⟨89, true, ((mkRat (60471) 500000))⟩,
    ⟨345, false, ((mkRat (699477) 1000000))⟩,
    ⟨36, true, ((mkRat (62757) 200000))⟩,
    ⟨37, true, ((mkRat (167789) 500000))⟩,
    ⟨39, true, ((mkRat (150031) 500000))⟩,
    ⟨39, false, ((mkRat (45863) 62500))⟩,
    ⟨48, true, ((mkRat (167963) 500000))⟩,
    ⟨49, true, ((mkRat (167963) 500000))⟩,
    ⟨78, true, ((mkRat (153471) 500000))⟩,
    ⟨137, true, ((mkRat (335113) 1000000))⟩,
    ⟨139, true, ((mkRat (157423) 500000))⟩,
    ⟨158, true, ((mkRat (300323) 1000000))⟩,
    ⟨345, true, ((mkRat (62757) 200000))⟩,
    ⟨368, true, ((mkRat (157423) 500000))⟩,
    ⟨357, true, ((mkRat (30051) 200000))⟩,
    ⟨359, true, ((mkRat (28733) 200000))⟩,
    ⟨367, true, ((mkRat (7819) 50000))⟩,
    ⟨569, true, ((mkRat (7197) 62500))⟩,
    ⟨468, true, ((mkRat (24619) 200000))⟩,
    ⟨678, true, ((mkRat (15131) 125000))⟩,
    ⟨45, false, ((mkRat (58223) 100000))⟩,
    ⟨58, true, ((mkRat (23717) 200000))⟩,
    ⟨568, true, ((mkRat (24521) 200000))⟩,
    ⟨139, false, ((mkRat (617659) 1000000))⟩,
    ⟨149, true, ((mkRat (23347) 200000))⟩,
    ⟨145, true, ((mkRat (119581) 1000000))⟩,
    ⟨159, false, ((mkRat (63869) 100000))⟩,
    ⟨19, false, ((mkRat (73229) 100000))⟩,
    ⟨567, true, ((mkRat (99389) 500000))⟩,
    ⟨168, true, ((mkRat (31049) 250000))⟩,
    ⟨467, true, ((mkRat (91551) 500000))⟩,
    ⟨678, true, ((mkRat (122331) 1000000))⟩,
    ⟨16, true, ((mkRat (140963) 1000000))⟩,
    ⟨46, true, ((mkRat (7549) 50000))⟩,
    ⟨368, false, ((mkRat (601383) 1000000))⟩,
    ⟨39, false, ((mkRat (11214) 15625))⟩,
    ⟨69, true, ((mkRat (122691) 1000000))⟩,
    ⟨139, false, ((mkRat (605679) 1000000))⟩,
    ⟨189, true, ((mkRat (133719) 1000000))⟩,
    ⟨149, true, ((mkRat (121763) 1000000))⟩,
    ⟨36, true, ((mkRat (169359) 500000))⟩,
    ⟨368, false, ((mkRat (74889) 125000))⟩,
    ⟨239, true, ((mkRat (51917) 500000))⟩,
    ⟨19, true, ((mkRat (178327) 500000))⟩,
    ⟨39, true, ((mkRat (65933) 200000))⟩,
    ⟨48, true, ((mkRat (14683) 40000))⟩,
    ⟨137, true, ((mkRat (17119) 50000))⟩,
    ⟨158, true, ((mkRat (339801) 1000000))⟩,
    ⟨159, true, ((mkRat (9411) 31250))⟩,
    ⟨458, true, ((mkRat (3387) 10000))⟩,
    ⟨15, true, ((mkRat (104007) 1000000))⟩,
    ⟨168, true, ((mkRat (127093) 1000000))⟩,
    ⟨147, true, ((mkRat (27623) 250000))⟩,
    ⟨357, true, ((mkRat (80487) 500000))⟩,
    ⟨189, true, ((mkRat (34757) 250000))⟩,
    ⟨367, true, ((mkRat (159989) 1000000))⟩,
    ⟨369, true, ((mkRat (134557) 1000000))⟩,
    ⟨356, true, ((mkRat (66129) 500000))⟩,
    ⟨37, true, ((mkRat (173487) 500000))⟩,
    ⟨137, true, ((mkRat (345989) 1000000))⟩,
    ⟨139, true, ((mkRat (320557) 1000000))⟩,
    ⟨158, true, ((mkRat (171349) 500000))⟩,
    ⟨345, true, ((mkRat (159129) 500000))⟩,
    ⟨368, true, ((mkRat (320557) 1000000))⟩,
    ⟨359, true, ((mkRat (156111) 1000000))⟩,
    ⟨569, true, ((mkRat (11779) 100000))⟩,
    ⟨367, true, ((mkRat (167641) 1000000))⟩,
    ⟨468, true, ((mkRat (127807) 1000000))⟩,
    ⟨45, false, ((mkRat (577757) 1000000))⟩,
    ⟨568, true, ((mkRat (61717) 500000))⟩,
    ⟨145, true, ((mkRat (120829) 1000000))⟩,
    ⟨159, false, ((mkRat (620993) 1000000))⟩,
    ⟨567, true, ((mkRat (7961) 40000))⟩,
    ⟨168, true, ((mkRat (31977) 250000))⟩,
    ⟨467, true, ((mkRat (186323) 1000000))⟩,
    ⟨468, true, ((mkRat (32449) 250000))⟩,
    ⟨678, true, ((mkRat (123219) 1000000))⟩,
    ⟨16, true, ((mkRat (28279) 200000))⟩,
    ⟨69, true, ((mkRat (31511) 250000))⟩,
    ⟨189, true, ((mkRat (69709) 500000))⟩,
    ⟨149, true, ((mkRat (7617) 62500))⟩,
    ⟨36, true, ((mkRat (5318) 15625))⟩,
    ⟨19, true, ((mkRat (360439) 1000000))⟩,
    ⟨39, true, ((mkRat (342111) 1000000))⟩,
    ⟨137, true, ((mkRat (353641) 1000000))⟩,
    ⟨158, true, ((mkRat (172171) 500000))⟩,
    ⟨159, true, ((mkRat (30379) 100000))⟩,
    ⟨458, true, ((mkRat (34623) 100000))⟩,
    ⟨15, true, ((mkRat (52249) 500000))⟩,
    ⟨168, true, ((mkRat (3999) 31250))⟩,
    ⟨147, true, ((mkRat (110661) 1000000))⟩,
    ⟨357, true, ((mkRat (8147) 50000))⟩,
    ⟨189, true, ((mkRat (139639) 1000000))⟩,
    ⟨369, true, ((mkRat (67619) 500000))⟩,
    ⟨356, true, ((mkRat (132783) 1000000))⟩,
    ⟨37, true, ((mkRat (17447) 50000))⟩,
    ⟨139, true, ((mkRat (160619) 500000))⟩,
    ⟨158, true, ((mkRat (172201) 500000))⟩,
    ⟨345, true, ((mkRat (318783) 1000000))⟩,
    ⟨368, true, ((mkRat (160619) 500000))⟩,
    ⟨359, true, ((mkRat (78831) 500000))⟩,
    ⟨569, true, ((mkRat (23621) 200000))⟩,
    ⟨367, true, ((mkRat (85183) 500000))⟩,
    ⟨45, false, ((mkRat (36077) 62500))⟩,
    ⟨568, true, ((mkRat (6181) 50000))⟩,
    ⟨145, true, ((mkRat (120843) 1000000))⟩,
    ⟨168, true, ((mkRat (64001) 500000))⟩,
    ⟨467, true, ((mkRat (46591) 250000))⟩,
    ⟨468, true, ((mkRat (130923) 1000000))⟩,
    ⟨678, true, ((mkRat (61613) 500000))⟩,
    ⟨16, true, ((mkRat (7073) 50000))⟩,
    ⟨69, true, ((mkRat (15783) 125000))⟩,
    ⟨189, true, ((mkRat (139647) 1000000))⟩,
    ⟨36, true, ((mkRat (85147) 250000))⟩,
    ⟨19, true, ((mkRat (90181) 250000))⟩,
    ⟨39, true, ((mkRat (171831) 500000))⟩,
    ⟨137, true, ((mkRat (178183) 500000))⟩,
    ⟨158, true, ((mkRat (172311) 500000))⟩,
    ⟨159, true, ((mkRat (60821) 200000))⟩,
    ⟨458, true, ((mkRat (347543) 1000000))⟩,
    ⟨15, true, ((mkRat (52267) 500000))⟩,
    ⟨168, true, ((mkRat (128003) 1000000))⟩,
    ⟨147, true, ((mkRat (110663) 1000000))⟩,
    ⟨357, true, ((mkRat (163173) 1000000))⟩,
    ⟨189, true, ((mkRat (139677) 1000000))⟩,
    ⟨369, true, ((mkRat (135319) 1000000))⟩,
    ⟨356, true, ((mkRat (26569) 200000))⟩,
    ⟨37, true, ((mkRat (349173) 1000000))⟩,
    ⟨139, true, ((mkRat (321319) 1000000))⟩,
    ⟨345, true, ((mkRat (63769) 200000))⟩,
    ⟨368, true, ((mkRat (321319) 1000000))⟩,
    ⟨359, true, ((mkRat (78927) 500000))⟩,
    ⟨569, true, ((mkRat (59071) 500000))⟩,
    ⟨367, true, ((mkRat (2671) 15625))⟩,
    ⟨45, false, ((mkRat (57717) 100000))⟩,
    ⟨568, true, ((mkRat (12363) 100000))⟩,
    ⟨168, true, ((mkRat (16001) 125000))⟩,
    ⟨467, true, ((mkRat (93183) 500000))⟩,
    ⟨468, true, ((mkRat (1639) 12500))⟩,
    ⟨678, true, ((mkRat (123227) 1000000))⟩,
    ⟨16, true, ((mkRat (28293) 200000))⟩,
    ⟨69, true, ((mkRat (15787) 125000))⟩,
    ⟨36, true, ((mkRat (42577) 125000))⟩,
    ⟨19, true, ((mkRat (360761) 1000000))⟩,
    ⟨39, true, ((mkRat (171927) 500000))⟩,
    ⟨137, true, ((mkRat (22309) 62500))⟩,
    ⟨159, true, ((mkRat (152071) 500000))⟩,
    ⟨458, true, ((mkRat (1391) 4000))⟩,
    ⟨15, true, ((mkRat (104539) 1000000))⟩,
    ⟨357, true, ((mkRat (102) 625))⟩,
    ⟨369, true, ((mkRat (4229) 31250))⟩,
    ⟨356, true, ((mkRat (33213) 250000))⟩,
    ⟨37, true, ((mkRat (873) 2500))⟩,
    ⟨139, true, ((mkRat (20083) 62500))⟩,
    ⟨345, true, ((mkRat (79713) 250000))⟩,
    ⟨368, true, ((mkRat (20083) 62500))⟩,
    ⟨359, true, ((mkRat (78939) 500000))⟩,
    ⟨569, true, ((mkRat (118147) 1000000))⟩,
    ⟨367, true, ((mkRat (85529) 500000))⟩,
    ⟨45, false, ((mkRat (577163) 1000000))⟩,
    ⟨568, true, ((mkRat (123631) 1000000))⟩,
    ⟨468, true, ((mkRat (131151) 1000000))⟩,
    ⟨16, true, ((mkRat (70733) 500000))⟩,
    ⟨69, true, ((mkRat (1263) 10000))⟩,
    ⟨137, true, ((mkRat (178529) 500000))⟩,
    ⟨458, true, ((mkRat (173891) 500000))⟩,
    ⟨357, true, ((mkRat (163203) 1000000))⟩,
    ⟨369, true, ((mkRat (135329) 1000000))⟩,
    ⟨356, true, ((mkRat (132853) 1000000))⟩,
    ⟨37, true, ((mkRat (349203) 1000000))⟩,
    ⟨139, true, ((mkRat (321329) 1000000))⟩,
    ⟨345, true, ((mkRat (318853) 1000000))⟩,
    ⟨368, true, ((mkRat (321329) 1000000))⟩,
    ⟨367, true, ((mkRat (4277) 25000))⟩,
    ⟨45, false, ((mkRat (288581) 500000))⟩,
    ⟨568, true, ((mkRat (7727) 62500))⟩,
    ⟨468, true, ((mkRat (32789) 250000))⟩,
    ⟨137, true, ((mkRat (8927) 25000))⟩,
    ⟨458, true, ((mkRat (86947) 250000))⟩,
    ⟨357, true, ((mkRat (40801) 250000))⟩,
    ⟨37, true, ((mkRat (87301) 250000))⟩,
    ⟨367, true, ((mkRat (42771) 250000))⟩,
    ⟨468, true, ((mkRat (131157) 1000000))⟩,
    ⟨137, true, ((mkRat (89271) 250000))⟩,
    ⟨458, true, ((mkRat (347789) 1000000))⟩]
theorem bittt_node_rpmpmmpppmmmppppStage1Records_eq : bittt_node_rpmpmmpppmmmppppStage1Records = bittt_node_rpmpmmpppmmmppppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmppppStage1Area0_checked :
    bittt_node_rpmpmmpppmmmppppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 bittt_node_rpmpmmpppmmmppppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Area1_checked :
    bittt_node_rpmpmmpppmmmppppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 bittt_node_rpmpmmpppmmmppppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Area2_checked :
    bittt_node_rpmpmmpppmmmppppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 bittt_node_rpmpmmpppmmmppppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Area3_checked :
    bittt_node_rpmpmmpppmmmppppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 bittt_node_rpmpmmpppmmmppppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Area4_checked :
    bittt_node_rpmpmmpppmmmppppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 bittt_node_rpmpmmpppmmmppppStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Area5_checked :
    bittt_node_rpmpmmpppmmmppppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 bittt_node_rpmpmmpppmmmppppStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Area6_checked :
    bittt_node_rpmpmmpppmmmppppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 bittt_node_rpmpmmpppmmmppppStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Area7_checked :
    bittt_node_rpmpmmpppmmmppppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 bittt_node_rpmpmmpppmmmppppStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Area8_checked :
    bittt_node_rpmpmmpppmmmppppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 bittt_node_rpmpmmpppmmmppppStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Area9_checked :
    bittt_node_rpmpmmpppmmmppppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 bittt_node_rpmpmmpppmmmppppStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Area10_checked :
    bittt_node_rpmpmmpppmmmppppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 bittt_node_rpmpmmpppmmmppppStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Area11_checked :
    bittt_node_rpmpmmpppmmmppppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 bittt_node_rpmpmmpppmmmppppStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Area12_checked :
    bittt_node_rpmpmmpppmmmppppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 bittt_node_rpmpmmpppmmmppppStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Area13_checked :
    bittt_node_rpmpmmpppmmmppppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 bittt_node_rpmpmmpppmmmppppStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Area14_checked :
    bittt_node_rpmpmmpppmmmppppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 bittt_node_rpmpmmpppmmmppppStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Area15_checked :
    bittt_node_rpmpmmpppmmmppppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 bittt_node_rpmpmmpppmmmppppStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Area16_checked :
    bittt_node_rpmpmmpppmmmppppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 bittt_node_rpmpmmpppmmmppppStage1Records (192,10) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Area_checked :
    bittt_node_rpmpmmpppmmmppppStage1.area.check .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmppppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 10)] bittt_node_rpmpmmpppmmmppppStage1Records_eq (by decide +kernel) bittt_node_rpmpmmpppmmmppppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmppppStage1Area0_checked, bittt_node_rpmpmmpppmmmppppStage1Area1_checked, bittt_node_rpmpmmpppmmmppppStage1Area2_checked, bittt_node_rpmpmmpppmmmppppStage1Area3_checked, bittt_node_rpmpmmpppmmmppppStage1Area4_checked, bittt_node_rpmpmmpppmmmppppStage1Area5_checked, bittt_node_rpmpmmpppmmmppppStage1Area6_checked, bittt_node_rpmpmmpppmmmppppStage1Area7_checked, bittt_node_rpmpmmpppmmmppppStage1Area8_checked, bittt_node_rpmpmmpppmmmppppStage1Area9_checked, bittt_node_rpmpmmpppmmmppppStage1Area10_checked, bittt_node_rpmpmmpppmmmppppStage1Area11_checked, bittt_node_rpmpmmpppmmmppppStage1Area12_checked, bittt_node_rpmpmmpppmmmppppStage1Area13_checked, bittt_node_rpmpmmpppmmmppppStage1Area14_checked, bittt_node_rpmpmmpppmmmppppStage1Area15_checked, bittt_node_rpmpmmpppmmmppppStage1Area16_checked]

theorem bittt_node_rpmpmmpppmmmppppStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppStage1.coordinate.factors (0,5)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 bittt_node_rpmpmmpppmmmppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Factors_checked : bittt_node_rpmpmmpppmmmppppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 bittt_node_rpmpmmpppmmmppppStage1Records) = true := by
  apply list_all_of_slices [(0, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmppppStage1Factors0_checked]

def bittt_node_rpmpmmpppmmmppppStage1CutData1 : List Cut := (bittt_node_rpmpmmpppmmmppppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmmmppppStage1CutBox1 : Box := [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (104813) 1000000), (mkRat (286919) 1000000)), ((mkRat (104813) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (61719) 100000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (24219) 100000), (mkRat (606049) 1000000)), ((mkRat (183001) 500000), (mkRat (191471) 250000)), ((mkRat (453461) 500000), 1), ((mkRat (461897) 1000000), (mkRat (880041) 1000000)), ((mkRat (249269) 500000), (mkRat (880043) 1000000)), ((mkRat (839739) 1000000), 1), ((mkRat (18803) 40000), (mkRat (423007) 500000)), ((mkRat (239339) 500000), (mkRat (169433) 200000))]
theorem bittt_node_rpmpmmpppmmmppppStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1CutData1 = some bittt_node_rpmpmmpppmmmppppStage1CutBox1 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1.coordinate.updates = some bittt_node_rpmpmmpppmmmppppStage1.coordinate.final := by
  exact bittt_node_rpmpmmpppmmmppppStage1Cut1_checked

theorem bittt_node_rpmpmmpppmmmppppStage1Coordinate_checked :
    bittt_node_rpmpmmpppmmmppppStage1.coordinate.check .bittt bittt_node_rpmpmmpppmmmppppStage1Input bittt_node_rpmpmmpppmmmppppStage1Facts5 bittt_node_rpmpmmpppmmmppppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmmppppStage1Factors_checked bittt_node_rpmpmmpppmmmppppStage1Cuts_checked

theorem bittt_node_rpmpmmpppmmmppppStage1_checked : bittt_node_rpmpmmpppmmmppppStage1.check .bittt bittt_node_rpmpmmpppmmmppppStage1Input (Bracket.fact (1, 6, 9) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmmppppStage1Signs_checked bittt_node_rpmpmmpppmmmppppStage1Area_checked (bittt_node_rpmpmmpppmmmppppStage1Records_eq ▸ bittt_node_rpmpmmpppmmmppppStage1Coordinate_checked)

def bittt_node_rpmpmmpppmmmppppEndInput : Box := [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (104813) 1000000), (mkRat (286919) 1000000)), ((mkRat (104813) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (61719) 100000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (24219) 100000), (mkRat (606049) 1000000)), ((mkRat (183001) 500000), (mkRat (191471) 250000)), ((mkRat (453461) 500000), 1), ((mkRat (461897) 1000000), (mkRat (880041) 1000000)), ((mkRat (249269) 500000), (mkRat (880043) 1000000)), ((mkRat (839739) 1000000), 1), ((mkRat (18803) 40000), (mkRat (423007) 500000)), ((mkRat (239339) 500000), (mkRat (169433) 200000))]

def bittt_node_rpmpmmpppmmmppppEndFacts0 : List SFact := (Bracket.fact (1, 6, 9) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))))

def bittt_node_rpmpmmpppmmmppppEndSignData1 : List SignStep := (bittt_node_rpmpmmpppmmmppppEnd.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmppppEndFacts1 : List SFact := bittt_node_rpmpmmpppmmmppppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppppEndFacts0
theorem bittt_node_rpmpmmpppmmmppppEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts0 bittt_node_rpmpmmpppmmmppppEndSignData1 = some bittt_node_rpmpmmpppmmmppppEndFacts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppppEndSignData2 : List SignStep := (bittt_node_rpmpmmpppmmmppppEnd.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmppppEndFacts2 : List SFact := bittt_node_rpmpmmpppmmmppppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppppEndFacts1
theorem bittt_node_rpmpmmpppmmmppppEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts1 bittt_node_rpmpmmpppmmmppppEndSignData2 = some bittt_node_rpmpmmpppmmmppppEndFacts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppppEndSignData3 : List SignStep := (bittt_node_rpmpmmpppmmmppppEnd.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmppppEndFacts3 : List SFact := bittt_node_rpmpmmpppmmmppppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppppEndFacts2
theorem bittt_node_rpmpmmpppmmmppppEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts2 bittt_node_rpmpmmpppmmmppppEndSignData3 = some bittt_node_rpmpmmpppmmmppppEndFacts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppppEndSignData4 : List SignStep := (bittt_node_rpmpmmpppmmmppppEnd.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmppppEndFacts4 : List SFact := bittt_node_rpmpmmpppmmmppppEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppppEndFacts3
theorem bittt_node_rpmpmmpppmmmppppEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts3 bittt_node_rpmpmmpppmmmppppEndSignData4 = some bittt_node_rpmpmmpppmmmppppEndFacts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmppppEndSignData5 : List SignStep := (bittt_node_rpmpmmpppmmmppppEnd.signs.drop 32).take 7
def bittt_node_rpmpmmpppmmmppppEndFacts5 : List SFact := bittt_node_rpmpmmpppmmmppppEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmppppEndFacts4
theorem bittt_node_rpmpmmpppmmmppppEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts4 bittt_node_rpmpmmpppmmmppppEndSignData5 = some bittt_node_rpmpmmpppmmmppppEndFacts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts0 bittt_node_rpmpmmpppmmmppppEnd.signs = some bittt_node_rpmpmmpppmmmppppEndFacts5 := by
  let chunks := bittt_node_rpmpmmpppmmmppppEndSignData1 ++ (bittt_node_rpmpmmpppmmmppppEndSignData2 ++ (bittt_node_rpmpmmpppmmmppppEndSignData3 ++ (bittt_node_rpmpmmpppmmmppppEndSignData4 ++ (bittt_node_rpmpmmpppmmmppppEndSignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmppppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts0 steps = some bittt_node_rpmpmmpppmmmppppEndFacts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmppppEndSigns1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmppppEndSigns2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmppppEndSigns3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmppppEndSigns4_checked (bittt_node_rpmpmmpppmmmppppEndSigns5_checked)))))

theorem bittt_node_rpmpmmpppmmmppppEndSeeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndSeeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndSeeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndSeeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndSeeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndSeeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndSeeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndSeeds7_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndSeeds8_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppEnd.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndSeeds9_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppEnd.area.seeds (72,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndSeeds10_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppEnd.area.seeds (80,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndSeeds11_checked :
    (listSlice bittt_node_rpmpmmpppmmmppppEnd.area.seeds (88,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndSeeds_checked : bittt_node_rpmpmmpppmmmppppEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 8), (80, 8), (88, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmppppEndSeeds0_checked, bittt_node_rpmpmmpppmmmppppEndSeeds1_checked, bittt_node_rpmpmmpppmmmppppEndSeeds2_checked, bittt_node_rpmpmmpppmmmppppEndSeeds3_checked, bittt_node_rpmpmmpppmmmppppEndSeeds4_checked, bittt_node_rpmpmmpppmmmppppEndSeeds5_checked, bittt_node_rpmpmmpppmmmppppEndSeeds6_checked, bittt_node_rpmpmmpppmmmppppEndSeeds7_checked, bittt_node_rpmpmmpppmmmppppEndSeeds8_checked, bittt_node_rpmpmmpppmmmppppEndSeeds9_checked, bittt_node_rpmpmmpppmmmppppEndSeeds10_checked, bittt_node_rpmpmmpppmmmppppEndSeeds11_checked]

def bittt_node_rpmpmmpppmmmppppEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (445989) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (10801407591) 100000000000))⟩,
    ⟨17, true, ((mkRat (202238617929) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (939024834877) 1000000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨47, true, ((mkRat (719898326803) 1000000000000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨57, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (17908240429) 125000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (48302448963) 500000000000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨158, true, ((mkRat (279) 1000))⟩,
    ⟨159, true, ((mkRat (279) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (22929037111) 125000000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨279, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨457, true, ((mkRat (347) 500))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (787288867849) 1000000000000))⟩,
    ⟨13, false, ((mkRat (887293) 1000000))⟩,
    ⟨14, false, ((mkRat (188564846481) 1000000000000))⟩,
    ⟨17, false, ((mkRat (887293) 1000000))⟩,
    ⟨18, false, ((mkRat (780855993599) 1000000000000))⟩,
    ⟨19, false, ((mkRat (375331150051) 500000000000))⟩,
    ⟨24, false, ((mkRat (887293) 1000000))⟩,
    ⟨28, false, ((mkRat (887293) 1000000))⟩,
    ⟨34, false, ((mkRat (989014235031) 1000000000000))⟩,
    ⟨35, false, ((mkRat (92423557211) 500000000000))⟩,
    ⟨37, false, ((mkRat (392491892207) 500000000000))⟩,
    ⟨38, false, ((mkRat (473873368303) 500000000000))⟩,
    ⟨45, false, ((mkRat (9452519651) 15625000000))⟩,
    ⟨47, false, ((mkRat (951587189739) 1000000000000))⟩,
    ⟨48, false, ((mkRat (792027436193) 1000000000000))⟩,
    ⟨128, false, ((mkRat (3536238319) 4000000000))⟩,
    ⟨137, false, ((mkRat (193807) 250000))⟩,
    ⟨138, false, ((mkRat (106782568821) 125000000000))⟩,
    ⟨145, false, ((mkRat (411915509979) 1000000000000))⟩,
    ⟨147, false, ((mkRat (138085908699) 250000000000))⟩,
    ⟨189, false, ((mkRat (454950470343) 1000000000000))⟩,
    ⟨234, false, ((mkRat (81487609593) 125000000000))⟩,
    ⟨235, false, ((mkRat (53316680957) 250000000000))⟩,
    ⟨238, false, ((mkRat (548503181663) 1000000000000))⟩,
    ⟨245, false, ((mkRat (9104055227) 15625000000))⟩,
    ⟨247, false, ((mkRat (106782483527) 125000000000))⟩,
    ⟨278, false, ((mkRat (529738774547) 1000000000000))⟩,
    ⟨345, false, ((mkRat (704394624803) 1000000000000))⟩,
    ⟨348, false, ((mkRat (69397581801) 100000000000))⟩,
    ⟨358, false, ((mkRat (138307263103) 200000000000))⟩,
    ⟨378, false, ((mkRat (48593422917) 125000000000))⟩,
    ⟨457, false, ((mkRat (776217547149) 1000000000000))⟩,
    ⟨458, false, ((mkRat (534986223) 781250000))⟩,
    ⟨578, false, ((mkRat (73707440329) 125000000000))⟩,
    ⟨678, false, ((mkRat (11396688323) 25000000000))⟩,
    ⟨39, false, ((mkRat (761747) 1000000))⟩,
    ⟨49, false, ((mkRat (191397) 250000))⟩,
    ⟨459, false, ((mkRat (295109) 500000))⟩,
    ⟨15, true, ((mkRat (100757) 1000000))⟩,
    ⟨45, true, ((mkRat (98269) 500000))⟩,
    ⟨58, true, ((mkRat (57637) 500000))⟩,
    ⟨238, true, ((mkRat (50221) 500000))⟩,
    ⟨46, true, ((mkRat (74963) 500000))⟩,
    ⟨147, true, ((mkRat (107371) 1000000))⟩,
    ⟨357, true, ((mkRat (74789) 500000))⟩,
    ⟨89, true, ((mkRat (108833) 1000000))⟩,
    ⟨178, true, ((mkRat (52733) 500000))⟩,
    ⟨189, true, ((mkRat (32713) 250000))⟩,
    ⟨359, true, ((mkRat (22813) 200000))⟩,
    ⟨135, true, ((mkRat (139903) 1000000))⟩,
    ⟨367, true, ((mkRat (149113) 1000000))⟩,
    ⟨369, true, ((mkRat (64423) 500000))⟩,
    ⟨356, true, ((mkRat (25557) 200000))⟩,
    ⟨168, true, ((mkRat (111203) 1000000))⟩,
    ⟨245, true, ((mkRat (34353) 250000))⟩,
    ⟨568, true, ((mkRat (48061) 500000))⟩,
    ⟨89, true, ((mkRat (60471) 500000))⟩,
    ⟨345, false, ((mkRat (699477) 1000000))⟩,
    ⟨36, true, ((mkRat (62757) 200000))⟩,
    ⟨37, true, ((mkRat (167789) 500000))⟩,
    ⟨39, true, ((mkRat (60013) 200000))⟩,
    ⟨39, false, ((mkRat (146761) 200000))⟩,
    ⟨48, true, ((mkRat (167963) 500000))⟩,
    ⟨49, true, ((mkRat (167963) 500000))⟩,
    ⟨78, true, ((mkRat (153471) 500000))⟩,
    ⟨137, true, ((mkRat (335113) 1000000))⟩,
    ⟨139, true, ((mkRat (157423) 500000))⟩,
    ⟨158, true, ((mkRat (12013) 40000))⟩,
    ⟨345, true, ((mkRat (62757) 200000))⟩,
    ⟨368, true, ((mkRat (157423) 500000))⟩,
    ⟨357, true, ((mkRat (30051) 200000))⟩,
    ⟨359, true, ((mkRat (28733) 200000))⟩,
    ⟨569, true, ((mkRat (7197) 62500))⟩,
    ⟨468, true, ((mkRat (15387) 125000))⟩,
    ⟨678, true, ((mkRat (121049) 1000000))⟩,
    ⟨45, false, ((mkRat (58223) 100000))⟩,
    ⟨58, true, ((mkRat (23717) 200000))⟩,
    ⟨568, true, ((mkRat (61303) 500000))⟩,
    ⟨139, false, ((mkRat (617659) 1000000))⟩,
    ⟨149, true, ((mkRat (23347) 200000))⟩,
    ⟨145, true, ((mkRat (119581) 1000000))⟩,
    ⟨159, false, ((mkRat (63867) 100000))⟩,
    ⟨19, false, ((mkRat (732289) 1000000))⟩,
    ⟨149, false, ((mkRat (46281) 100000))⟩,
    ⟨567, true, ((mkRat (99389) 500000))⟩,
    ⟨168, true, ((mkRat (31049) 250000))⟩,
    ⟨467, true, ((mkRat (36621) 200000))⟩,
    ⟨678, true, ((mkRat (30583) 250000))⟩,
    ⟨16, true, ((mkRat (140963) 1000000))⟩,
    ⟨46, true, ((mkRat (7549) 50000))⟩,
    ⟨368, false, ((mkRat (601383) 1000000))⟩,
    ⟨39, false, ((mkRat (358847) 500000))⟩,
    ⟨69, true, ((mkRat (122691) 1000000))⟩,
    ⟨139, false, ((mkRat (605679) 1000000))⟩,
    ⟨189, true, ((mkRat (133719) 1000000))⟩,
    ⟨239, false, ((mkRat (53707) 125000))⟩,
    ⟨149, true, ((mkRat (121763) 1000000))⟩,
    ⟨36, true, ((mkRat (169359) 500000))⟩,
    ⟨368, false, ((mkRat (74889) 125000))⟩,
    ⟨239, true, ((mkRat (51917) 500000))⟩,
    ⟨249, false, ((mkRat (79137) 125000))⟩,
    ⟨247, true, ((mkRat (190329) 500000))⟩,
    ⟨19, true, ((mkRat (178327) 500000))⟩,
    ⟨39, true, ((mkRat (65933) 200000))⟩,
    ⟨48, true, ((mkRat (91769) 250000))⟩,
    ⟨158, true, ((mkRat (169901) 500000))⟩,
    ⟨159, true, ((mkRat (9411) 31250))⟩,
    ⟨458, true, ((mkRat (169351) 500000))⟩,
    ⟨15, true, ((mkRat (104007) 1000000))⟩,
    ⟨168, true, ((mkRat (127093) 1000000))⟩,
    ⟨147, true, ((mkRat (27623) 250000))⟩,
    ⟨357, true, ((mkRat (80487) 500000))⟩,
    ⟨189, true, ((mkRat (34757) 250000))⟩,
    ⟨369, true, ((mkRat (134557) 1000000))⟩,
    ⟨356, true, ((mkRat (66129) 500000))⟩,
    ⟨37, true, ((mkRat (173487) 500000))⟩,
    ⟨139, true, ((mkRat (320557) 1000000))⟩,
    ⟨158, true, ((mkRat (342699) 1000000))⟩,
    ⟨345, true, ((mkRat (159129) 500000))⟩,
    ⟨368, true, ((mkRat (320557) 1000000))⟩,
    ⟨359, true, ((mkRat (156111) 1000000))⟩,
    ⟨569, true, ((mkRat (11779) 100000))⟩,
    ⟨468, true, ((mkRat (127807) 1000000))⟩,
    ⟨45, false, ((mkRat (577757) 1000000))⟩,
    ⟨568, true, ((mkRat (61717) 500000))⟩,
    ⟨145, true, ((mkRat (120829) 1000000))⟩,
    ⟨159, false, ((mkRat (9703) 15625))⟩,
    ⟨567, true, ((mkRat (7961) 40000))⟩,
    ⟨168, true, ((mkRat (31977) 250000))⟩,
    ⟨467, true, ((mkRat (186323) 1000000))⟩,
    ⟨468, true, ((mkRat (32449) 250000))⟩,
    ⟨678, true, ((mkRat (123219) 1000000))⟩,
    ⟨16, true, ((mkRat (28279) 200000))⟩,
    ⟨69, true, ((mkRat (31511) 250000))⟩,
    ⟨189, true, ((mkRat (69709) 500000))⟩,
    ⟨149, true, ((mkRat (7617) 62500))⟩,
    ⟨36, true, ((mkRat (5318) 15625))⟩,
    ⟨346, false, ((mkRat (25181) 62500))⟩,
    ⟨368, false, ((mkRat (299551) 500000))⟩,
    ⟨469, false, ((mkRat (357027) 1000000))⟩,
    ⟨19, true, ((mkRat (360439) 1000000))⟩,
    ⟨39, true, ((mkRat (342111) 1000000))⟩,
    ⟨158, true, ((mkRat (172171) 500000))⟩,
    ⟨159, true, ((mkRat (30379) 100000))⟩,
    ⟨369, false, ((mkRat (206551) 500000))⟩,
    ⟨458, true, ((mkRat (34623) 100000))⟩,
    ⟨15, true, ((mkRat (52249) 500000))⟩,
    ⟨168, true, ((mkRat (3999) 31250))⟩,
    ⟨147, true, ((mkRat (110661) 1000000))⟩,
    ⟨357, true, ((mkRat (8147) 50000))⟩,
    ⟨189, true, ((mkRat (139639) 1000000))⟩,
    ⟨369, true, ((mkRat (67619) 500000))⟩,
    ⟨356, true, ((mkRat (132783) 1000000))⟩,
    ⟨37, true, ((mkRat (17447) 50000))⟩,
    ⟨139, true, ((mkRat (160619) 500000))⟩,
    ⟨158, true, ((mkRat (172201) 500000))⟩,
    ⟨345, true, ((mkRat (318783) 1000000))⟩,
    ⟨368, true, ((mkRat (160619) 500000))⟩,
    ⟨359, true, ((mkRat (78831) 500000))⟩,
    ⟨569, true, ((mkRat (23621) 200000))⟩,
    ⟨45, false, ((mkRat (36077) 62500))⟩,
    ⟨568, true, ((mkRat (6181) 50000))⟩,
    ⟨145, true, ((mkRat (120843) 1000000))⟩,
    ⟨168, true, ((mkRat (64001) 500000))⟩,
    ⟨467, true, ((mkRat (46591) 250000))⟩,
    ⟨468, true, ((mkRat (130923) 1000000))⟩,
    ⟨678, true, ((mkRat (61613) 500000))⟩,
    ⟨16, true, ((mkRat (7073) 50000))⟩,
    ⟨69, true, ((mkRat (15783) 125000))⟩,
    ⟨189, true, ((mkRat (139647) 1000000))⟩,
    ⟨36, true, ((mkRat (85147) 250000))⟩,
    ⟨18, true, ((mkRat (181231) 500000))⟩,
    ⟨19, true, ((mkRat (90181) 250000))⟩,
    ⟨39, true, ((mkRat (171831) 500000))⟩,
    ⟨158, true, ((mkRat (172311) 500000))⟩,
    ⟨159, true, ((mkRat (60821) 200000))⟩,
    ⟨458, true, ((mkRat (347543) 1000000))⟩,
    ⟨15, true, ((mkRat (20907) 200000))⟩,
    ⟨168, true, ((mkRat (128003) 1000000))⟩,
    ⟨147, true, ((mkRat (110663) 1000000))⟩,
    ⟨357, true, ((mkRat (163173) 1000000))⟩,
    ⟨189, true, ((mkRat (139677) 1000000))⟩,
    ⟨369, true, ((mkRat (135319) 1000000))⟩,
    ⟨356, true, ((mkRat (26569) 200000))⟩,
    ⟨258, true, ((mkRat (183471) 1000000))⟩,
    ⟨67, true, ((mkRat (21413) 125000))⟩,
    ⟨37, true, ((mkRat (349173) 1000000))⟩,
    ⟨139, true, ((mkRat (321319) 1000000))⟩,
    ⟨345, true, ((mkRat (63769) 200000))⟩,
    ⟨368, true, ((mkRat (321319) 1000000))⟩,
    ⟨359, true, ((mkRat (78927) 500000))⟩,
    ⟨569, true, ((mkRat (59071) 500000))⟩,
    ⟨45, false, ((mkRat (57717) 100000))⟩,
    ⟨568, true, ((mkRat (12363) 100000))⟩,
    ⟨256, true, ((mkRat (102849) 1000000))⟩,
    ⟨168, true, ((mkRat (16001) 125000))⟩,
    ⟨467, true, ((mkRat (93183) 500000))⟩,
    ⟨468, true, ((mkRat (1639) 12500))⟩,
    ⟨678, true, ((mkRat (123227) 1000000))⟩,
    ⟨16, true, ((mkRat (28293) 200000))⟩,
    ⟨69, true, ((mkRat (15787) 125000))⟩,
    ⟨36, true, ((mkRat (42577) 125000))⟩,
    ⟨18, true, ((mkRat (362473) 1000000))⟩,
    ⟨19, true, ((mkRat (360761) 1000000))⟩,
    ⟨26, true, ((mkRat (288849) 1000000))⟩,
    ⟨39, true, ((mkRat (171927) 500000))⟩,
    ⟨158, true, ((mkRat (172319) 500000))⟩,
    ⟨159, true, ((mkRat (152071) 500000))⟩,
    ⟨458, true, ((mkRat (1391) 4000))⟩,
    ⟨15, true, ((mkRat (5227) 50000))⟩,
    ⟨357, true, ((mkRat (102) 625))⟩,
    ⟨189, true, ((mkRat (139679) 1000000))⟩,
    ⟨369, true, ((mkRat (4229) 31250))⟩,
    ⟨356, true, ((mkRat (33213) 250000))⟩,
    ⟨258, true, ((mkRat (11467) 62500))⟩,
    ⟨139, true, ((mkRat (20083) 62500))⟩,
    ⟨345, true, ((mkRat (79713) 250000))⟩,
    ⟨368, true, ((mkRat (20083) 62500))⟩,
    ⟨359, true, ((mkRat (78939) 500000))⟩,
    ⟨569, true, ((mkRat (118147) 1000000))⟩,
    ⟨45, false, ((mkRat (577163) 1000000))⟩,
    ⟨568, true, ((mkRat (123631) 1000000))⟩,
    ⟨268, false, ((mkRat (160073) 250000))⟩,
    ⟨468, true, ((mkRat (131151) 1000000))⟩,
    ⟨16, true, ((mkRat (70733) 500000))⟩,
    ⟨69, true, ((mkRat (1263) 10000))⟩,
    ⟨18, true, ((mkRat (181237) 500000))⟩,
    ⟨39, true, ((mkRat (171939) 500000))⟩,
    ⟨458, true, ((mkRat (173891) 500000))⟩,
    ⟨459, true, ((mkRat (304147) 1000000))⟩,
    ⟨357, true, ((mkRat (163203) 1000000))⟩,
    ⟨369, true, ((mkRat (135329) 1000000))⟩,
    ⟨356, true, ((mkRat (132853) 1000000))⟩,
    ⟨37, true, ((mkRat (349203) 1000000))⟩,
    ⟨139, true, ((mkRat (321329) 1000000))⟩,
    ⟨345, true, ((mkRat (318853) 1000000))⟩,
    ⟨368, true, ((mkRat (321329) 1000000))⟩,
    ⟨249, true, ((mkRat (130917) 1000000))⟩,
    ⟨359, true, ((mkRat (157881) 1000000))⟩,
    ⟨45, false, ((mkRat (288581) 500000))⟩,
    ⟨568, true, ((mkRat (7727) 62500))⟩,
    ⟨168, false, ((mkRat (109983) 250000))⟩,
    ⟨89, false, ((mkRat (89723) 200000))⟩,
    ⟨468, true, ((mkRat (32789) 250000))⟩,
    ⟨79, false, ((mkRat (453571) 1000000))⟩,
    ⟨39, true, ((mkRat (343881) 1000000))⟩,
    ⟨458, true, ((mkRat (86947) 250000))⟩,
    ⟨257, true, ((mkRat (149571) 1000000))⟩,
    ⟨27, true, ((mkRat (335571) 1000000))⟩,
    ⟨359, true, ((mkRat (78941) 500000))⟩,
    ⟨468, true, ((mkRat (131157) 1000000))⟩,
    ⟨358, true, ((mkRat (171941) 500000))⟩]
theorem bittt_node_rpmpmmpppmmmppppEndRecords_eq : bittt_node_rpmpmmpppmmmppppEndRecords = bittt_node_rpmpmmpppmmmppppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmppppEndArea0_checked :
    bittt_node_rpmpmmpppmmmppppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 bittt_node_rpmpmmpppmmmppppEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndArea1_checked :
    bittt_node_rpmpmmpppmmmppppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 bittt_node_rpmpmmpppmmmppppEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndArea2_checked :
    bittt_node_rpmpmmpppmmmppppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 bittt_node_rpmpmmpppmmmppppEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndArea3_checked :
    bittt_node_rpmpmmpppmmmppppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 bittt_node_rpmpmmpppmmmppppEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndArea4_checked :
    bittt_node_rpmpmmpppmmmppppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 bittt_node_rpmpmmpppmmmppppEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndArea5_checked :
    bittt_node_rpmpmmpppmmmppppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 bittt_node_rpmpmmpppmmmppppEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndArea6_checked :
    bittt_node_rpmpmmpppmmmppppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 bittt_node_rpmpmmpppmmmppppEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndArea7_checked :
    bittt_node_rpmpmmpppmmmppppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 bittt_node_rpmpmmpppmmmppppEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndArea8_checked :
    bittt_node_rpmpmmpppmmmppppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 bittt_node_rpmpmmpppmmmppppEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndArea9_checked :
    bittt_node_rpmpmmpppmmmppppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 bittt_node_rpmpmmpppmmmppppEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndArea10_checked :
    bittt_node_rpmpmmpppmmmppppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 bittt_node_rpmpmmpppmmmppppEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndArea11_checked :
    bittt_node_rpmpmmpppmmmppppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 bittt_node_rpmpmmpppmmmppppEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndArea12_checked :
    bittt_node_rpmpmmpppmmmppppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 bittt_node_rpmpmmpppmmmppppEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndArea13_checked :
    bittt_node_rpmpmmpppmmmppppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 bittt_node_rpmpmmpppmmmppppEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndArea14_checked :
    bittt_node_rpmpmmpppmmmppppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 bittt_node_rpmpmmpppmmmppppEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndArea15_checked :
    bittt_node_rpmpmmpppmmmppppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 bittt_node_rpmpmmpppmmmppppEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndArea16_checked :
    bittt_node_rpmpmmpppmmmppppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 bittt_node_rpmpmmpppmmmppppEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndArea17_checked :
    bittt_node_rpmpmmpppmmmppppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 bittt_node_rpmpmmpppmmmppppEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndArea18_checked :
    bittt_node_rpmpmmpppmmmppppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 bittt_node_rpmpmmpppmmmppppEndRecords (216,1) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmppppEndArea_checked :
    bittt_node_rpmpmmpppmmmppppEnd.area.check .bittt bittt_node_rpmpmmpppmmmppppEndInput bittt_node_rpmpmmpppmmmppppEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmppppEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 1)] bittt_node_rpmpmmpppmmmppppEndRecords_eq (by decide +kernel) bittt_node_rpmpmmpppmmmppppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmppppEndArea0_checked, bittt_node_rpmpmmpppmmmppppEndArea1_checked, bittt_node_rpmpmmpppmmmppppEndArea2_checked, bittt_node_rpmpmmpppmmmppppEndArea3_checked, bittt_node_rpmpmmpppmmmppppEndArea4_checked, bittt_node_rpmpmmpppmmmppppEndArea5_checked, bittt_node_rpmpmmpppmmmppppEndArea6_checked, bittt_node_rpmpmmpppmmmppppEndArea7_checked, bittt_node_rpmpmmpppmmmppppEndArea8_checked, bittt_node_rpmpmmpppmmmppppEndArea9_checked, bittt_node_rpmpmmpppmmmppppEndArea10_checked, bittt_node_rpmpmmpppmmmppppEndArea11_checked, bittt_node_rpmpmmpppmmmppppEndArea12_checked, bittt_node_rpmpmmpppmmmppppEndArea13_checked, bittt_node_rpmpmmpppmmmppppEndArea14_checked, bittt_node_rpmpmmpppmmmppppEndArea15_checked, bittt_node_rpmpmmpppmmmppppEndArea16_checked, bittt_node_rpmpmmpppmmmppppEndArea17_checked, bittt_node_rpmpmmpppmmmppppEndArea18_checked]

theorem bittt_node_rpmpmmpppmmmppppEnd_checked : bittt_node_rpmpmmpppmmmppppEnd.check .bittt bittt_node_rpmpmmpppmmmppppEndInput (Bracket.fact (1, 6, 9) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))) = true := by
  apply WeightedLeaf.check_of_parts bittt_node_rpmpmmpppmmmppppEndSigns_checked bittt_node_rpmpmmpppmmmppppEndArea_checked
  rw [← bittt_node_rpmpmmpppmmmppppEndRecords_eq]
  decide +kernel

def bittt_node_rpmpmmpppmmmpppp : Branch :=
  .refine bittt_node_rpmpmmpppmmmppppStage0 (.refine bittt_node_rpmpmmpppmmmppppStage1 (.weighted bittt_node_rpmpmmpppmmmppppEnd))

theorem bittt_node_rpmpmmpppmmmpppp_checked : bittt_node_rpmpmmpppmmmpppp.check .bittt [((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (445989) 1000000), (mkRat (887293) 1000000)), ((mkRat (104813) 1000000), (mkRat (286919) 1000000)), ((mkRat (104813) 1000000), (mkRat (212517) 1000000)), ((mkRat (112953) 500000), (mkRat (309959) 500000)), ((mkRat (1823) 15625), (mkRat (8341) 40000)), ((mkRat (238527) 1000000), (mkRat (130677) 200000)), ((mkRat (18281) 50000), (mkRat (198141) 250000)), ((mkRat (453461) 500000), 1), ((mkRat (45129) 100000), (mkRat (880041) 1000000)), ((mkRat (96497) 200000), (mkRat (880043) 1000000)), ((mkRat (839739) 1000000), 1), ((mkRat (117403) 250000), (mkRat (107611) 125000)), ((mkRat (367713) 1000000), (mkRat (847227) 1000000))] (Bracket.fact (1, 6, 9) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))) = true := by
  change bittt_node_rpmpmmpppmmmppppStage0.check .bittt bittt_node_rpmpmmpppmmmppppStage0Input (Bracket.fact (1, 6, 9) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))) && (bittt_node_rpmpmmpppmmmppppStage1.check .bittt bittt_node_rpmpmmpppmmmppppStage1Input (Bracket.fact (1, 6, 9) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))) && (bittt_node_rpmpmmpppmmmppppEnd.check .bittt bittt_node_rpmpmmpppmmmppppEndInput (Bracket.fact (1, 6, 9) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))))) = true
  rw [bittt_node_rpmpmmpppmmmppppStage0_checked, bittt_node_rpmpmmpppmmmppppStage1_checked, bittt_node_rpmpmmpppmmmppppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
