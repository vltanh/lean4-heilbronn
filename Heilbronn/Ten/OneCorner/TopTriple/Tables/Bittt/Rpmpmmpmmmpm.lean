module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmpmmmpm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpmmmpmStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-2164389507) 8000000000)),
    .box (0, 3, 9) true ((mkRat (3555861319) 200000000000)),
    .box (0, 4, 5) false ((mkRat (-10309015529) 1000000000000)),
    .box (0, 4, 6) false ((mkRat (-14362543) 12500000000)),
    .box (0, 4, 9) false ((mkRat (-1324978183) 2500000000)),
    .box (0, 6, 7) false ((mkRat (6170010623) 100000000000)),
    .box (0, 6, 9) false ((mkRat (1961744947) 62500000000)),
    .box (1, 2, 9) true ((mkRat (-61742371879) 500000000000)),
    .box (1, 8, 9) false ((mkRat (1028193481) 15625000000)),
    .box (2, 4, 9) false ((mkRat (-293074463) 12500000000)),
    .box (2, 5, 7) false ((mkRat (16134967233) 250000000000)),
    .box (2, 5, 9) false ((mkRat (954522061) 15625000000)),
    .box (2, 6, 7) false ((mkRat (-8011854613) 100000000000)),
    .box (2, 6, 8) false ((mkRat (8770867) 15625000000)),
    .box (2, 6, 9) false ((mkRat (2439664987) 62500000000)),
    .box (3, 4, 5) true ((mkRat (35675340333) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-15647842861) 250000000000)),
    .box (3, 6, 8) false ((mkRat (-981346983) 100000000000)),
    .box (4, 5, 7) true ((mkRat (-1316136723) 15625000000)),
    .box (4, 5, 9) true ((mkRat (70442358489) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (46006504387) 500000000000)),
    .box (5, 8, 9) false ((mkRat (44302348269) 500000000000)),
    .box (6, 8, 9) false ((mkRat (23659121731) 500000000000)),
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(6, 7, 9), [], 1, ((1, 6, 9), false)⟩ 4 1 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨6, 7, 5, .triangle (0, 1, 2), 5, false⟩,
    .capacity ⟨(4, 5, 7), [6], 9, ((5, 7, 9), false)⟩ true ((mkRat (338207068213) 500000000000)),
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), false),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 5, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (13317) 31250))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (91773) 250000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 7) true, ((mkRat (48536628921) 250000000000))),
    (.floor (0, 2, 8) true, ((mkRat (12175432137) 50000000000))),
    (.floor (0, 3, 4) true, ((mkRat (177479692697) 200000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (31099013559) 100000000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (130797001089) 1000000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 7) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (15301314411) 100000000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.floor (2, 4, 7) false, ((mkRat (29630502337) 100000000000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (87792269721) 100000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (96343) 100000))),
    (.cap (0, 1, 4) false .box, ((mkRat (27114484891) 100000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (72917073693) 200000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (911247) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (990152273973) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (39608998587) 50000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (230665431593) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (948954378591) 1000000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (163330786127) 200000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (105089601309) 125000000000))),
    (.cap (0, 6, 8) false .box, ((mkRat (58002263673) 100000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (563940519039) 1000000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (637668838251) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (704148449193) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (704152269009) 1000000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (319899841289) 500000000000)))], #[⟨.relation (.fan (0, 3, 4) 6), [59, 35, 11], ⟨areaIndex (0, 3, 6), false, ((mkRat (804153) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [69, 38, 44], ⟨areaIndex (4, 8, 9), false, ((mkRat (518153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [8, 15, 9, 11, 71], ⟨areaIndex (0, 4, 5), true, ((mkRat (56691) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 16, 10, 73, 63], ⟨areaIndex (0, 3, 5), true, ((mkRat (144233) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [13, 15, 11, 16, 65], ⟨areaIndex (0, 4, 5), true, ((mkRat (63093) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [14, 16, 75, 20, 63], ⟨areaIndex (0, 5, 9), true, ((mkRat (46701) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 7, 8, 9⟩), [13, 19, 14, 18, 62], ⟨areaIndex (0, 8, 9), true, ((mkRat (136027) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [38, 10, 44, 8, 69], ⟨areaIndex (0, 3, 9), true, ((mkRat (6331) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [38, 1, 26, 8, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (304779) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [35, 75, 45, 8, 67], ⟨areaIndex (0, 4, 6), true, ((mkRat (9239) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [36, 80, 35, 12, 59], ⟨areaIndex (4, 6, 7), true, ((mkRat (26709) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [37, 80, 35, 13, 59], ⟨areaIndex (4, 6, 8), true, ((mkRat (26709) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [36, 13, 48, 8, 62], ⟨areaIndex (3, 4, 8), true, ((mkRat (4547) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [48, 14, 49, 13, 62], ⟨areaIndex (4, 8, 9), true, ((mkRat (136027) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [48, 77, 13, 53, 72], ⟨areaIndex (0, 7, 8), true, ((mkRat (9311) 62500))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [21, 75, 29, 1, 22, 8, 58], ⟨areaIndex (1, 3, 5), true, ((mkRat (118169) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 7), [86, 12, 39, 1, 23, 75, 59], ⟨areaIndex (1, 5, 7), true, ((mkRat (72293) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 6 7), [40, 1, 27, 8, 23, 80, 62], ⟨areaIndex (1, 3, 6), true, ((mkRat (157771) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [38, 2, 14, 86, 78, 24, 59], ⟨areaIndex (1, 5, 9), true, ((mkRat (4257) 40000))⟩⟩,
    ⟨.relation (.six 1 7 3 4 5 6), [34, 27, 45, 23, 35, 87, 66], ⟨areaIndex (3, 5, 6), true, ((mkRat (14483) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [79, 5, 8, 22, 1, 29, 55], ⟨areaIndex (2, 4, 5), true, ((mkRat (62029) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [85, 38, 53, 8, 19, 83, 68], ⟨areaIndex (0, 8, 9), true, ((mkRat (175313) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [12, 44, 19, 83, 14, 42, 61], ⟨areaIndex (4, 7, 9), true, ((mkRat (42309) 250000))⟩⟩,
    ⟨.relation (.six 6 8 0 4 7 9), [93, 17, 19, 82, 14, 52, 62], ⟨areaIndex (6, 8, 9), true, ((mkRat (1603) 12500))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 53, 83, 19, 13, 43, 61], ⟨areaIndex (4, 7, 9), true, ((mkRat (188729) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [79, 59, 56], ⟨areaIndex (0, 1, 3), false, ((mkRat (956519) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [35, 59, 80], ⟨areaIndex (0, 3, 6), false, ((mkRat (749329) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [90, 74, 15], ⟨areaIndex (0, 3, 6), true, ((mkRat (353097) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [43, 78, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (13771) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [44, 78, 92], ⟨areaIndex (0, 3, 8), true, ((mkRat (106647) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [76, 15, 51], ⟨areaIndex (0, 6, 9), true, ((mkRat (139701) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [35, 88, 25], ⟨areaIndex (1, 3, 4), true, ((mkRat (343771) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [81, 25, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (73209) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [35, 90, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (37733) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 43, 95], ⟨areaIndex (3, 4, 7), true, ((mkRat (374729) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 84], ⟨areaIndex (3, 4, 8), true, ((mkRat (322027) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [44, 41, 94], ⟨areaIndex (3, 6, 8), true, ((mkRat (982) 3125))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [45, 82, 50], ⟨areaIndex (4, 5, 8), true, ((mkRat (73209) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [54, 22, 5, 2, 98, 88, 30], ⟨areaIndex (3, 5, 6), true, ((mkRat (127413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [96, 86, 74, 2, 12, 103, 105], ⟨areaIndex (4, 5, 7), true, ((mkRat (175179) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [58, 91, 75, 5, 78, 31, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (50943) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [59, 35, 80, 98, 57, 58], ⟨areaIndex (0, 2, 6), false, ((mkRat (148809) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [59, 35, 80, 98, 12, 105], ⟨areaIndex (4, 6, 7), true, ((mkRat (15141) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [59, 35, 80, 98, 85, 42, 48], ⟨areaIndex (6, 7, 8), true, ((mkRat (98257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [97, 109, 15, 74, 8, 80], ⟨areaIndex (0, 4, 5), true, ((mkRat (138589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [97, 109, 15, 74, 1, 102, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (124123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [60, 43, 19, 78, 13, 106, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (190443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [60, 43, 19, 78, 17, 107, 114], ⟨areaIndex (6, 8, 9), true, ((mkRat (144831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [63, 108, 16, 115, 8, 100], ⟨areaIndex (0, 3, 5), true, ((mkRat (173449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 9, false⟩, [63, 108, 16, 115, 14, 92], ⟨areaIndex (0, 5, 9), true, ((mkRat (108783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 2, 7, false⟩, [63, 108, 16, 115, 6, 32, 33], ⟨areaIndex (2, 5, 7), true, ((mkRat (152421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 7, 9, true⟩, [63, 108, 16, 115, 19, 95, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (103901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [64, 46, 120, 115, 3, 28, 31], ⟨areaIndex (2, 3, 5), true, ((mkRat (20153) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 8, true⟩, [64, 47, 101, 80, 63, 92], ⟨areaIndex (0, 6, 8), false, ((mkRat (275949) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [64, 47, 101, 80, 85, 48, 53], ⟨areaIndex (6, 7, 8), true, ((mkRat (12399) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 4, true⟩, [124, 50, 16, 15, 80, 13], ⟨areaIndex (0, 4, 5), true, ((mkRat (28371) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 0, 3, false⟩, [66, 113, 27, 25, 0, 8, 99], ⟨areaIndex (0, 3, 6), true, ((mkRat (225713) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 2, 5, true⟩, [66, 113, 27, 25, 22, 91, 121], ⟨areaIndex (2, 5, 6), true, ((mkRat (1349) 12500))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [66, 113, 27, 25, 86, 104, 39], ⟨areaIndex (3, 5, 6), true, ((mkRat (34997) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 5, 9, false⟩, [66, 113, 27, 25, 89, 46, 122], ⟨areaIndex (5, 6, 9), true, ((mkRat (66659) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [67, 45, 129, 35, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (70793) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [67, 45, 129, 35, 8, 126], ⟨areaIndex (0, 4, 6), true, ((mkRat (15011) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 5, false⟩, [68, 95, 43, 38, 86, 116, 87], ⟨areaIndex (1, 5, 9), true, ((mkRat (30611) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [69, 117, 44, 38, 8, 100], ⟨areaIndex (0, 3, 9), true, ((mkRat (173543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [69, 117, 44, 38, 59, 63], ⟨areaIndex (0, 4, 9), false, ((mkRat (167293) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [59, 35, 132], ⟨areaIndex (0, 3, 6), false, ((mkRat (747043) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [43, 134, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (359543) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [44, 134, 92], ⟨areaIndex (0, 3, 8), true, ((mkRat (6904) 15625))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [35, 129, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (72197) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [38, 44, 117], ⟨areaIndex (3, 4, 8), true, ((mkRat (376443) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [43, 111, 122], ⟨areaIndex (3, 5, 7), true, ((mkRat (298787) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [44, 41, 118], ⟨areaIndex (3, 6, 8), true, ((mkRat (330831) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [45, 47, 130], ⟨areaIndex (4, 5, 9), true, ((mkRat (159659) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [8, 15, 119, 132, 136], ⟨areaIndex (0, 4, 5), true, ((mkRat (5813) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 16, 138, 144, 63], ⟨areaIndex (0, 3, 5), true, ((mkRat (35937) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [12, 16, 144, 85, 63], ⟨areaIndex (0, 5, 7), true, ((mkRat (52771) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [14, 16, 144, 92, 63], ⟨areaIndex (0, 5, 9), true, ((mkRat (110229) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 7, 8, 9⟩), [13, 19, 14, 85, 62], ⟨areaIndex (0, 8, 9), true, ((mkRat (44241) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [38, 138, 44, 8, 69], ⟨areaIndex (0, 3, 9), true, ((mkRat (175559) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [35, 144, 45, 8, 67], ⟨areaIndex (0, 4, 6), true, ((mkRat (18827) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [105, 150, 35, 12, 59], ⟨areaIndex (4, 6, 7), true, ((mkRat (24437) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [140, 150, 35, 13, 59], ⟨areaIndex (4, 6, 8), true, ((mkRat (61223) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [48, 14, 95, 13, 62], ⟨areaIndex (4, 8, 9), true, ((mkRat (206037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 8⟩), [129, 17, 142, 15, 136], ⟨areaIndex (5, 6, 8), true, ((mkRat (106537) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [48, 148, 13, 53, 72], ⟨areaIndex (0, 7, 8), true, ((mkRat (156323) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [21, 144, 123, 1, 22, 8, 58], ⟨areaIndex (1, 3, 5), true, ((mkRat (121709) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [140, 2, 13, 156, 138, 116, 59], ⟨areaIndex (1, 5, 8), true, ((mkRat (176053) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [8, 27, 105, 131, 137, 25, 62], ⟨areaIndex (1, 3, 6), true, ((mkRat (178113) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [102, 5, 8, 22, 1, 123, 96], ⟨areaIndex (2, 4, 5), true, ((mkRat (259) 2000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [155, 38, 53, 8, 19, 140, 68], ⟨areaIndex (0, 8, 9), true, ((mkRat (187567) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 2 3 4), [3, 110, 28, 146, 4, 141, 59], ⟨areaIndex (2, 5, 7), true, ((mkRat (15999) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 53, 140, 19, 13, 43, 61], ⟨areaIndex (4, 7, 9), true, ((mkRat (197341) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [102, 59, 56], ⟨areaIndex (0, 1, 3), false, ((mkRat (917527) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [35, 59, 150], ⟨areaIndex (0, 3, 6), false, ((mkRat (746537) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [44, 149, 160], ⟨areaIndex (0, 3, 8), true, ((mkRat (228063) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [16, 15, 154], ⟨areaIndex (0, 6, 8), true, ((mkRat (292537) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [147, 15, 130], ⟨areaIndex (0, 6, 9), true, ((mkRat (336547) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [35, 158, 25], ⟨areaIndex (1, 3, 4), true, ((mkRat (364113) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [151, 25, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (61637) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 43, 162], ⟨areaIndex (3, 4, 7), true, ((mkRat (383341) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 153], ⟨areaIndex (3, 4, 8), true, ((mkRat (392037) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [45, 152, 154], ⟨areaIndex (4, 5, 8), true, ((mkRat (321983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [163, 156, 145, 2, 12, 169, 170], ⟨areaIndex (4, 5, 7), true, ((mkRat (18349) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [112, 128, 15, 5, 149, 31, 41], ⟨areaIndex (3, 5, 9), true, ((mkRat (52487) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [59, 35, 150, 127, 12, 170], ⟨areaIndex (4, 6, 7), true, ((mkRat (24699) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [59, 35, 150, 127, 13, 171], ⟨areaIndex (4, 6, 8), true, ((mkRat (62409) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [164, 129, 15, 145, 8, 150], ⟨areaIndex (0, 4, 5), true, ((mkRat (146799) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [164, 129, 15, 145, 1, 168, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (126773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 6, 8, true⟩, [164, 129, 15, 145, 166, 142], ⟨areaIndex (5, 6, 8), true, ((mkRat (54891) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [60, 43, 19, 149, 166, 142, 125], ⟨areaIndex (6, 8, 9), true, ((mkRat (37271) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [63, 172, 16, 177, 8, 165], ⟨areaIndex (0, 3, 5), true, ((mkRat (22881) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 9, false⟩, [63, 172, 16, 177, 14, 160], ⟨areaIndex (0, 5, 9), true, ((mkRat (28187) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [63, 172, 16, 177, 59, 171], ⟨areaIndex (3, 4, 5), false, ((mkRat (628937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 7, 9, true⟩, [63, 172, 16, 177, 19, 162, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (52441) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [135, 143, 182, 177, 3, 28, 31], ⟨areaIndex (2, 3, 5), true, ((mkRat (101089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [135, 47, 167, 150, 155, 48, 53], ⟨areaIndex (6, 7, 8), true, ((mkRat (2501) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 2, 5, true⟩, [66, 175, 27, 25, 22, 159, 161], ⟨areaIndex (2, 5, 6), true, ((mkRat (55033) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [66, 175, 27, 25, 156, 139, 141], ⟨areaIndex (3, 5, 6), true, ((mkRat (19037) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 5, 9, false⟩, [66, 175, 27, 25, 133, 143, 184], ⟨areaIndex (5, 6, 9), true, ((mkRat (14409) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [183, 45, 188, 35, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (142261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [183, 45, 188, 35, 8, 177], ⟨areaIndex (0, 4, 6), true, ((mkRat (6117) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [69, 153, 44, 38, 8, 165], ⟨areaIndex (0, 3, 9), true, ((mkRat (44361) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [69, 153, 44, 38, 156, 178, 157], ⟨areaIndex (1, 5, 9), true, ((mkRat (25911) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [159, 5, 177], ⟨areaIndex (0, 2, 4), true, ((mkRat (369299) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [187, 5, 15], ⟨areaIndex (0, 2, 6), true, ((mkRat (148033) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [59, 35, 191], ⟨areaIndex (0, 3, 6), false, ((mkRat (186057) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [43, 192, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (90861) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [44, 192, 160], ⟨areaIndex (0, 3, 8), true, ((mkRat (458011) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [63, 176, 191], ⟨areaIndex (0, 6, 8), false, ((mkRat (538911) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 5), [16, 15, 179], ⟨areaIndex (0, 6, 8), true, ((mkRat (147891) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [35, 188, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (37637) 100000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [43, 174, 184], ⟨areaIndex (3, 5, 7), true, ((mkRat (37857) 125000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [44, 41, 180], ⟨areaIndex (3, 6, 8), true, ((mkRat (83771) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [45, 47, 189], ⟨areaIndex (4, 5, 9), true, ((mkRat (33009) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 8⟩), [7, 15, 195, 16, 199], ⟨areaIndex (0, 2, 5), true, ((mkRat (46557) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [8, 15, 181, 191, 196], ⟨areaIndex (0, 4, 5), true, ((mkRat (148503) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 16, 198, 206, 63], ⟨areaIndex (0, 3, 5), true, ((mkRat (92171) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [12, 16, 206, 155, 63], ⟨areaIndex (0, 5, 7), true, ((mkRat (53729) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [14, 16, 206, 160, 63], ⟨areaIndex (0, 5, 9), true, ((mkRat (5657) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [38, 198, 44, 8, 69], ⟨areaIndex (0, 3, 9), true, ((mkRat (177693) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [35, 206, 45, 8, 183], ⟨areaIndex (0, 4, 6), true, ((mkRat (153177) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [170, 211, 35, 12, 59], ⟨areaIndex (4, 6, 7), true, ((mkRat (62243) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [171, 211, 35, 13, 59], ⟨areaIndex (4, 6, 8), true, ((mkRat (15729) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [48, 14, 162, 13, 62], ⟨areaIndex (4, 8, 9), true, ((mkRat (42467) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 8⟩), [188, 200, 203, 15, 196], ⟨areaIndex (5, 6, 8), true, ((mkRat (29383) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [48, 160, 13, 53, 72], ⟨areaIndex (0, 7, 8), true, ((mkRat (79113) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [21, 206, 185, 1, 22, 8, 58], ⟨areaIndex (1, 3, 5), true, ((mkRat (61099) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [171, 2, 13, 217, 198, 178, 59], ⟨areaIndex (1, 5, 8), true, ((mkRat (181111) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [8, 27, 170, 190, 197, 25, 62], ⟨areaIndex (1, 3, 6), true, ((mkRat (180053) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [168, 205, 8, 22, 1, 185, 163], ⟨areaIndex (2, 4, 5), true, ((mkRat (17143) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [216, 38, 53, 8, 19, 171, 68], ⟨areaIndex (0, 8, 9), true, ((mkRat (94939) 500000))⟩⟩,
    ⟨.relation (.six 5 7 0 2 3 4), [3, 173, 28, 208, 194, 202, 59], ⟨areaIndex (2, 5, 7), true, ((mkRat (164031) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 53, 171, 19, 13, 43, 61], ⟨areaIndex (4, 7, 9), true, ((mkRat (198913) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [168, 59, 56], ⟨areaIndex (0, 1, 3), false, ((mkRat (179437) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [187, 205, 15], ⟨areaIndex (0, 2, 6), true, ((mkRat (14809) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [35, 59, 211], ⟨areaIndex (0, 3, 6), false, ((mkRat (92997) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [171, 8, 63], ⟨areaIndex (0, 3, 8), true, ((mkRat (462781) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [188, 207, 15], ⟨areaIndex (0, 3, 6), true, ((mkRat (7308) 15625))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [16, 15, 215], ⟨areaIndex (0, 6, 8), true, ((mkRat (75883) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [209, 15, 189], ⟨areaIndex (0, 6, 9), true, ((mkRat (35023) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [35, 219, 25], ⟨areaIndex (1, 3, 4), true, ((mkRat (366053) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [212, 25, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (155243) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 43, 223], ⟨areaIndex (3, 4, 7), true, ((mkRat (384913) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 214], ⟨areaIndex (3, 4, 8), true, ((mkRat (79667) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [45, 213, 215], ⟨areaIndex (4, 5, 8), true, ((mkRat (84091) 250000))⟩⟩,
    ⟨.relation (.contact 0), [224], ⟨areaIndex (0, 2, 4), false, ((mkRat (179437) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [224, 217, 207, 2, 12, 232, 233], ⟨areaIndex (4, 5, 7), true, ((mkRat (92609) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [236, 220, 206, 205, 210, 31, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (52973) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [59, 35, 211, 228, 12, 233], ⟨areaIndex (4, 6, 7), true, ((mkRat (12473) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [59, 35, 211, 228, 13, 234], ⟨areaIndex (4, 6, 8), true, ((mkRat (63403) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [226, 188, 15, 207, 8, 211], ⟨areaIndex (0, 4, 5), true, ((mkRat (74441) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [226, 188, 15, 207, 1, 231, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (31783) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 6, 8, true⟩, [226, 188, 15, 207, 229, 203], ⟨areaIndex (5, 6, 8), true, ((mkRat (23911) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [60, 43, 19, 210, 229, 203, 186], ⟨areaIndex (6, 8, 9), true, ((mkRat (151523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [63, 235, 16, 241, 8, 227], ⟨areaIndex (0, 3, 5), true, ((mkRat (11589) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 9, false⟩, [63, 235, 16, 241, 14, 221], ⟨areaIndex (0, 5, 9), true, ((mkRat (7103) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [63, 235, 16, 241, 59, 234], ⟨areaIndex (3, 4, 5), false, ((mkRat (624263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 7, 9, true⟩, [63, 235, 16, 241, 19, 223, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (105061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 8, true⟩, [63, 240, 229, 211, 63], ⟨areaIndex (0, 6, 8), false, ((mkRat (536671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [135, 204, 246, 241, 3, 28, 31], ⟨areaIndex (2, 3, 5), true, ((mkRat (101153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [135, 47, 230, 211, 216, 48, 53], ⟨areaIndex (6, 7, 8), true, ((mkRat (100251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 2, false⟩, [249, 243, 16, 15, 225, 7], ⟨areaIndex (0, 2, 5), true, ((mkRat (46761) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 2, 5, true⟩, [66, 239, 27, 25, 22, 220, 222], ⟨areaIndex (2, 5, 6), true, ((mkRat (111993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [66, 239, 27, 25, 217, 201, 202], ⟨areaIndex (3, 5, 6), true, ((mkRat (96953) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 5, 9, false⟩, [66, 239, 27, 25, 193, 204, 248], ⟨areaIndex (5, 6, 9), true, ((mkRat (36897) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [247, 45, 254, 35, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (14263) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [247, 45, 254, 35, 8, 241], ⟨areaIndex (0, 4, 6), true, ((mkRat (7719) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [69, 214, 44, 38, 8, 227], ⟨areaIndex (0, 3, 9), true, ((mkRat (178323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [69, 214, 44, 38, 217, 242, 218], ⟨areaIndex (1, 5, 9), true, ((mkRat (13063) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [220, 252, 241], ⟨areaIndex (0, 2, 4), true, ((mkRat (94887) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [253, 252, 15], ⟨areaIndex (0, 2, 6), true, ((mkRat (59703) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [59, 35, 257], ⟨areaIndex (0, 3, 6), false, ((mkRat (742773) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [43, 258, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (364323) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [63, 240, 257], ⟨areaIndex (0, 6, 8), false, ((mkRat (133867) 250000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 5), [16, 15, 243], ⟨areaIndex (0, 6, 8), true, ((mkRat (61111) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [35, 254, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (189953) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [43, 238, 248], ⟨areaIndex (3, 5, 7), true, ((mkRat (304007) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [44, 41, 244], ⟨areaIndex (3, 6, 8), true, ((mkRat (337523) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [45, 47, 255], ⟨areaIndex (4, 5, 9), true, ((mkRat (83397) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 8⟩), [7, 15, 261, 16, 264], ⟨areaIndex (0, 2, 5), true, ((mkRat (47069) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [8, 15, 245, 257, 262], ⟨areaIndex (0, 4, 5), true, ((mkRat (149647) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 16, 227, 271, 63], ⟨areaIndex (0, 3, 5), true, ((mkRat (92929) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [12, 16, 271, 216, 63], ⟨areaIndex (0, 5, 7), true, ((mkRat (54013) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [14, 16, 271, 221, 63], ⟨areaIndex (0, 5, 9), true, ((mkRat (56913) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [35, 271, 45, 8, 247], ⟨areaIndex (0, 4, 6), true, ((mkRat (77247) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [233, 275, 35, 12, 59], ⟨areaIndex (4, 6, 7), true, ((mkRat (62621) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [234, 275, 35, 13, 59], ⟨areaIndex (4, 6, 8), true, ((mkRat (15917) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [48, 14, 223, 13, 62], ⟨areaIndex (4, 8, 9), true, ((mkRat (42697) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 8⟩), [254, 265, 268, 15, 262], ⟨areaIndex (5, 6, 8), true, ((mkRat (122027) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [48, 221, 13, 53, 72], ⟨areaIndex (0, 7, 8), true, ((mkRat (158641) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [21, 271, 250, 1, 22, 8, 236], ⟨areaIndex (1, 3, 5), true, ((mkRat (124287) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [234, 2, 13, 281, 227, 242, 59], ⟨areaIndex (1, 5, 8), true, ((mkRat (91973) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [8, 27, 233, 256, 263, 25, 62], ⟨areaIndex (1, 3, 6), true, ((mkRat (7221) 40000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [231, 270, 8, 22, 1, 250, 224], ⟨areaIndex (2, 4, 5), true, ((mkRat (140879) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [280, 38, 53, 8, 19, 234, 68], ⟨areaIndex (0, 8, 9), true, ((mkRat (47691) 250000))⟩⟩,
    ⟨.relation (.six 5 7 0 2 3 4), [3, 237, 28, 273, 260, 267, 59], ⟨areaIndex (2, 5, 7), true, ((mkRat (168019) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 53, 234, 19, 13, 43, 61], ⟨areaIndex (4, 7, 9), true, ((mkRat (199547) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [231, 59, 56], ⟨areaIndex (0, 1, 3), false, ((mkRat (179049) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [253, 270, 15], ⟨areaIndex (0, 2, 6), true, ((mkRat (299131) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [35, 59, 275], ⟨areaIndex (0, 3, 6), false, ((mkRat (742659) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [234, 8, 63], ⟨areaIndex (0, 3, 8), true, ((mkRat (469079) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [254, 272, 15], ⟨areaIndex (0, 3, 6), true, ((mkRat (118191) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [16, 15, 279], ⟨areaIndex (0, 6, 8), true, ((mkRat (308027) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [274, 15, 255], ⟨areaIndex (0, 6, 9), true, ((mkRat (177207) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [35, 283, 25], ⟨areaIndex (1, 3, 4), true, ((mkRat (14661) 40000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [276, 25, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (155621) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 43, 287], ⟨areaIndex (3, 4, 7), true, ((mkRat (385547) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 278], ⟨areaIndex (3, 4, 8), true, ((mkRat (79897) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [45, 277, 279], ⟨areaIndex (4, 5, 8), true, ((mkRat (342363) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [288], ⟨areaIndex (0, 2, 4), false, ((mkRat (179049) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [288, 281, 272, 2, 12, 296, 297], ⟨areaIndex (4, 5, 7), true, ((mkRat (372099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [300, 284, 271, 270, 258, 31, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (53213) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [59, 35, 275, 292, 12, 297], ⟨areaIndex (4, 6, 7), true, ((mkRat (125341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [59, 35, 275, 292, 13, 298], ⟨areaIndex (4, 6, 8), true, ((mkRat (25503) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [290, 254, 15, 272, 8, 275], ⟨areaIndex (0, 4, 5), true, ((mkRat (37447) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [290, 254, 15, 272, 1, 295, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (31813) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 6, 8, true⟩, [290, 254, 15, 272, 293, 268], ⟨areaIndex (5, 6, 8), true, ((mkRat (122691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [60, 43, 19, 258, 293, 268, 251], ⟨areaIndex (6, 8, 9), true, ((mkRat (76249) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [63, 299, 16, 305, 8, 291], ⟨areaIndex (0, 3, 5), true, ((mkRat (187093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 9, false⟩, [63, 299, 16, 305, 14, 285], ⟨areaIndex (0, 5, 9), true, ((mkRat (114021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [63, 299, 16, 305, 59, 298], ⟨areaIndex (3, 4, 5), false, ((mkRat (38907) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 7, 9, true⟩, [63, 299, 16, 305, 19, 287, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (105133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 8, true⟩, [63, 304, 293, 275, 63], ⟨areaIndex (0, 6, 8), false, ((mkRat (106929) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [135, 269, 310, 305, 3, 28, 31], ⟨areaIndex (2, 3, 5), true, ((mkRat (5059) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [135, 47, 294, 275, 280, 48, 53], ⟨areaIndex (6, 7, 8), true, ((mkRat (50149) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 2, false⟩, [313, 307, 16, 15, 289, 7], ⟨areaIndex (0, 2, 5), true, ((mkRat (9439) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 2, 5, true⟩, [66, 303, 27, 25, 22, 284, 286], ⟨areaIndex (2, 5, 6), true, ((mkRat (113267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [66, 303, 27, 25, 281, 266, 267], ⟨areaIndex (3, 5, 6), true, ((mkRat (196079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 5, 9, false⟩, [66, 303, 27, 25, 259, 269, 312], ⟨areaIndex (5, 6, 9), true, ((mkRat (74237) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [311, 45, 318, 35, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (142769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [311, 45, 318, 35, 8, 305], ⟨areaIndex (0, 4, 6), true, ((mkRat (3099) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [69, 278, 44, 38, 8, 291], ⟨areaIndex (0, 3, 9), true, ((mkRat (35831) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [69, 278, 44, 38, 281, 306, 282], ⟨areaIndex (1, 5, 9), true, ((mkRat (132557) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [284, 316, 305], ⟨areaIndex (0, 2, 4), true, ((mkRat (385057) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [317, 316, 15], ⟨areaIndex (0, 2, 6), true, ((mkRat (300657) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [59, 35, 321], ⟨areaIndex (0, 3, 6), false, ((mkRat (742203) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [43, 322, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (73031) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [63, 304, 321], ⟨areaIndex (0, 6, 8), false, ((mkRat (534189) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 5), [16, 15, 307], ⟨areaIndex (0, 6, 8), true, ((mkRat (308691) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [35, 318, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (382079) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [43, 302, 312], ⟨areaIndex (3, 5, 7), true, ((mkRat (304559) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [44, 41, 308], ⟨areaIndex (3, 6, 8), true, ((mkRat (169249) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [45, 47, 319], ⟨areaIndex (4, 5, 9), true, ((mkRat (167237) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [3, 13, 324, 291, 59], ⟨areaIndex (0, 2, 8), true, ((mkRat (123801) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 8⟩), [334, 15, 325, 16, 328], ⟨areaIndex (0, 2, 5), true, ((mkRat (95449) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [8, 15, 309, 321, 326], ⟨areaIndex (0, 4, 5), true, ((mkRat (37563) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 16, 291, 336, 63], ⟨areaIndex (0, 3, 5), true, ((mkRat (187359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [12, 16, 336, 280, 63], ⟨areaIndex (0, 5, 7), true, ((mkRat (108219) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [14, 16, 336, 285, 63], ⟨areaIndex (0, 5, 9), true, ((mkRat (114129) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [35, 336, 45, 8, 311], ⟨areaIndex (0, 4, 6), true, ((mkRat (155019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [297, 340, 35, 12, 59], ⟨areaIndex (4, 6, 7), true, ((mkRat (25109) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [298, 340, 35, 13, 59], ⟨areaIndex (4, 6, 8), true, ((mkRat (127727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [48, 14, 287, 13, 62], ⟨areaIndex (4, 8, 9), true, ((mkRat (53487) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 8⟩), [318, 329, 332, 15, 326], ⟨areaIndex (5, 6, 8), true, ((mkRat (61983) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [48, 285, 13, 53, 72], ⟨areaIndex (0, 7, 8), true, ((mkRat (397) 2500))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [21, 336, 314, 1, 22, 8, 300], ⟨areaIndex (1, 3, 5), true, ((mkRat (124647) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [298, 2, 13, 346, 291, 306, 59], ⟨areaIndex (1, 5, 8), true, ((mkRat (185171) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [8, 27, 297, 320, 327, 25, 62], ⟨areaIndex (1, 3, 6), true, ((mkRat (90379) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [295, 335, 8, 22, 1, 314, 288], ⟨areaIndex (2, 4, 5), true, ((mkRat (141773) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [345, 38, 53, 8, 19, 298, 68], ⟨areaIndex (0, 8, 9), true, ((mkRat (190937) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 2 3 4), [3, 301, 28, 338, 324, 331, 59], ⟨areaIndex (2, 5, 7), true, ((mkRat (170111) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 53, 298, 19, 13, 43, 61], ⟨areaIndex (4, 7, 9), true, ((mkRat (199663) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [295, 59, 56], ⟨areaIndex (0, 1, 3), false, ((mkRat (894773) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [317, 335, 15], ⟨areaIndex (0, 2, 6), true, ((mkRat (75429) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [35, 59, 340], ⟨areaIndex (0, 3, 6), false, ((mkRat (371067) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [298, 8, 63], ⟨areaIndex (0, 3, 8), true, ((mkRat (470229) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [318, 337, 15], ⟨areaIndex (0, 3, 6), true, ((mkRat (238219) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [16, 15, 344], ⟨areaIndex (0, 6, 8), true, ((mkRat (154983) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [339, 15, 319], ⟨areaIndex (0, 6, 9), true, ((mkRat (355603) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [35, 348, 25], ⟨areaIndex (1, 3, 4), true, ((mkRat (183379) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [341, 25, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (62309) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 43, 352], ⟨areaIndex (3, 4, 7), true, ((mkRat (385663) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 343], ⟨areaIndex (3, 4, 8), true, ((mkRat (99987) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [45, 342, 344], ⟨areaIndex (4, 5, 8), true, ((mkRat (344693) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [353], ⟨areaIndex (0, 2, 4), false, ((mkRat (894773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [353, 346, 337, 2, 12, 361, 362], ⟨areaIndex (4, 5, 7), true, ((mkRat (186263) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [365, 349, 336, 335, 322, 31, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (2133) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [59, 35, 340, 357, 12, 362], ⟨areaIndex (4, 6, 7), true, ((mkRat (125563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [59, 35, 340, 357, 13, 363], ⟨areaIndex (4, 6, 8), true, ((mkRat (639) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [355, 318, 15, 337, 8, 340], ⟨areaIndex (0, 4, 5), true, ((mkRat (150339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [355, 318, 15, 337, 1, 360, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (25461) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 6, 8, true⟩, [355, 318, 15, 337, 358, 332], ⟨areaIndex (5, 6, 8), true, ((mkRat (62157) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [60, 43, 19, 322, 358, 332, 315], ⟨areaIndex (6, 8, 9), true, ((mkRat (38219) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [63, 364, 16, 370, 8, 356], ⟨areaIndex (0, 3, 5), true, ((mkRat (187621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 9, false⟩, [63, 364, 16, 370, 14, 350], ⟨areaIndex (0, 5, 9), true, ((mkRat (57091) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [63, 364, 16, 370, 59, 363], ⟨areaIndex (3, 4, 5), false, ((mkRat (621489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 7, 9, true⟩, [63, 364, 16, 370, 19, 352, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (52573) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 8, true⟩, [63, 369, 358, 340, 63], ⟨areaIndex (0, 6, 8), false, ((mkRat (106767) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [135, 333, 375, 370, 3, 28, 31], ⟨areaIndex (2, 3, 5), true, ((mkRat (12649) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [135, 47, 359, 340, 345, 48, 53], ⟨areaIndex (6, 7, 8), true, ((mkRat (20063) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 2, false⟩, [378, 372, 16, 15, 354, 334], ⟨areaIndex (0, 2, 5), true, ((mkRat (95697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 2, 5, true⟩, [66, 368, 27, 25, 22, 349, 351], ⟨areaIndex (2, 5, 6), true, ((mkRat (113759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [66, 368, 27, 25, 346, 330, 331], ⟨areaIndex (3, 5, 6), true, ((mkRat (196769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 5, 9, false⟩, [66, 368, 27, 25, 323, 333, 377], ⟨areaIndex (5, 6, 9), true, ((mkRat (149067) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [376, 45, 383, 35, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (142851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [376, 45, 383, 35, 8, 370], ⟨areaIndex (0, 4, 6), true, ((mkRat (155287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [69, 343, 44, 38, 8, 356], ⟨areaIndex (0, 3, 9), true, ((mkRat (89653) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [69, 343, 44, 38, 346, 371, 347], ⟨areaIndex (1, 5, 9), true, ((mkRat (132991) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [349, 381, 370], ⟨areaIndex (0, 2, 4), true, ((mkRat (387809) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [382, 381, 15], ⟨areaIndex (0, 2, 6), true, ((mkRat (37807) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [59, 35, 386], ⟨areaIndex (0, 3, 6), false, ((mkRat (370933) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [43, 387, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (182653) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [63, 369, 386], ⟨areaIndex (0, 6, 8), false, ((mkRat (533567) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 5), [16, 15, 372], ⟨areaIndex (0, 6, 8), true, ((mkRat (155157) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [35, 383, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (382769) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [43, 367, 377], ⟨areaIndex (3, 5, 7), true, ((mkRat (76199) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [44, 41, 373], ⟨areaIndex (3, 6, 8), true, ((mkRat (84719) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [45, 47, 384], ⟨areaIndex (4, 5, 9), true, ((mkRat (335067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [3, 13, 389, 356, 59], ⟨areaIndex (0, 2, 8), true, ((mkRat (62339) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 8⟩), [399, 15, 390, 16, 393], ⟨areaIndex (0, 2, 5), true, ((mkRat (4809) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [8, 15, 374, 386, 391], ⟨areaIndex (0, 4, 5), true, ((mkRat (37629) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 16, 356, 401, 63], ⟨areaIndex (0, 3, 5), true, ((mkRat (187723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [12, 16, 401, 345, 63], ⟨areaIndex (0, 5, 7), true, ((mkRat (1083) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [14, 16, 401, 350, 63], ⟨areaIndex (0, 5, 9), true, ((mkRat (114223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [35, 401, 45, 8, 376], ⟨areaIndex (0, 4, 6), true, ((mkRat (77657) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [362, 405, 35, 12, 59], ⟨areaIndex (4, 6, 7), true, ((mkRat (62839) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [363, 405, 35, 13, 59], ⟨areaIndex (4, 6, 8), true, ((mkRat (127919) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [48, 14, 352, 13, 62], ⟨areaIndex (4, 8, 9), true, ((mkRat (214033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 8⟩), [383, 394, 397, 15, 391], ⟨areaIndex (5, 6, 8), true, ((mkRat (124787) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [48, 350, 13, 53, 72], ⟨areaIndex (0, 7, 8), true, ((mkRat (158831) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [21, 401, 379, 1, 22, 8, 365], ⟨areaIndex (1, 3, 5), true, ((mkRat (124753) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [363, 2, 13, 411, 356, 371, 59], ⟨areaIndex (1, 5, 8), true, ((mkRat (92731) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [8, 27, 362, 385, 392, 25, 62], ⟨areaIndex (1, 3, 6), true, ((mkRat (22603) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [360, 400, 8, 22, 1, 379, 353], ⟨areaIndex (2, 4, 5), true, ((mkRat (71087) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [410, 38, 53, 8, 19, 363, 68], ⟨areaIndex (0, 8, 9), true, ((mkRat (191003) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 2 3 4), [3, 366, 28, 403, 389, 396, 59], ⟨areaIndex (2, 5, 7), true, ((mkRat (171103) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 53, 363, 19, 13, 43, 61], ⟨areaIndex (4, 7, 9), true, ((mkRat (19971) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [360, 59, 56], ⟨areaIndex (0, 1, 3), false, ((mkRat (44727) 50000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [382, 400, 15], ⟨areaIndex (0, 2, 6), true, ((mkRat (302939) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [35, 59, 405], ⟨areaIndex (0, 3, 6), false, ((mkRat (741839) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [363, 8, 63], ⟨areaIndex (0, 3, 8), true, ((mkRat (117673) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [383, 402, 15], ⟨areaIndex (0, 3, 6), true, ((mkRat (119373) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [16, 15, 409], ⟨areaIndex (0, 6, 8), true, ((mkRat (310787) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [404, 15, 384], ⟨areaIndex (0, 6, 9), true, ((mkRat (35629) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [35, 413, 25], ⟨areaIndex (1, 3, 4), true, ((mkRat (45853) 125000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [406, 25, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (155839) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 43, 417], ⟨areaIndex (3, 4, 7), true, ((mkRat (38571) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 408], ⟨areaIndex (3, 4, 8), true, ((mkRat (400033) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [45, 407, 409], ⟨areaIndex (4, 5, 8), true, ((mkRat (172853) 500000))⟩⟩,
    ⟨.relation (.contact 0), [418], ⟨areaIndex (0, 2, 4), false, ((mkRat (44727) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [418, 411, 402, 2, 12, 426, 427], ⟨areaIndex (4, 5, 7), true, ((mkRat (372693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [430, 414, 401, 400, 387, 31, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (106717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [59, 35, 405, 422, 12, 427], ⟨areaIndex (4, 6, 7), true, ((mkRat (25137) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [59, 35, 405, 422, 13, 428], ⟨areaIndex (4, 6, 8), true, ((mkRat (31983) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [420, 383, 15, 402, 8, 405], ⟨areaIndex (0, 4, 5), true, ((mkRat (3011) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [420, 383, 15, 402, 1, 425, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (127327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 6, 8, true⟩, [420, 383, 15, 402, 423, 397], ⟨areaIndex (5, 6, 8), true, ((mkRat (124917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [60, 43, 19, 387, 423, 397, 380], ⟨areaIndex (6, 8, 9), true, ((mkRat (15303) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [63, 429, 16, 435, 8, 421], ⟨areaIndex (0, 3, 5), true, ((mkRat (46957) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 9, false⟩, [63, 429, 16, 435, 14, 415], ⟨areaIndex (0, 5, 9), true, ((mkRat (114243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [63, 429, 16, 435, 59, 428], ⟨areaIndex (3, 4, 5), false, ((mkRat (124223) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 7, 9, true⟩, [63, 429, 16, 435, 19, 417, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (1643) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 8, true⟩, [63, 434, 423, 405, 63], ⟨areaIndex (0, 6, 8), false, ((mkRat (16669) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [135, 398, 440, 435, 3, 28, 31], ⟨areaIndex (2, 3, 5), true, ((mkRat (25299) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [135, 47, 424, 405, 410, 48, 53], ⟨areaIndex (6, 7, 8), true, ((mkRat (100319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 2, false⟩, [443, 437, 16, 15, 419, 399], ⟨areaIndex (0, 2, 5), true, ((mkRat (24073) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 2, 5, true⟩, [66, 433, 27, 25, 22, 414, 416], ⟨areaIndex (2, 5, 6), true, ((mkRat (113989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [66, 433, 27, 25, 411, 395, 396], ⟨areaIndex (3, 5, 6), true, ((mkRat (196993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 5, 9, false⟩, [66, 433, 27, 25, 388, 398, 442], ⟨areaIndex (5, 6, 9), true, ((mkRat (149271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [441, 45, 448, 35, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (142881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [441, 45, 448, 35, 8, 435], ⟨areaIndex (0, 4, 6), true, ((mkRat (38853) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [69, 408, 44, 38, 8, 421], ⟨areaIndex (0, 3, 9), true, ((mkRat (22421) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [69, 408, 44, 38, 411, 436, 412], ⟨areaIndex (1, 5, 9), true, ((mkRat (133111) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [414, 446, 435], ⟨areaIndex (0, 2, 4), true, ((mkRat (48627) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [447, 446, 15], ⟨areaIndex (0, 2, 6), true, ((mkRat (303281) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [59, 35, 451], ⟨areaIndex (0, 3, 6), false, ((mkRat (741741) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [43, 452, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (45671) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [63, 434, 451], ⟨areaIndex (0, 6, 8), false, ((mkRat (53331) 100000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 5), [16, 15, 437], ⟨areaIndex (0, 6, 8), true, ((mkRat (310917) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [35, 448, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (382993) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [43, 432, 442], ⟨areaIndex (3, 5, 7), true, ((mkRat (304869) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [44, 41, 438], ⟨areaIndex (3, 6, 8), true, ((mkRat (33903) 100000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [45, 47, 449], ⟨areaIndex (4, 5, 9), true, ((mkRat (335271) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [3, 13, 454, 421, 59], ⟨areaIndex (0, 2, 8), true, ((mkRat (250111) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 8⟩), [464, 15, 455, 16, 458], ⟨areaIndex (0, 2, 5), true, ((mkRat (96501) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [8, 15, 439, 451, 456], ⟨areaIndex (0, 4, 5), true, ((mkRat (18827) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 16, 421, 466, 63], ⟨areaIndex (0, 3, 5), true, ((mkRat (93933) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [12, 16, 466, 410, 63], ⟨areaIndex (0, 5, 7), true, ((mkRat (4333) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [14, 16, 466, 415, 63], ⟨areaIndex (0, 5, 9), true, ((mkRat (114259) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [35, 466, 45, 8, 441], ⟨areaIndex (0, 4, 6), true, ((mkRat (77711) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [427, 470, 35, 12, 59], ⟨areaIndex (4, 6, 7), true, ((mkRat (125727) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [428, 470, 35, 13, 59], ⟨areaIndex (4, 6, 8), true, ((mkRat (15997) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [48, 14, 417, 13, 62], ⟨areaIndex (4, 8, 9), true, ((mkRat (214067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 8⟩), [448, 459, 462, 15, 456], ⟨areaIndex (5, 6, 8), true, ((mkRat (125081) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [48, 415, 13, 53, 72], ⟨areaIndex (0, 7, 8), true, ((mkRat (158843) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [21, 466, 444, 1, 22, 8, 430], ⟨areaIndex (1, 3, 5), true, ((mkRat (78) 625))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [428, 2, 13, 476, 421, 436, 59], ⟨areaIndex (1, 5, 8), true, ((mkRat (185573) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [8, 27, 427, 450, 457, 25, 62], ⟨areaIndex (1, 3, 6), true, ((mkRat (180849) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [425, 465, 8, 22, 1, 444, 418], ⟨areaIndex (2, 4, 5), true, ((mkRat (2847) 20000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [475, 38, 53, 8, 19, 428, 68], ⟨areaIndex (0, 8, 9), true, ((mkRat (38203) 200000))⟩⟩,
    ⟨.relation (.six 5 7 0 2 3 4), [3, 431, 28, 468, 454, 461, 59], ⟨areaIndex (2, 5, 7), true, ((mkRat (171523) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 53, 428, 19, 13, 43, 61], ⟨areaIndex (4, 7, 9), true, ((mkRat (199719) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [425, 59, 56], ⟨areaIndex (0, 1, 3), false, ((mkRat (447237) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [447, 465, 15], ⟨areaIndex (0, 2, 6), true, ((mkRat (30349) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [35, 59, 470], ⟨areaIndex (0, 3, 6), false, ((mkRat (741731) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [428, 8, 63], ⟨areaIndex (0, 3, 8), true, ((mkRat (470777) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [448, 467, 15], ⟨areaIndex (0, 3, 6), true, ((mkRat (477859) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [16, 15, 474], ⟨areaIndex (0, 6, 8), true, ((mkRat (311081) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [469, 15, 449], ⟨areaIndex (0, 6, 9), true, ((mkRat (35653) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [35, 478, 25], ⟨areaIndex (1, 3, 4), true, ((mkRat (366849) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [471, 25, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (311727) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 43, 482], ⟨areaIndex (3, 4, 7), true, ((mkRat (385719) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 473], ⟨areaIndex (3, 4, 8), true, ((mkRat (400067) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [45, 472, 474], ⟨areaIndex (4, 5, 8), true, ((mkRat (346057) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [483], ⟨areaIndex (0, 2, 4), false, ((mkRat (447237) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [483, 476, 467, 2, 12, 491, 492], ⟨areaIndex (4, 5, 7), true, ((mkRat (93189) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [495, 479, 466, 465, 452, 31, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (13343) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [59, 35, 470, 487, 12, 492], ⟨areaIndex (4, 6, 7), true, ((mkRat (125729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [59, 35, 470, 487, 13, 493], ⟨areaIndex (4, 6, 8), true, ((mkRat (127981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [485, 448, 15, 467, 8, 470], ⟨areaIndex (0, 4, 5), true, ((mkRat (150629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [485, 448, 15, 467, 1, 490, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (25467) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 6, 8, true⟩, [485, 448, 15, 467, 488, 462], ⟨areaIndex (5, 6, 8), true, ((mkRat (62563) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [60, 43, 19, 452, 488, 462, 445], ⟨areaIndex (6, 8, 9), true, ((mkRat (76543) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [63, 494, 16, 500, 8, 486], ⟨areaIndex (0, 3, 5), true, ((mkRat (187889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 9, false⟩, [63, 494, 16, 500, 14, 480], ⟨areaIndex (0, 5, 9), true, ((mkRat (14283) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [63, 494, 16, 500, 59, 493], ⟨areaIndex (3, 4, 5), false, ((mkRat (310487) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 7, 9, true⟩, [63, 494, 16, 500, 19, 482, 53], ⟨areaIndex (5, 7, 9), true, ((mkRat (105153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 8, true⟩, [63, 499, 488, 470, 63], ⟨areaIndex (0, 6, 8), false, ((mkRat (533251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [135, 463, 505, 500, 3, 28, 31], ⟨areaIndex (2, 3, 5), true, ((mkRat (50599) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [135, 47, 489, 470, 475, 48, 53], ⟨areaIndex (6, 7, 8), true, ((mkRat (627) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 2, false⟩, [508, 502, 16, 15, 484, 464], ⟨areaIndex (0, 2, 5), true, ((mkRat (96549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 2, 5, true⟩, [66, 498, 27, 25, 22, 479, 481], ⟨areaIndex (2, 5, 6), true, ((mkRat (114087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [66, 498, 27, 25, 476, 460, 461], ⟨areaIndex (3, 5, 6), true, ((mkRat (98537) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 5, 9, false⟩, [66, 498, 27, 25, 453, 463, 507], ⟨areaIndex (5, 6, 9), true, ((mkRat (29867) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [506, 45, 513, 35, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (142893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [506, 45, 513, 35, 8, 500], ⟨areaIndex (0, 4, 6), true, ((mkRat (155459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [69, 473, 44, 38, 8, 486], ⟨areaIndex (0, 3, 9), true, ((mkRat (179379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [69, 473, 44, 38, 476, 501, 477], ⟨areaIndex (1, 5, 9), true, ((mkRat (133161) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [479, 511, 500], ⟨areaIndex (0, 2, 4), true, ((mkRat (48691) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [512, 511, 15], ⟨areaIndex (0, 2, 6), true, ((mkRat (75909) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [59, 35, 516], ⟨areaIndex (0, 3, 6), false, ((mkRat (370847) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [43, 517, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (365379) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [63, 499, 516], ⟨areaIndex (0, 6, 8), false, ((mkRat (266607) 500000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 5), [16, 15, 502], ⟨areaIndex (0, 6, 8), true, ((mkRat (155563) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [35, 513, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (191537) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [43, 497, 507], ⟨areaIndex (3, 5, 7), true, ((mkRat (304897) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [44, 41, 503], ⟨areaIndex (3, 6, 8), true, ((mkRat (169543) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [45, 47, 514], ⟨areaIndex (4, 5, 9), true, ((mkRat (67067) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [3, 13, 519, 486, 59], ⟨areaIndex (0, 2, 8), true, ((mkRat (62597) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 8⟩), [529, 15, 520, 16, 523], ⟨areaIndex (0, 2, 5), true, ((mkRat (96629) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [8, 15, 504, 516, 521], ⟨areaIndex (0, 4, 5), true, ((mkRat (150651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 16, 486, 531, 63], ⟨areaIndex (0, 3, 5), true, ((mkRat (93951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [12, 16, 531, 475, 63], ⟨areaIndex (0, 5, 7), true, ((mkRat (54167) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [35, 531, 45, 8, 506], ⟨areaIndex (0, 4, 6), true, ((mkRat (155463) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [492, 534, 35, 12, 59], ⟨areaIndex (4, 6, 7), true, ((mkRat (25149) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [493, 534, 35, 13, 59], ⟨areaIndex (4, 6, 8), true, ((mkRat (63999) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [48, 14, 482, 13, 62], ⟨areaIndex (4, 8, 9), true, ((mkRat (107037) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 8⟩), [513, 524, 527, 15, 521], ⟨areaIndex (5, 6, 8), true, ((mkRat (62593) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [48, 480, 13, 53, 72], ⟨areaIndex (0, 7, 8), true, ((mkRat (31769) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [21, 531, 509, 1, 22, 8, 495], ⟨areaIndex (1, 3, 5), true, ((mkRat (24963) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [493, 2, 13, 540, 486, 501, 59], ⟨areaIndex (1, 5, 8), true, ((mkRat (185601) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [8, 27, 492, 515, 522, 25, 62], ⟨areaIndex (1, 3, 6), true, ((mkRat (22607) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [490, 530, 8, 22, 1, 509, 483], ⟨areaIndex (2, 4, 5), true, ((mkRat (8901) 62500))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [539, 38, 53, 8, 19, 493, 68], ⟨areaIndex (0, 8, 9), true, ((mkRat (9551) 50000))⟩⟩,
    ⟨.relation (.six 5 7 0 2 3 4), [3, 496, 28, 533, 519, 526, 59], ⟨areaIndex (2, 5, 7), true, ((mkRat (171699) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 53, 493, 19, 13, 43, 61], ⟨areaIndex (4, 7, 9), true, ((mkRat (99861) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [490, 59, 56], ⟨areaIndex (0, 1, 3), false, ((mkRat (894449) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [512, 530, 15], ⟨areaIndex (0, 2, 6), true, ((mkRat (75929) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [35, 59, 534], ⟨areaIndex (0, 3, 6), false, ((mkRat (74169) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [493, 8, 63], ⟨areaIndex (0, 3, 8), true, ((mkRat (470811) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [513, 532, 15], ⟨areaIndex (0, 3, 6), true, ((mkRat (59747) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [16, 15, 538], ⟨areaIndex (0, 6, 8), true, ((mkRat (155593) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [35, 542, 25], ⟨areaIndex (1, 3, 4), true, ((mkRat (45857) 125000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [535, 25, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (62349) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 43, 546], ⟨areaIndex (3, 4, 7), true, ((mkRat (192861) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 537], ⟨areaIndex (3, 4, 8), true, ((mkRat (200037) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [45, 536, 538], ⟨areaIndex (4, 5, 8), true, ((mkRat (43273) 125000))⟩⟩,
    ⟨.relation (.contact 0), [547], ⟨areaIndex (0, 2, 4), false, ((mkRat (894449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [547, 540, 532, 2, 12, 554, 555], ⟨areaIndex (4, 5, 7), true, ((mkRat (186389) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [558, 543, 531, 530, 517, 31, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (106753) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [59, 35, 534, 551, 13, 556], ⟨areaIndex (4, 6, 8), true, ((mkRat (127999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [549, 513, 15, 532, 8, 534], ⟨areaIndex (0, 4, 5), true, ((mkRat (30131) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [549, 513, 15, 532, 1, 553, 25], ⟨areaIndex (1, 4, 5), true, ((mkRat (63669) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 6, 8, true⟩, [549, 513, 15, 532, 552, 527], ⟨areaIndex (5, 6, 8), true, ((mkRat (62601) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [60, 43, 19, 517, 552, 527, 510], ⟨areaIndex (6, 8, 9), true, ((mkRat (30621) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [63, 557, 16, 562, 8, 550], ⟨areaIndex (0, 3, 5), true, ((mkRat (18791) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [63, 557, 16, 562, 59, 556], ⟨areaIndex (3, 4, 5), false, ((mkRat (9702) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 8, true⟩, [63, 561, 552, 534, 63], ⟨areaIndex (0, 6, 8), false, ((mkRat (66649) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 2, false⟩, [568, 564, 16, 15, 548, 529], ⟨areaIndex (0, 2, 5), true, ((mkRat (96647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 2, 5, true⟩, [66, 535, 27, 25, 22, 543, 545], ⟨areaIndex (2, 5, 6), true, ((mkRat (114127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [66, 535, 27, 25, 540, 525, 526], ⟨areaIndex (3, 5, 6), true, ((mkRat (98551) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 5, 9, false⟩, [66, 535, 27, 25, 518, 528, 507], ⟨areaIndex (5, 6, 9), true, ((mkRat (149357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [567, 45, 571, 35, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (8931) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [567, 45, 571, 35, 8, 562], ⟨areaIndex (0, 4, 6), true, ((mkRat (6219) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [69, 537, 44, 38, 8, 550], ⟨areaIndex (0, 3, 9), true, ((mkRat (179383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [69, 537, 44, 38, 540, 563, 541], ⟨areaIndex (1, 5, 9), true, ((mkRat (16647) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [543, 569, 562], ⟨areaIndex (0, 2, 4), true, ((mkRat (194859) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [570, 569, 15], ⟨areaIndex (0, 2, 6), true, ((mkRat (151887) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [59, 35, 574], ⟨areaIndex (0, 3, 6), false, ((mkRat (370839) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [43, 575, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (365383) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [63, 561, 574], ⟨areaIndex (0, 6, 8), false, ((mkRat (26659) 50000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 5), [16, 15, 564], ⟨areaIndex (0, 6, 8), true, ((mkRat (155601) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [35, 571, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (191551) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [43, 560, 507], ⟨areaIndex (3, 5, 7), true, ((mkRat (152453) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [44, 41, 565], ⟨areaIndex (3, 6, 8), true, ((mkRat (67821) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [45, 47, 572], ⟨areaIndex (4, 5, 9), true, ((mkRat (335357) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [3, 13, 577, 550, 59], ⟨areaIndex (0, 2, 8), true, ((mkRat (62623) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 8⟩), [587, 15, 578, 16, 581], ⟨areaIndex (0, 2, 5), true, ((mkRat (96677) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [8, 15, 566, 574, 579], ⟨areaIndex (0, 4, 5), true, ((mkRat (75331) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 16, 550, 589, 63], ⟨areaIndex (0, 3, 5), true, ((mkRat (93957) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [12, 16, 589, 539, 63], ⟨areaIndex (0, 5, 7), true, ((mkRat (108337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [35, 589, 45, 8, 567], ⟨areaIndex (0, 4, 6), true, ((mkRat (38869) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [556, 592, 35, 13, 59], ⟨areaIndex (4, 6, 8), true, ((mkRat (32001) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [48, 14, 546, 13, 62], ⟨areaIndex (4, 8, 9), true, ((mkRat (53519) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 8⟩), [571, 582, 585, 15, 579], ⟨areaIndex (5, 6, 8), true, ((mkRat (125223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [48, 544, 13, 53, 72], ⟨areaIndex (0, 7, 8), true, ((mkRat (79423) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [21, 589, 509, 1, 22, 8, 558], ⟨areaIndex (1, 3, 5), true, ((mkRat (6241) 50000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [8, 27, 555, 573, 580, 25, 62], ⟨areaIndex (1, 3, 6), true, ((mkRat (90429) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [553, 588, 8, 22, 1, 509, 547], ⟨areaIndex (2, 4, 5), true, ((mkRat (3561) 25000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [596, 38, 53, 8, 19, 556, 68], ⟨areaIndex (0, 8, 9), true, ((mkRat (191021) 1000000))⟩⟩,
    ⟨.relation (.six 5 7 0 2 3 4), [3, 559, 28, 591, 577, 584, 59], ⟨areaIndex (2, 5, 7), true, ((mkRat (42941) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 53, 556, 19, 13, 43, 61], ⟨areaIndex (4, 7, 9), true, ((mkRat (199723) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [553, 59, 56], ⟨areaIndex (0, 1, 3), false, ((mkRat (447221) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [570, 588, 15], ⟨areaIndex (0, 2, 6), true, ((mkRat (75951) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [35, 59, 592], ⟨areaIndex (0, 3, 6), false, ((mkRat (741677) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [556, 8, 63], ⟨areaIndex (0, 3, 8), true, ((mkRat (235409) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [571, 590, 15], ⟨areaIndex (0, 3, 6), true, ((mkRat (7469) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [593, 63, 592], ⟨areaIndex (0, 6, 8), false, ((mkRat (266587) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [16, 15, 595], ⟨areaIndex (0, 6, 8), true, ((mkRat (311223) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [35, 598, 25], ⟨areaIndex (1, 3, 4), true, ((mkRat (183429) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [38, 43, 602], ⟨areaIndex (3, 4, 7), true, ((mkRat (385723) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 594], ⟨areaIndex (3, 4, 8), true, ((mkRat (100019) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [45, 593, 595], ⟨areaIndex (4, 5, 8), true, ((mkRat (346227) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [603], ⟨areaIndex (0, 2, 4), false, ((mkRat (447221) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [614, 599, 589, 588, 575, 31, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (26689) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 7, true⟩, [59, 35, 592, 607, 12, 611], ⟨areaIndex (4, 6, 7), true, ((mkRat (125751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [605, 571, 15, 590, 8, 592], ⟨areaIndex (0, 4, 5), true, ((mkRat (18833) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 6, 8, true⟩, [605, 571, 15, 590, 609, 585], ⟨areaIndex (5, 6, 8), true, ((mkRat (31307) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [60, 43, 19, 575, 609, 585, 510], ⟨areaIndex (6, 8, 9), true, ((mkRat (19139) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [63, 613, 16, 617, 8, 606], ⟨areaIndex (0, 3, 5), true, ((mkRat (187917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [63, 613, 16, 617, 59, 612], ⟨areaIndex (3, 4, 5), false, ((mkRat (620913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 2, false⟩, [608, 618, 16, 15, 604, 587], ⟨areaIndex (0, 2, 5), true, ((mkRat (24171) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 2, 5, true⟩, [66, 616, 27, 25, 22, 599, 601], ⟨areaIndex (2, 5, 6), true, ((mkRat (57071) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [66, 616, 27, 25, 597, 583, 584], ⟨areaIndex (3, 5, 6), true, ((mkRat (197111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 5, 9, false⟩, [66, 616, 27, 25, 576, 586, 507], ⟨areaIndex (5, 6, 9), true, ((mkRat (37341) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [621, 45, 624, 35, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (71449) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [621, 45, 624, 35, 8, 617], ⟨areaIndex (0, 4, 6), true, ((mkRat (3887) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [69, 594, 44, 38, 8, 606], ⟨areaIndex (0, 3, 9), true, ((mkRat (22423) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [599, 622, 617], ⟨areaIndex (0, 2, 4), true, ((mkRat (97447) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [623, 622, 15], ⟨areaIndex (0, 2, 6), true, ((mkRat (151913) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [59, 35, 627], ⟨areaIndex (0, 3, 6), false, ((mkRat (741673) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [43, 628, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (45673) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [63, 593, 627], ⟨areaIndex (0, 6, 8), false, ((mkRat (53317) 100000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 5), [16, 15, 618], ⟨areaIndex (0, 6, 8), true, ((mkRat (77807) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [35, 624, 45], ⟨areaIndex (3, 4, 5), true, ((mkRat (383111) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [43, 615, 507], ⟨areaIndex (3, 5, 7), true, ((mkRat (304909) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [44, 41, 619], ⟨areaIndex (3, 6, 8), true, ((mkRat (42389) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [3, 13, 629, 606, 59], ⟨areaIndex (0, 2, 8), true, ((mkRat (7829) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 8⟩), [638, 15, 630, 16, 633], ⟨areaIndex (0, 2, 5), true, ((mkRat (19339) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [8, 15, 620, 627, 631], ⟨areaIndex (0, 4, 5), true, ((mkRat (75333) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [8, 16, 606, 640, 63], ⟨areaIndex (0, 3, 5), true, ((mkRat (93959) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [14, 16, 640, 600, 63], ⟨areaIndex (0, 5, 9), true, ((mkRat (57137) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [611, 627, 35, 12, 59], ⟨areaIndex (4, 6, 7), true, ((mkRat (15719) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [612, 627, 35, 13, 59], ⟨areaIndex (4, 6, 8), true, ((mkRat (64003) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [48, 14, 602, 13, 62], ⟨areaIndex (4, 8, 9), true, ((mkRat (214077) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 8⟩), [624, 634, 637, 15, 631], ⟨areaIndex (5, 6, 8), true, ((mkRat (25047) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [21, 640, 509, 1, 22, 8, 614], ⟨areaIndex (1, 3, 5), true, ((mkRat (62411) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 7), [8, 27, 611, 626, 632, 25, 62], ⟨areaIndex (1, 3, 6), true, ((mkRat (180859) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [610, 639, 8, 22, 1, 509, 603], ⟨areaIndex (2, 4, 5), true, ((mkRat (142449) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [610, 59, 56], ⟨areaIndex (0, 1, 3), false, ((mkRat (22361) 25000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [649, 639, 640], ⟨areaIndex (0, 2, 4), true, ((mkRat (38981) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [624, 641, 15], ⟨areaIndex (0, 3, 6), true, ((mkRat (478029) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [16, 15, 646], ⟨areaIndex (0, 6, 8), true, ((mkRat (62247) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [642, 15, 625], ⟨areaIndex (0, 6, 9), true, ((mkRat (178319) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [35, 648, 25], ⟨areaIndex (1, 3, 4), true, ((mkRat (366859) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 7)), [643, 25, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (38969) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [38, 44, 645], ⟨areaIndex (3, 4, 8), true, ((mkRat (400077) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [45, 644, 646], ⟨areaIndex (4, 5, 8), true, ((mkRat (346241) 1000000))⟩⟩,
    ⟨.relation (.contact 0), [650], ⟨areaIndex (0, 2, 4), false, ((mkRat (22361) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [63, 658, 16, 640, 59, 657], ⟨areaIndex (3, 4, 5), false, ((mkRat (620909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 7, true⟩, [135, 47, 654, 627, 62, 19], ⟨areaIndex (0, 6, 7), false, ((mkRat (162443) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 6, 3, 5, true⟩, [66, 643, 27, 25, 647, 635, 636], ⟨areaIndex (3, 5, 6), true, ((mkRat (39423) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, true⟩, [660, 45, 662, 35, 68, 70], ⟨areaIndex (3, 6, 7), false, ((mkRat (589043) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 651 (0, 2, 4) true, [((mkRat (-38981) 100000), []), (1, [1])]⟩,
    ⟨.endpoint 659 (0, 2, 4) true, [((mkRat (22361) 25000), []), (-1, [1])]⟩,
    ⟨.endpoint 650 (0, 1, 3) false, [((mkRat (22361) 25000), []), (-1, [0])]⟩,
    ⟨.endpoint 13 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 611 (3, 4, 7) false, [((mkRat (-1385723) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 657 (3, 4, 8) false, [((mkRat (-1400077) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 655 (1, 3, 4) true, [((mkRat (633141) 1000000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 48 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 656 (1, 4, 7) false, [((mkRat (-38969) 125000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 22 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 644 (4, 6, 8) true, [((mkRat (-64003) 500000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 53 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 38 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 602 (4, 7, 9) false, [((mkRat (-199723) 1000000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 44 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 15 (0, 5, 6) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.endpoint 45 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 16 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 27 (1, 6, 7) false, [((mkRat (-93) 1000), []), (1, [0, 6]), (-1, [0, 8]), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 14 (0, 4, 9) false, [((mkRat (-347) 500), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.pentagon ⟨⟨(3, 7, 8, 6, 0), true, ((mkRat (3049) 10000), (mkRat (3167) 10000), (mkRat (2789) 5000)), ⟨.record 42, (mkRat (93) 1000)⟩, ⟨.record 510, (mkRat (627) 6250)⟩, ⟨.record 653, (mkRat (62247) 200000)⟩, ⟨.record 632, (mkRat (45673) 125000)⟩, ⟨.record 663, (mkRat (589043) 1000000)⟩, ⟨.record 652, (mkRat (478029) 1000000)⟩, ⟨.record 661, (mkRat (162443) 250000)⟩⟩, false, ⟨.record 631, (mkRat (741673) 1000000)⟩⟩, [((mkRat (34774609) 25000000), [2, 6]), ((mkRat (-741673) 1000000), [2, 8]), ((mkRat (-34774609) 25000000), [6, 9]), ((mkRat (-34774609) 25000000), [7]), ((mkRat (34774609) 25000000), [7, 8]), ((mkRat (741673) 1000000), [9])]⟩,
    ⟨.endpoint 42 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩],
    [⟨0, 2, true, ((mkRat (102057) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (38981) 100000))⟩,
    ⟨2, 1, false, ((mkRat (22361) 25000))⟩,
    ⟨3, 0, false, ((mkRat (22361) 25000))⟩,
    ⟨4, 3, false, ((mkRat (14071) 50000))⟩,
    ⟨4, 10, true, ((mkRat (94753) 125000))⟩,
    ⟨5, 3, true, ((mkRat (4159) 40000))⟩,
    ⟨6, 9, true, ((mkRat (532539) 1000000))⟩,
    ⟨7, 11, true, ((mkRat (83517) 125000))⟩,
    ⟨8, 0, false, ((mkRat (210283) 250000))⟩,
    ⟨9, 9, false, ((mkRat (110033) 125000))⟩,
    ⟨10, 0, false, ((mkRat (749229) 1000000))⟩,
    ⟨11, 0, true, ((mkRat (53837) 125000))⟩,
    ⟨11, 1, true, ((mkRat (22327) 50000))⟩,
    ⟨11, 4, false, ((mkRat (96643) 200000))⟩,
    ⟨11, 5, false, ((mkRat (247623) 500000))⟩,
    ⟨12, 7, false, ((mkRat (417597) 500000))⟩,
    ⟨13, 8, true, ((mkRat (218679) 250000))⟩,
    ⟨14, 13, true, ((mkRat (16671) 50000))⟩,
    ⟨15, 13, false, ((mkRat (346991) 500000))⟩,
    ⟨16, 12, false, ((mkRat (87187) 100000))⟩,
    ⟨17, 4, true, ((mkRat (179501) 1000000))⟩,
    ⟨18, 6, true, ((mkRat (24281) 100000))⟩,
    ⟨19, 5, true, ((mkRat (12089) 50000))⟩,
    ⟨20, 7, true, ((mkRat (68553) 125000))⟩,
    ⟨21, 12, true, ((mkRat (728667) 1000000))⟩,
    ⟨22, 0, true, ((mkRat (22327) 50000))⟩,
    ⟨22, 1, false, ((mkRat (749229) 1000000))⟩,
    ⟨23, 2, false, ((mkRat (197551) 500000))⟩,
    ⟨24, 6, false, ((mkRat (533201) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (124127) 1000000))⟩,
    ⟨4, 3, false, ((mkRat (139701) 500000))⟩,
    ⟨4, 10, true, ((mkRat (763469) 1000000))⟩,
    ⟨5, 3, true, ((mkRat (124127) 1000000))⟩,
    ⟨25, 10, false, ((mkRat (877007) 1000000))⟩,
    ⟨6, 9, true, ((mkRat (564513) 1000000))⟩,
    ⟨7, 11, true, ((mkRat (140779) 200000))⟩,
    ⟨9, 9, false, ((mkRat (35059) 40000))⟩,
    ⟨10, 0, false, ((mkRat (29449) 40000))⟩,
    ⟨11, 0, true, ((mkRat (60149) 125000))⟩,
    ⟨11, 1, true, ((mkRat (91073) 200000))⟩,
    ⟨11, 4, false, ((mkRat (376859) 1000000))⟩,
    ⟨11, 5, false, ((mkRat (6808) 15625))⟩,
    ⟨12, 7, false, ((mkRat (829979) 1000000))⟩,
    ⟨13, 8, true, ((mkRat (3521) 4000))⟩,
    ⟨14, 13, true, ((mkRat (89609) 250000))⟩,
    ⟨15, 13, false, ((mkRat (343357) 500000))⟩,
    ⟨16, 12, false, ((mkRat (430459) 500000))⟩,
    ⟨17, 4, true, ((mkRat (182783) 1000000))⟩,
    ⟨18, 6, true, ((mkRat (51987) 200000))⟩,
    ⟨19, 5, true, ((mkRat (126373) 500000))⟩,
    ⟨20, 7, true, ((mkRat (11917) 20000))⟩,
    ⟨21, 12, true, ((mkRat (738491) 1000000))⟩,
    ⟨22, 1, false, ((mkRat (29449) 40000))⟩,
    ⟨23, 2, false, ((mkRat (76237) 200000))⟩,
    ⟨0, 2, true, ((mkRat (1579) 12500))⟩,
    ⟨4, 3, false, ((mkRat (32499) 125000))⟩,
    ⟨4, 10, true, ((mkRat (195343) 250000))⟩,
    ⟨5, 3, true, ((mkRat (1579) 12500))⟩,
    ⟨25, 10, false, ((mkRat (438013) 500000))⟩,
    ⟨6, 9, true, ((mkRat (141953) 250000))⟩,
    ⟨7, 11, true, ((mkRat (141643) 200000))⟩,
    ⟨9, 9, false, ((mkRat (54747) 62500))⟩,
    ⟨10, 0, false, ((mkRat (365281) 500000))⟩,
    ⟨11, 0, true, ((mkRat (252129) 500000))⟩,
    ⟨11, 1, true, ((mkRat (474103) 1000000))⟩,
    ⟨11, 4, false, ((mkRat (354221) 1000000))⟩,
    ⟨11, 5, false, ((mkRat (84573) 200000))⟩,
    ⟨12, 7, false, ((mkRat (829259) 1000000))⟩,
    ⟨13, 8, true, ((mkRat (897443) 1000000))⟩,
    ⟨13, 11, true, ((mkRat (9139) 12500))⟩,
    ⟨14, 13, true, ((mkRat (46481) 125000))⟩,
    ⟨15, 13, false, ((mkRat (684483) 1000000))⟩,
    ⟨16, 12, false, ((mkRat (429357) 500000))⟩,
    ⟨17, 4, true, ((mkRat (47843) 250000))⟩,
    ⟨18, 6, true, ((mkRat (265639) 1000000))⟩,
    ⟨19, 5, true, ((mkRat (265877) 1000000))⟩,
    ⟨20, 7, true, ((mkRat (30707) 50000))⟩,
    ⟨21, 12, true, ((mkRat (740971) 1000000))⟩,
    ⟨22, 1, false, ((mkRat (365281) 500000))⟩,
    ⟨23, 2, false, ((mkRat (379631) 1000000))⟩],
    [((mkRat (252129) 500000), (mkRat (365281) 500000)), ((mkRat (474103) 1000000), (mkRat (365281) 500000)), ((mkRat (1579) 12500), (mkRat (379631) 1000000)), ((mkRat (1579) 12500), (mkRat (32499) 125000)), ((mkRat (47843) 250000), (mkRat (354221) 1000000)), ((mkRat (265877) 1000000), (mkRat (84573) 200000)), ((mkRat (265639) 1000000), (mkRat (533201) 1000000)), ((mkRat (30707) 50000), (mkRat (829259) 1000000)), ((mkRat (897443) 1000000), 1), ((mkRat (141953) 250000), (mkRat (54747) 62500)), ((mkRat (195343) 250000), (mkRat (438013) 500000)), ((mkRat (9139) 12500), 1), ((mkRat (740971) 1000000), (mkRat (429357) 500000)), ((mkRat (46481) 125000), (mkRat (684483) 1000000))]⟩⟩

def bittt_node_rpmpmmpmmmpmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-411720371169) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-22926772733) 500000000000)),
    .box (0, 4, 5) false ((mkRat (-2035762073) 25000000000)),
    .box (0, 4, 6) false ((mkRat (-6254786759) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-70376361983) 125000000000)),
    .box (0, 5, 9) false ((mkRat (355086767) 7812500000)),
    .box (0, 6, 7) false ((mkRat (-21024290417) 250000000000)),
    .box (0, 6, 8) false ((mkRat (666614999) 12500000000)),
    .box (0, 6, 9) false ((mkRat (-90092909857) 1000000000000)),
    .box (0, 8, 9) false ((mkRat (28943093519) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-138453420049) 500000000000)),
    .box (1, 3, 5) false ((mkRat (26240288149) 500000000000)),
    .box (1, 5, 6) true ((mkRat (-40497206121) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-85208034187) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-5350662293) 50000000000)),
    .box (1, 5, 9) true ((mkRat (-13407449993) 1000000000000)),
    .box (1, 6, 9) false ((mkRat (87732821827) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (-159630893) 15625000000)),
    .box (2, 4, 5) true ((mkRat (5436651659) 200000000000)),
    .box (2, 4, 9) false ((mkRat (-2317368917) 12500000000)),
    .box (2, 5, 6) false ((mkRat (363194947) 25000000000)),
    .box (2, 5, 7) false ((mkRat (-45156701841) 250000000000)),
    .box (2, 5, 8) false ((mkRat (-169343887753) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-28882986293) 250000000000)),
    .box (2, 6, 7) false ((mkRat (-13013938519) 62500000000)),
    .box (2, 6, 8) false ((mkRat (-6480409183) 50000000000)),
    .box (2, 6, 9) false ((mkRat (-19945219097) 250000000000)),
    .box (2, 8, 9) false ((mkRat (11494675879) 125000000000)),
    .box (3, 4, 5) true ((mkRat (-1906992257) 6250000000)),
    .box (3, 5, 8) false ((mkRat (-217532051979) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (1749241151) 100000000000)),
    .box (3, 6, 8) false ((mkRat (-65773443327) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-327170639833) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-211580135933) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (8837354697) 200000000000)),
    .box (5, 6, 7) false ((mkRat (9912272799) 500000000000)),
    .box (5, 8, 9) false ((mkRat (1924898679) 50000000000)),
    .box (6, 7, 9) false ((mkRat (79133134423) 1000000000000)),
    .box (6, 8, 9) false ((mkRat (-303353) 1600000000)),
    .support ⟨(0, 1, 9), [], 7, ((1, 7, 9), false)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 7, ((5, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(0, 1, 8), [5], 6, ((1, 6, 8), false)⟩ false ((mkRat (159997826653) 250000000000))],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (252129) 500000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (12062607747) 125000000000))),
    (.floor (0, 1, 6) false, ((mkRat (66975295431) 500000000000))),
    (.floor (0, 1, 8) false, ((mkRat (49251635247) 125000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (474103) 1000000))),
    (.floor (0, 2, 5) true, ((mkRat (126053083331) 1000000000000))),
    (.floor (0, 2, 7) true, ((mkRat (67300343159) 250000000000))),
    (.floor (0, 2, 8) true, ((mkRat (4332827317) 12500000000))),
    (.floor (0, 3, 4) true, ((mkRat (112662372131) 125000000000))),
    (.floor (0, 3, 8) true, ((mkRat (199276686797) 500000000000))),
    (.cost (0, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (57037714711) 250000000000))),
    (.floor (1, 2, 4) true, ((mkRat (110012977977) 500000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 8) true, ((mkRat (250784518381) 500000000000))),
    (.floor (1, 2, 9) true, ((mkRat (138453420049) 500000000000))),
    (.cost (1, 3, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (411100503) 1250000000))),
    (.floor (2, 3, 5) true, ((mkRat (59588381123) 500000000000))),
    (.cost (2, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.floor (2, 4, 7) false, ((mkRat (10851907321) 25000000000))),
    (.floor (2, 4, 8) false, ((mkRat (493566423) 1250000000))),
    (.floor (2, 5, 9) false, ((mkRat (28882986293) 250000000000))),
    (.cost (2, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (1906992257) 6250000000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (133430208961) 250000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (365281) 500000))),
    (.cap (0, 1, 8) false .box, ((mkRat (159997826653) 250000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (365281) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (153756759) 156250000))),
    (.cap (0, 3, 6) true .box, ((mkRat (9946293519) 12500000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (9532337503) 12500000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (2816553403) 3125000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (2900856213) 3125000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (244897163) 312500000))),
    (.cap (0, 4, 9) false .box, ((mkRat (634173563) 781250000))),
    (.cap (0, 6, 8) false .box, ((mkRat (266119229527) 500000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (34770475121) 62500000000))),
    (.cap (0, 8, 9) false .box, ((mkRat (17755074517) 31250000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (37125178531) 62500000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (101406418363) 250000000000))),
    (.cap (1, 8, 9) false .box, ((mkRat (34100810831) 62500000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (657926208073) 1000000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (6088534749) 12500000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (51908638401) 62500000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (374853) 500000))),
    (.cap (2, 7, 8) true .box, ((mkRat (87856493643) 250000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (75401101823) 125000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (127917673) 195312500))),
    (.cap (3, 4, 8) false .box, ((mkRat (4093769613) 6250000000))),
    (.cap (3, 6, 8) false .box, ((mkRat (2905597609) 5000000000))),
    (.cap (3, 7, 8) true .box, ((mkRat (640197441) 3906250000))),
    (.cap (4, 5, 8) true .box, ((mkRat (275188208919) 500000000000)))], #[⟨.relation (.fan (1, 4, 8) 6), [70, 26, 29], ⟨areaIndex (4, 6, 8), false, ((mkRat (109813) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [78, 42, 46], ⟨areaIndex (4, 7, 9), false, ((mkRat (468939) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [79, 42, 47], ⟨areaIndex (4, 8, 9), false, ((mkRat (117251) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 8⟩), [11, 2, 0, 17, 57], ⟨areaIndex (0, 3, 5), true, ((mkRat (133371) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [10, 16, 86, 12, 60], ⟨areaIndex (0, 4, 5), true, ((mkRat (120929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [10, 17, 11, 87, 64], ⟨areaIndex (0, 3, 5), true, ((mkRat (8423) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [14, 16, 12, 17, 66], ⟨areaIndex (0, 4, 5), true, ((mkRat (27503) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 5, 8⟩), [23, 2, 22, 4, 55], ⟨areaIndex (1, 5, 8), true, ((mkRat (159343) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 8⟩), [32, 10, 41, 5, 72], ⟨areaIndex (0, 3, 8), true, ((mkRat (210821) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [41, 1, 27, 10, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (353987) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [30, 15, 42, 6, 59], ⟨areaIndex (2, 4, 9), true, ((mkRat (1107) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 89, 48, 10, 77], ⟨areaIndex (0, 4, 6), true, ((mkRat (160159) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [41, 94, 39, 14, 59], ⟨areaIndex (4, 6, 8), true, ((mkRat (110997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [83, 59, 41, 94, 14], ⟨areaIndex (3, 4, 6), false, ((mkRat (61757) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [40, 14, 51, 10, 63], ⟨areaIndex (3, 4, 8), true, ((mkRat (74721) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [51, 15, 52, 14, 63], ⟨areaIndex (4, 8, 9), true, ((mkRat (69529) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 8, 9⟩), [51, 19, 13, 54, 84], ⟨areaIndex (0, 7, 8), true, ((mkRat (156077) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [51, 4, 27, 99, 64], ⟨areaIndex (1, 7, 8), true, ((mkRat (25581) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [37, 14, 98, 9, 75], ⟨areaIndex (0, 8, 9), true, ((mkRat (150383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [51, 101, 14, 54, 67], ⟨areaIndex (4, 8, 9), true, ((mkRat (141153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [51, 101, 14, 54, 85], ⟨areaIndex (0, 7, 8), true, ((mkRat (83717) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 4, 6⟩), [35, 29, 95, 23, 70], ⟨areaIndex (2, 6, 8), true, ((mkRat (227781) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 7, 9⟩), [37, 100, 23, 54, 71], ⟨areaIndex (2, 7, 8), true, ((mkRat (102933) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 7, 9⟩), [37, 100, 23, 54, 76], ⟨areaIndex (1, 8, 9), true, ((mkRat (159811) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 6, 9⟩), [37, 43, 104, 47, 73], ⟨areaIndex (6, 8, 9), true, ((mkRat (96761) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 7, 8⟩), [102, 19, 15, 54, 68], ⟨areaIndex (4, 7, 9), true, ((mkRat (68351) 500000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 5 8), [22, 91, 90, 5, 23, 88, 56], ⟨areaIndex (2, 5, 8), true, ((mkRat (37923) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [20, 89, 31, 1, 22, 10, 58], ⟨areaIndex (1, 3, 5), true, ((mkRat (172851) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 8), [22, 14, 109, 1, 23, 89, 58], ⟨areaIndex (1, 5, 8), true, ((mkRat (103447) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 9), [22, 15, 36, 1, 24, 89, 58], ⟨areaIndex (1, 5, 9), true, ((mkRat (6207) 40000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 6 8), [104, 1, 29, 6, 23, 94, 64], ⟨areaIndex (1, 2, 6), true, ((mkRat (185799) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 6 8 9), [29, 15, 107, 1, 106, 94, 64], ⟨areaIndex (1, 6, 9), true, ((mkRat (63251) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 5 6), [22, 18, 28, 9, 113, 17, 57], ⟨areaIndex (2, 5, 6), true, ((mkRat (117911) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 5 8), [89, 23, 17, 21, 14, 22, 55], ⟨areaIndex (4, 5, 8), true, ((mkRat (144249) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 5 6 8), [16, 23, 18, 22, 17, 113, 55], ⟨areaIndex (5, 6, 8), true, ((mkRat (42097) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 7 8), [51, 0, 103, 92, 14, 25, 63], ⟨areaIndex (1, 3, 8), true, ((mkRat (64591) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [10, 29, 97, 3, 91, 26, 64], ⟨areaIndex (1, 3, 6), true, ((mkRat (208083) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 0 4 7 9), [108, 4, 19, 27, 15, 100, 63], ⟨areaIndex (1, 8, 9), true, ((mkRat (6499) 40000))⟩⟩,
    ⟨.relation (.six 1 8 3 4 5 6), [38, 29, 48, 118, 39, 111, 70], ⟨areaIndex (3, 5, 6), true, ((mkRat (191437) 1000000))⟩⟩,
    ⟨.relation (.six 1 8 4 5 6 9), [48, 120, 50, 111, 49, 29, 70], ⟨areaIndex (5, 6, 9), true, ((mkRat (29731) 200000))⟩⟩,
    ⟨.relation (.six 2 3 0 4 5 8), [89, 32, 116, 5, 17, 30, 64], ⟨areaIndex (2, 3, 5), true, ((mkRat (122223) 1000000))⟩⟩,
    ⟨.relation (.six 2 3 1 4 6 8), [26, 32, 95, 20, 29, 30, 70], ⟨areaIndex (2, 3, 6), true, ((mkRat (50451) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [92, 7, 10, 22, 1, 123, 56], ⟨areaIndex (2, 4, 5), true, ((mkRat (191371) 1000000))⟩⟩,
    ⟨.relation (.six 3 8 0 4 7 9), [13, 47, 19, 97, 15, 45, 62], ⟨areaIndex (4, 7, 9), true, ((mkRat (8703) 50000))⟩⟩,
    ⟨.relation (.six 3 9 0 2 4 8), [6, 47, 14, 33, 9, 42, 75], ⟨areaIndex (0, 3, 9), true, ((mkRat (1879) 10000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [46, 14, 19, 97, 127, 51, 61], ⟨areaIndex (4, 8, 9), true, ((mkRat (18) 125))⟩⟩,
    ⟨.relation (.six 6 8 0 1 3 4), [0, 95, 10, 29, 1, 43, 69], ⟨areaIndex (0, 6, 8), true, ((mkRat (13951) 50000))⟩⟩,
    ⟨.relation (.six 6 8 0 4 7 9), [126, 129, 19, 95, 15, 53, 63], ⟨areaIndex (6, 8, 9), true, ((mkRat (16621) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [10, 54, 97, 19, 14, 46, 62], ⟨areaIndex (4, 7, 9), true, ((mkRat (3909) 20000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [5, 128, 10, 37, 6, 47, 72], ⟨areaIndex (0, 8, 9), true, ((mkRat (53693) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [111, 2, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (198197) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [115, 7, 16], ⟨areaIndex (0, 2, 6), true, ((mkRat (84241) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [39, 59, 94], ⟨areaIndex (0, 3, 6), false, ((mkRat (146177) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [121, 88, 16], ⟨areaIndex (0, 3, 6), true, ((mkRat (452897) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [47, 127, 132], ⟨areaIndex (0, 3, 8), true, ((mkRat (61959) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [50, 65, 94], ⟨areaIndex (0, 6, 9), false, ((mkRat (69823) 125000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [17, 16, 117], ⟨areaIndex (0, 6, 8), true, ((mkRat (88597) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [39, 119, 26], ⟨areaIndex (1, 3, 4), true, ((mkRat (394083) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [95, 26, 29], ⟨areaIndex (1, 4, 8), true, ((mkRat (296997) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 9)), [50, 26, 114], ⟨areaIndex (1, 4, 9), true, ((mkRat (156251) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [42, 47, 128], ⟨areaIndex (3, 4, 8), true, ((mkRat (33) 100))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [47, 44, 130], ⟨areaIndex (3, 6, 8), true, ((mkRat (39871) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [48, 50, 122], ⟨areaIndex (4, 5, 9), true, ((mkRat (66931) 200000))⟩⟩,
    ⟨.relation (.quad (2, 3, 7, 8) [9] true), [81], ⟨areaIndex (2, 3, 8), true, ((mkRat (285109) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (6, 8, 7, 9, 0) false)) ⟨areaIndex (0, 6, 8), areaIndex (0, 6, 9), areaIndex (6, 8, 9), (mkRat (1023) 1000)⟩, [139, 138], ⟨areaIndex (6, 8, 9), true, ((mkRat (160883) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 9, 7, 8, 4) true)) ⟨areaIndex (4, 5, 9), areaIndex (4, 5, 8), areaIndex (5, 8, 9), (mkRat (1023) 1000)⟩, [145, 82], ⟨areaIndex (5, 8, 9), true, ((mkRat (154609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [55, 22, 7, 2, 10, 140, 30], ⟨areaIndex (3, 4, 5), true, ((mkRat (222011) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [55, 22, 7, 2, 136, 119, 124], ⟨areaIndex (3, 5, 6), true, ((mkRat (247039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [55, 22, 7, 2, 15, 142, 93], ⟨areaIndex (4, 5, 9), true, ((mkRat (178949) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [56, 110, 88, 2, 14, 141, 143], ⟨areaIndex (4, 5, 8), true, ((mkRat (395287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 6, 8, true⟩, [56, 110, 88, 2, 139, 29, 144], ⟨areaIndex (5, 6, 8), true, ((mkRat (46173) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 8, false⟩, [58, 125, 89, 7, 137, 146, 143], ⟨areaIndex (3, 5, 8), true, ((mkRat (348011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [58, 125, 89, 7, 127, 33, 42], ⟨areaIndex (3, 5, 9), true, ((mkRat (117859) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 8, true⟩, [59, 39, 94, 136, 137, 64], ⟨areaIndex (0, 6, 8), false, ((mkRat (501387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [59, 39, 94, 136, 14, 143], ⟨areaIndex (4, 6, 8), true, ((mkRat (59649) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [135, 150, 16, 88, 10, 94], ⟨areaIndex (0, 4, 5), true, ((mkRat (75799) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 8, true⟩, [135, 150, 16, 88, 137, 156], ⟨areaIndex (0, 5, 8), false, ((mkRat (4101) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [135, 150, 16, 88, 1, 140, 26], ⟨areaIndex (1, 4, 5), true, ((mkRat (13131) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [61, 46, 19, 127, 14, 143, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (48799) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [64, 152, 17, 158, 10, 137], ⟨areaIndex (0, 3, 5), true, ((mkRat (50711) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 2, 3, false⟩, [64, 152, 17, 158, 5, 30, 146], ⟨areaIndex (2, 3, 5), true, ((mkRat (31631) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 2, 7, false⟩, [64, 152, 17, 158, 8, 34, 105], ⟨areaIndex (2, 5, 7), true, ((mkRat (226097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 2, 8, false⟩, [64, 152, 17, 158, 9, 35], ⟨areaIndex (2, 5, 8), true, ((mkRat (221697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 9, false⟩, [64, 157, 139, 94, 15, 132], ⟨areaIndex (0, 6, 9), true, ((mkRat (35773) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 7, true⟩, [65, 50, 166, 94, 63, 19], ⟨areaIndex (0, 6, 7), false, ((mkRat (620423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 0, 8, true⟩, [65, 50, 166, 94, 64, 132], ⟨areaIndex (0, 6, 8), false, ((mkRat (124223) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [65, 50, 166, 94, 103, 51, 54], ⟨areaIndex (6, 7, 8), true, ((mkRat (101527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 1, true⟩, [168, 153, 17, 16, 3, 133], ⟨areaIndex (0, 1, 5), true, ((mkRat (99261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 2, false⟩, [168, 153, 17, 16, 134, 9], ⟨areaIndex (0, 2, 5), true, ((mkRat (127943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 4, true⟩, [168, 153, 17, 16, 94, 14], ⟨areaIndex (0, 4, 5), true, ((mkRat (159867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 3, 4, true⟩, [168, 153, 17, 16, 59, 96, 143], ⟨areaIndex (3, 4, 5), false, ((mkRat (600161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 3, 8, true⟩, [168, 153, 17, 16, 62, 80], ⟨areaIndex (3, 5, 8), false, ((mkRat (336341) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 4, 8, false⟩, [168, 153, 17, 16, 64, 83], ⟨areaIndex (4, 5, 8), false, ((mkRat (132857) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 0, 3, false⟩, [70, 157, 29, 26, 0, 10, 137], ⟨areaIndex (0, 3, 6), true, ((mkRat (591197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 3, false⟩, [70, 157, 29, 26, 20, 30, 146], ⟨areaIndex (2, 3, 6), true, ((mkRat (16519) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 5, true⟩, [70, 157, 29, 26, 22, 125, 165], ⟨areaIndex (2, 5, 6), true, ((mkRat (145061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 3, 5, true⟩, [70, 157, 29, 26, 110, 149, 154], ⟨areaIndex (3, 5, 6), true, ((mkRat (275183) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 5, 9, false⟩, [70, 157, 29, 26, 112, 151, 148], ⟨areaIndex (5, 6, 9), true, ((mkRat (25173) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [173, 48, 179, 39, 0, 1, 170], ⟨areaIndex (0, 1, 6), true, ((mkRat (78849) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [173, 48, 179, 39, 10, 172], ⟨areaIndex (0, 4, 6), true, ((mkRat (41109) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 5, true⟩, [78, 131, 46, 42, 163, 125, 164], ⟨areaIndex (2, 5, 9), true, ((mkRat (172519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [79, 161, 47, 42, 10, 137], ⟨areaIndex (0, 3, 9), true, ((mkRat (198347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [174, 148, 47, 155, 173, 175], ⟨areaIndex (4, 5, 9), false, ((mkRat (101029) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 3, 8, true⟩, [175, 153, 157, 48, 79, 174], ⟨areaIndex (3, 6, 8), false, ((mkRat (548819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 8, true⟩, [185, 180, 50, 48, 64, 159, 132], ⟨areaIndex (0, 6, 8), false, ((mkRat (19733) 40000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [125, 171, 172], ⟨areaIndex (0, 2, 4), true, ((mkRat (479181) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [178, 171, 16], ⟨areaIndex (0, 2, 6), true, ((mkRat (91501) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 4) 6), [59, 39, 182], ⟨areaIndex (0, 3, 6), false, ((mkRat (45413) 62500))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [47, 184, 132], ⟨areaIndex (0, 3, 8), true, ((mkRat (506119) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 5), [17, 16, 153], ⟨areaIndex (0, 6, 8), true, ((mkRat (92673) 250000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [157, 26, 29], ⟨areaIndex (1, 4, 8), true, ((mkRat (152649) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [39, 179, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (461183) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 161], ⟨areaIndex (3, 4, 8), true, ((mkRat (95299) 250000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [47, 44, 147], ⟨areaIndex (3, 6, 8), true, ((mkRat (346883) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [48, 50, 180], ⟨areaIndex (4, 5, 9), true, ((mkRat (48423) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [191, 1, 14, 0, 59], ⟨areaIndex (0, 1, 8), true, ((mkRat (201731) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 6⟩), [162, 181, 0, 16, 190], ⟨areaIndex (0, 1, 5), true, ((mkRat (27141) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 8⟩), [9, 16, 189, 17, 187], ⟨areaIndex (0, 2, 5), true, ((mkRat (67171) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [10, 16, 162, 182, 190], ⟨areaIndex (0, 4, 5), true, ((mkRat (161263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [10, 17, 191, 201, 64], ⟨areaIndex (0, 3, 5), true, ((mkRat (211107) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [14, 16, 182, 17, 187], ⟨areaIndex (0, 4, 5), true, ((mkRat (161829) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [15, 17, 203, 132, 64], ⟨areaIndex (0, 5, 9), true, ((mkRat (126709) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [42, 191, 47, 10, 79], ⟨areaIndex (0, 3, 9), true, ((mkRat (19983) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 6, 8, 9⟩), [146, 44, 177, 47, 186], ⟨areaIndex (2, 3, 9), true, ((mkRat (931) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [195, 1, 193, 10, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (9909) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 203, 48, 10, 173], ⟨areaIndex (0, 4, 6), true, ((mkRat (8237) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [195, 208, 39, 14, 59], ⟨areaIndex (4, 6, 8), true, ((mkRat (25881) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 8⟩), [83, 59, 195, 208, 14], ⟨areaIndex (3, 4, 6), false, ((mkRat (220927) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [51, 15, 131, 14, 63], ⟨areaIndex (4, 8, 9), true, ((mkRat (53913) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [51, 132, 14, 54, 85], ⟨areaIndex (0, 7, 8), true, ((mkRat (90101) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [20, 203, 163, 1, 22, 10, 58], ⟨areaIndex (1, 3, 5), true, ((mkRat (92703) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 9), [22, 15, 183, 1, 24, 203, 58], ⟨areaIndex (1, 5, 9), true, ((mkRat (34329) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [195, 199, 14, 213, 191, 160, 59], ⟨areaIndex (1, 5, 8), true, ((mkRat (240349) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [10, 29, 195, 181, 191, 26, 64], ⟨areaIndex (1, 3, 6), true, ((mkRat (243729) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [207, 200, 10, 22, 1, 163, 56], ⟨areaIndex (2, 4, 5), true, ((mkRat (207753) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 6), [216, 200, 176, 22, 181, 163, 56], ⟨areaIndex (2, 5, 6), true, ((mkRat (154217) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [195, 200, 14, 163, 191, 217, 59], ⟨areaIndex (2, 5, 8), true, ((mkRat (270433) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 6 8), [181, 47, 29, 205, 198, 44, 187], ⟨areaIndex (1, 3, 9), true, ((mkRat (143459) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [0, 48, 207, 16, 1, 179, 59], ⟨areaIndex (1, 5, 6), true, ((mkRat (55561) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 4 7 9), [131, 192, 19, 209, 15, 169, 63], ⟨areaIndex (6, 8, 9), true, ((mkRat (83459) 500000))⟩⟩,
    ⟨.relation (.six 6 8 1 3 4 5), [194, 29, 160, 196, 213, 209, 69], ⟨areaIndex (5, 6, 8), true, ((mkRat (94639) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [10, 54, 195, 19, 14, 46, 62], ⟨areaIndex (4, 7, 9), true, ((mkRat (203943) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [5, 211, 10, 37, 188, 47, 72], ⟨areaIndex (0, 8, 9), true, ((mkRat (112809) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [213, 202, 199], ⟨areaIndex (0, 1, 3), true, ((mkRat (505077) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [215, 199, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (441913) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [218, 200, 16], ⟨areaIndex (0, 2, 6), true, ((mkRat (381559) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [39, 59, 208], ⟨areaIndex (0, 3, 6), false, ((mkRat (22697) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [46, 205, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (38583) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [47, 205, 225], ⟨areaIndex (0, 3, 8), true, ((mkRat (32403) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [64, 203, 17], ⟨areaIndex (4, 5, 8), false, ((mkRat (264421) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [209, 64, 208], ⟨areaIndex (0, 6, 8), false, ((mkRat (244763) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [50, 65, 208], ⟨areaIndex (0, 6, 9), false, ((mkRat (554003) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [17, 16, 223], ⟨areaIndex (0, 6, 8), true, ((mkRat (187639) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [204, 16, 180], ⟨areaIndex (0, 6, 9), true, ((mkRat (421093) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [39, 216, 26], ⟨areaIndex (1, 3, 4), true, ((mkRat (429729) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [209, 26, 29], ⟨areaIndex (1, 4, 8), true, ((mkRat (63081) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [42, 46, 224], ⟨areaIndex (3, 4, 7), true, ((mkRat (389943) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [42, 47, 211], ⟨areaIndex (3, 4, 8), true, ((mkRat (100413) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [47, 44, 222], ⟨areaIndex (3, 6, 8), true, ((mkRat (176459) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (6, 8, 7, 9, 0) false)) ⟨areaIndex (0, 6, 8), areaIndex (0, 6, 9), areaIndex (6, 8, 9), (mkRat (1023) 1000)⟩, [235, 234], ⟨areaIndex (6, 8, 9), true, ((mkRat (172047) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 9, 7, 8, 4) true)) ⟨areaIndex (4, 5, 9), areaIndex (4, 5, 8), areaIndex (5, 8, 9), (mkRat (1023) 1000)⟩, [197, 232], ⟨areaIndex (5, 8, 9), true, ((mkRat (1497) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [55, 22, 200, 199, 176, 216, 177], ⟨areaIndex (3, 5, 6), true, ((mkRat (308459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [55, 22, 200, 199, 205, 220, 206], ⟨areaIndex (3, 5, 9), true, ((mkRat (124373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [56, 213, 202, 199, 14, 238, 240], ⟨areaIndex (4, 5, 8), true, ((mkRat (424303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [59, 39, 208, 176, 14, 240], ⟨areaIndex (4, 6, 8), true, ((mkRat (132829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 3, true⟩, [229, 244, 16, 202, 229], ⟨areaIndex (0, 3, 5), false, ((mkRat (64969) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [229, 244, 16, 202, 10, 208], ⟨areaIndex (0, 4, 5), true, ((mkRat (16329) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 7, true⟩, [229, 244, 16, 202, 230, 167], ⟨areaIndex (0, 5, 7), false, ((mkRat (114043) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 8, true⟩, [229, 244, 16, 202, 231, 233], ⟨areaIndex (0, 5, 8), false, ((mkRat (1907) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 9, true⟩, [229, 244, 16, 202, 205, 234], ⟨areaIndex (0, 5, 9), false, ((mkRat (44439) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [229, 244, 16, 202, 1, 237, 26], ⟨areaIndex (1, 4, 5), true, ((mkRat (34029) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 6, 8, true⟩, [229, 244, 16, 202, 235, 241], ⟨areaIndex (5, 6, 8), true, ((mkRat (25571) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [64, 246, 17, 249, 10, 231], ⟨areaIndex (0, 3, 5), true, ((mkRat (42997) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 9, false⟩, [64, 246, 17, 249, 15, 225], ⟨areaIndex (0, 5, 9), true, ((mkRat (129369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 8, true⟩, [64, 247, 235, 208, 64], ⟨areaIndex (0, 6, 8), false, ((mkRat (243051) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [65, 50, 236, 208, 212, 51, 54], ⟨areaIndex (6, 7, 8), true, ((mkRat (10299) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 1, true⟩, [257, 254, 17, 16, 181, 227], ⟨areaIndex (0, 1, 5), true, ((mkRat (28679) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 2, false⟩, [257, 254, 17, 16, 228, 9], ⟨areaIndex (0, 2, 5), true, ((mkRat (69657) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 4, true⟩, [257, 254, 17, 16, 208, 14], ⟨areaIndex (0, 4, 5), true, ((mkRat (41073) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 2, 3, false⟩, [257, 254, 17, 16, 5, 177, 146], ⟨areaIndex (2, 3, 5), true, ((mkRat (162527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 3, 4, true⟩, [257, 254, 17, 16, 59, 210, 240], ⟨areaIndex (3, 4, 5), false, ((mkRat (286469) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 3, 6, true⟩, [257, 254, 17, 16, 229, 241], ⟨areaIndex (3, 5, 6), false, ((mkRat (3047) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 3, 8, true⟩, [257, 254, 17, 16, 62, 186], ⟨areaIndex (3, 5, 8), false, ((mkRat (165357) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 4, 8, false⟩, [257, 254, 17, 16, 64, 83], ⟨areaIndex (4, 5, 8), false, ((mkRat (525829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 5, true⟩, [70, 247, 29, 26, 22, 217, 219], ⟨areaIndex (2, 5, 6), true, ((mkRat (159991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 5, 9, false⟩, [70, 247, 29, 26, 214, 197, 243], ⟨areaIndex (5, 6, 9), true, ((mkRat (224657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [263, 48, 244, 39, 226, 1, 259], ⟨areaIndex (0, 1, 6), true, ((mkRat (163413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, true⟩, [263, 48, 244, 39, 59, 248], ⟨areaIndex (0, 3, 6), false, ((mkRat (717311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [263, 48, 244, 39, 10, 261], ⟨areaIndex (0, 4, 6), true, ((mkRat (21621) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [263, 48, 244, 39, 240, 246], ⟨areaIndex (4, 6, 8), true, ((mkRat (13407) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [79, 211, 47, 42, 10, 231], ⟨areaIndex (0, 3, 9), true, ((mkRat (201581) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 5, true⟩, [79, 211, 47, 42, 262, 217, 219], ⟨areaIndex (2, 5, 9), true, ((mkRat (184269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [265, 243, 47, 245, 263, 266], ⟨areaIndex (4, 5, 9), false, ((mkRat (241761) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 3, 8, true⟩, [266, 254, 272, 48, 79, 265], ⟨areaIndex (3, 6, 8), false, ((mkRat (270973) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 7, true⟩, [275, 268, 50, 48, 63, 250, 19], ⟨areaIndex (0, 6, 7), false, ((mkRat (597171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 8, true⟩, [275, 268, 50, 48, 64, 251, 225], ⟨areaIndex (0, 6, 8), false, ((mkRat (468159) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 9, true⟩, [275, 268, 50, 48, 65, 252], ⟨areaIndex (0, 6, 9), false, ((mkRat (27111) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [213, 255, 259], ⟨areaIndex (0, 1, 3), true, ((mkRat (515107) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 5), [215, 259, 17], ⟨areaIndex (0, 1, 8), true, ((mkRat (89613) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [217, 260, 261], ⟨areaIndex (0, 2, 4), true, ((mkRat (511359) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [267, 260, 16], ⟨areaIndex (0, 2, 6), true, ((mkRat (78461) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 6) 5), [244, 255, 16], ⟨areaIndex (0, 3, 6), true, ((mkRat (154111) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [46, 273, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (387581) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [47, 273, 225], ⟨areaIndex (0, 3, 8), true, ((mkRat (520199) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 5), [17, 16, 254], ⟨areaIndex (0, 6, 8), true, ((mkRat (48821) 125000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 5), [278, 17, 16], ⟨areaIndex (5, 6, 8), false, ((mkRat (282159) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [256, 16, 268], ⟨areaIndex (0, 6, 9), true, ((mkRat (223513) 500000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [272, 26, 29], ⟨areaIndex (1, 4, 8), true, ((mkRat (32007) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [39, 244, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (494459) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [47, 245, 243], ⟨areaIndex (3, 5, 8), true, ((mkRat (202249) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [47, 44, 242], ⟨areaIndex (3, 6, 8), true, ((mkRat (358047) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [48, 272, 254], ⟨areaIndex (4, 5, 8), true, ((mkRat (215819) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [48, 50, 268], ⟨areaIndex (4, 5, 9), true, ((mkRat (410657) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 8⟩), [281, 16, 269, 17, 278], ⟨areaIndex (0, 1, 5), true, ((mkRat (12147) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 8⟩), [9, 16, 283, 17, 278], ⟨areaIndex (0, 2, 5), true, ((mkRat (146789) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [286, 16, 284, 17, 278], ⟨areaIndex (0, 3, 5), true, ((mkRat (112897) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [14, 16, 271, 17, 278], ⟨areaIndex (0, 4, 5), true, ((mkRat (172223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [42, 286, 47, 10, 79], ⟨areaIndex (0, 3, 9), true, ((mkRat (20183) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 5, 6⟩), [262, 216, 177, 213, 264], ⟨areaIndex (1, 2, 3), true, ((mkRat (29083) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 6, 8, 9⟩), [146, 44, 177, 47, 276], ⟨areaIndex (2, 3, 9), true, ((mkRat (94281) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 5, 8, 9⟩), [42, 292, 291, 47, 79], ⟨areaIndex (3, 5, 9), true, ((mkRat (127637) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 299, 48, 10, 263], ⟨areaIndex (0, 4, 6), true, ((mkRat (34851) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 6⟩), [291, 16, 48, 298, 264], ⟨areaIndex (0, 4, 5), true, ((mkRat (175867) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 8⟩), [292, 16, 244, 17, 288], ⟨areaIndex (0, 3, 5), true, ((mkRat (234991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 6, 8, 9⟩), [17, 268, 16, 243, 288], ⟨areaIndex (0, 5, 9), true, ((mkRat (135723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 8⟩), [244, 287, 293, 16, 270], ⟨areaIndex (5, 6, 8), true, ((mkRat (214373) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [39, 308, 293, 48, 264], ⟨areaIndex (4, 6, 8), true, ((mkRat (13977) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 6, 7⟩), [29, 212, 281, 258, 278], ⟨areaIndex (1, 7, 8), true, ((mkRat (67183) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [51, 225, 14, 54, 85], ⟨areaIndex (0, 7, 8), true, ((mkRat (182353) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [301, 305, 262, 1, 22, 10, 58], ⟨areaIndex (1, 3, 5), true, ((mkRat (191433) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 5 9), [22, 15, 274, 1, 24, 305, 58], ⟨areaIndex (1, 5, 9), true, ((mkRat (89231) 500000))⟩⟩,
    ⟨.relation (.six 0 6 4 7 8 9), [51, 289, 54, 304, 224, 287, 277], ⟨areaIndex (4, 8, 9), true, ((mkRat (230139) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [240, 296, 14, 312, 286, 253, 59], ⟨areaIndex (1, 5, 8), true, ((mkRat (8017) 31250))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 8), [10, 29, 240, 269, 286, 26, 64], ⟨areaIndex (1, 3, 6), true, ((mkRat (50489) 200000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 7), [10, 310, 239, 281, 285, 290, 63], ⟨areaIndex (1, 3, 8), true, ((mkRat (452319) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [237, 297, 10, 22, 1, 262, 56], ⟨areaIndex (2, 4, 5), true, ((mkRat (27721) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 6), [316, 297, 284, 22, 269, 262, 56], ⟨areaIndex (2, 5, 6), true, ((mkRat (165549) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 3 4 8), [240, 297, 14, 262, 286, 318, 59], ⟨areaIndex (2, 5, 8), true, ((mkRat (291771) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 5 6 8), [221, 47, 29, 303, 315, 44, 288], ⟨areaIndex (1, 3, 9), true, ((mkRat (40813) 250000))⟩⟩,
    ⟨.relation (.six 4 5 0 2 3 8), [5, 294, 146, 305, 286, 318, 263], ⟨areaIndex (0, 2, 8), true, ((mkRat (179467) 500000))⟩⟩,
    ⟨.relation (.six 4 5 1 3 6 8), [293, 253, 29, 291, 317, 48, 266], ⟨areaIndex (1, 3, 6), true, ((mkRat (130067) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [280, 48, 237, 16, 1, 244, 59], ⟨areaIndex (1, 5, 6), true, ((mkRat (59223) 500000))⟩⟩,
    ⟨.relation (.six 6 8 0 4 7 9), [224, 287, 19, 309, 15, 258, 63], ⟨areaIndex (6, 8, 9), true, ((mkRat (176809) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [10, 54, 240, 19, 14, 46, 62], ⟨areaIndex (4, 7, 9), true, ((mkRat (103027) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 2 3 4), [5, 314, 10, 37, 282, 47, 72], ⟨areaIndex (0, 8, 9), true, ((mkRat (116107) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 5 6), [312, 325, 324, 47, 323, 243, 264], ⟨areaIndex (1, 8, 9), true, ((mkRat (30699) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [319, 297, 16], ⟨areaIndex (0, 2, 6), true, ((mkRat (202669) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [291, 306, 305], ⟨areaIndex (0, 3, 4), true, ((mkRat (905317) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [39, 59, 304], ⟨areaIndex (0, 3, 6), false, ((mkRat (716789) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [244, 306, 16], ⟨areaIndex (0, 3, 6), true, ((mkRat (12729) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [276, 331, 287], ⟨areaIndex (0, 3, 8), false, ((mkRat (868167) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [47, 300, 327], ⟨areaIndex (0, 3, 8), true, ((mkRat (131761) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [64, 305, 17], ⟨areaIndex (4, 5, 8), false, ((mkRat (128701) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [295, 305, 307], ⟨areaIndex (0, 4, 9), true, ((mkRat (722247) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [309, 304, 287], ⟨areaIndex (0, 4, 8), true, ((mkRat (704593) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [17, 16, 308], ⟨areaIndex (0, 6, 8), true, ((mkRat (400373) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 9)), [307, 16, 268], ⟨areaIndex (0, 6, 9), true, ((mkRat (22669) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [39, 323, 26], ⟨areaIndex (1, 3, 4), true, ((mkRat (223067) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [47, 321, 328], ⟨areaIndex (1, 3, 8), true, ((mkRat (125461) 250000))⟩⟩,
    ⟨.relation (.affine (1, 4, 6, 8)), [309, 26, 29], ⟨areaIndex (1, 4, 8), true, ((mkRat (32577) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [42, 47, 314], ⟨areaIndex (3, 4, 8), true, ((mkRat (416139) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [47, 44, 325], ⟨areaIndex (3, 6, 8), true, ((mkRat (362809) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [335, 48, 308], ⟨areaIndex (4, 6, 8), false, ((mkRat (207431) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [48, 309, 308], ⟨areaIndex (4, 5, 8), true, ((mkRat (447143) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 9, 7, 8, 6) true)) ⟨areaIndex (0, 6, 9), areaIndex (0, 6, 8), areaIndex (0, 8, 9), (mkRat (1023) 1000)⟩, [339, 278], ⟨areaIndex (0, 8, 9), true, ((mkRat (122949) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (6, 8, 7, 9, 0) false)) ⟨areaIndex (0, 6, 8), areaIndex (0, 6, 9), areaIndex (6, 8, 9), (mkRat (1023) 1000)⟩, [338, 279], ⟨areaIndex (6, 8, 9), true, ((mkRat (188163) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 9, 7, 8, 4) true)) ⟨areaIndex (4, 5, 9), areaIndex (4, 5, 8), areaIndex (5, 8, 9), (mkRat (1023) 1000)⟩, [295, 335], ⟨areaIndex (5, 8, 9), true, ((mkRat (102001) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (4, 8, 7, 9, 5) false)) ⟨areaIndex (4, 5, 8), areaIndex (4, 5, 9), areaIndex (4, 8, 9), (mkRat (1023) 1000)⟩, [346, 275], ⟨areaIndex (4, 8, 9), true, ((mkRat (1179) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [55, 22, 297, 296, 332, 323, 177], ⟨areaIndex (3, 5, 6), true, ((mkRat (65331) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [55, 22, 297, 296, 300, 321, 302], ⟨areaIndex (3, 5, 9), true, ((mkRat (13199) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 4, 8, true⟩, [59, 39, 304, 332, 337, 343], ⟨areaIndex (4, 6, 8), true, ((mkRat (140279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 3, true⟩, [331, 351, 16, 306, 331], ⟨areaIndex (0, 3, 5), false, ((mkRat (148567) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 8, true⟩, [331, 351, 16, 306, 334, 278], ⟨areaIndex (0, 5, 8), false, ((mkRat (125687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 9, true⟩, [331, 351, 16, 306, 300, 279], ⟨areaIndex (0, 5, 9), false, ((mkRat (198583) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 6, 8, true⟩, [331, 351, 16, 306, 338, 344], ⟨areaIndex (5, 6, 8), true, ((mkRat (22953) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 9, false⟩, [64, 346, 17, 305, 336, 347], ⟨areaIndex (0, 5, 9), true, ((mkRat (140893) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 7, 9, true⟩, [64, 346, 17, 305, 19, 326, 54], ⟨areaIndex (5, 7, 9), true, ((mkRat (6651) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 4, true⟩, [64, 353, 338, 304, 59, 343], ⟨areaIndex (3, 4, 6), false, ((mkRat (169961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 4, 7, false⟩, [64, 353, 338, 304, 63, 51], ⟨areaIndex (4, 6, 7), false, ((mkRat (226937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 7, 8, false⟩, [65, 295, 358, 305, 311, 51, 54], ⟨areaIndex (5, 7, 8), true, ((mkRat (138203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [65, 50, 339, 304, 311, 51, 54], ⟨areaIndex (6, 7, 8), true, ((mkRat (103237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 2, false⟩, [278, 357, 17, 16, 329, 322], ⟨areaIndex (0, 2, 5), true, ((mkRat (75911) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 1, 3, false⟩, [278, 357, 17, 16, 56, 323, 341], ⟨areaIndex (1, 3, 5), false, ((mkRat (144471) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 1, 4, true⟩, [278, 357, 17, 16, 1, 26, 342], ⟨areaIndex (1, 4, 5), true, ((mkRat (139239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 3, 4, true⟩, [278, 357, 17, 16, 59, 360, 343], ⟨areaIndex (3, 4, 5), false, ((mkRat (544179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 3, 8, true⟩, [278, 357, 17, 16, 333, 276], ⟨areaIndex (3, 5, 8), false, ((mkRat (315451) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 4, 7, false⟩, [278, 357, 17, 16, 63, 361, 51], ⟨areaIndex (4, 5, 7), false, ((mkRat (586077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 4, 8, false⟩, [278, 357, 17, 16, 64, 345], ⟨areaIndex (4, 5, 8), false, ((mkRat (20541) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 2, 5, true⟩, [70, 353, 29, 26, 22, 318, 320], ⟨areaIndex (2, 5, 6), true, ((mkRat (5253) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 8, 4), 6, 5, 9, false⟩, [70, 353, 29, 26, 313, 295, 349], ⟨areaIndex (5, 6, 9), true, ((mkRat (118777) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, true⟩, [367, 48, 351, 39, 59, 354], ⟨areaIndex (0, 3, 6), false, ((mkRat (698479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [367, 48, 351, 39, 330, 305], ⟨areaIndex (0, 4, 6), true, ((mkRat (184773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 1, 4, true⟩, [367, 48, 351, 39, 340, 366], ⟨areaIndex (1, 4, 6), true, ((mkRat (2501) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 8, true⟩, [367, 48, 351, 39, 343, 346], ⟨areaIndex (4, 6, 8), true, ((mkRat (73767) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [79, 350, 47, 42, 330, 334], ⟨areaIndex (0, 3, 9), true, ((mkRat (50843) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 4, 5, true⟩, [368, 349, 47, 352, 367, 370], ⟨areaIndex (4, 5, 9), false, ((mkRat (9151) 20000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 4, 8, false⟩, [370, 357, 376, 48, 370], ⟨areaIndex (4, 6, 8), false, ((mkRat (38199) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 8, true⟩, [378, 372, 50, 48, 64, 355, 347], ⟨areaIndex (0, 6, 8), false, ((mkRat (88133) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 9), 6, 0, 9, true⟩, [378, 372, 50, 48, 65, 356], ⟨areaIndex (0, 6, 9), false, ((mkRat (261061) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [371, 364, 16], ⟨areaIndex (0, 2, 6), true, ((mkRat (206459) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 6) 5), [351, 306, 16], ⟨areaIndex (0, 3, 6), true, ((mkRat (327323) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 6) 5), [373, 351, 16], ⟨areaIndex (0, 3, 5), false, ((mkRat (34853) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [47, 377, 347], ⟨areaIndex (0, 3, 8), true, ((mkRat (54227) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [376, 374, 338], ⟨areaIndex (0, 4, 8), true, ((mkRat (18317) 25000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 5), [17, 16, 357], ⟨areaIndex (0, 6, 8), true, ((mkRat (41553) 100000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 5), [380, 17, 16], ⟨areaIndex (5, 6, 8), false, ((mkRat (50933) 200000))⟩⟩,
    ⟨.relation (.fan (1, 4, 8) 6), [376, 375, 29], ⟨areaIndex (1, 4, 8), true, ((mkRat (170287) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [39, 351, 48], ⟨areaIndex (3, 4, 5), true, ((mkRat (102531) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 9), [46, 352, 359], ⟨areaIndex (3, 5, 7), true, ((mkRat (165703) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [47, 352, 349], ⟨areaIndex (3, 5, 8), true, ((mkRat (6703) 15625))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [47, 44, 348], ⟨areaIndex (3, 6, 8), true, ((mkRat (374163) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [48, 376, 357], ⟨areaIndex (4, 5, 8), true, ((mkRat (29379) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 9) 6), [48, 50, 372], ⟨areaIndex (4, 5, 9), true, ((mkRat (211777) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 6, 8⟩), [5, 387, 382, 385, 373], ⟨areaIndex (0, 2, 8), true, ((mkRat (187949) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [385, 16, 383, 17, 380], ⟨areaIndex (0, 3, 5), true, ((mkRat (126301) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 6, 8⟩), [384, 380, 383, 17, 16], ⟨areaIndex (0, 3, 8), false, ((mkRat (166629) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [386, 16, 374, 17, 380], ⟨areaIndex (0, 4, 5), true, ((mkRat (193623) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 5, 8⟩), [146, 397, 392, 5, 398], ⟨areaIndex (2, 3, 5), true, ((mkRat (16791) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 5, 8⟩), [394, 1, 389, 399, 64], ⟨areaIndex (1, 4, 5), true, ((mkRat (139929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 8⟩), [392, 16, 351, 17, 384], ⟨areaIndex (5, 6, 8), true, ((mkRat (252041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 8⟩), [384, 388, 351, 17, 16], ⟨areaIndex (3, 5, 8), false, ((mkRat (436859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 8⟩), [384, 388, 392, 16, 17], ⟨areaIndex (3, 5, 6), false, ((mkRat (167261) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 6, 8⟩), [384, 388, 392, 16, 351], ⟨areaIndex (0, 5, 8), false, ((mkRat (2381) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 2, 3, 4⟩), [400, 401, 390, 22, 365], ⟨areaIndex (2, 4, 5), true, ((mkRat (3079) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 3, 4, 6⟩), [400, 48, 406, 351, 367], ⟨areaIndex (2, 5, 6), true, ((mkRat (88277) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 3, 6, 8⟩), [400, 402, 407, 392, 404], ⟨areaIndex (2, 5, 8), true, ((mkRat (176461) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 2, 3, 7, 8⟩), [400, 362, 408, 391, 403], ⟨areaIndex (2, 5, 7), true, ((mkRat (320849) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 6, 7⟩), [404, 369, 391, 48, 390], ⟨areaIndex (5, 6, 7), false, ((mkRat (322313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 6, 8⟩), [390, 402, 392, 48, 370], ⟨areaIndex (3, 5, 6), true, ((mkRat (41163) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 6, 8⟩), [390, 402, 392, 48, 404], ⟨areaIndex (4, 5, 8), true, ((mkRat (126379) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 7, 8⟩), [390, 362, 391, 412, 403], ⟨areaIndex (4, 5, 7), true, ((mkRat (545671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 4, 7, 8⟩), [403, 369, 391, 412, 390], ⟨areaIndex (5, 7, 8), false, ((mkRat (34527) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 3, 6, 7, 8⟩), [391, 402, 411, 362, 403], ⟨areaIndex (5, 6, 7), true, ((mkRat (147689) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 4, 6, 8, 9⟩), [395, 402, 48, 349, 370], ⟨areaIndex (5, 6, 9), true, ((mkRat (244827) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 8⟩), [411, 387, 393, 16, 388], ⟨areaIndex (0, 3, 6), true, ((mkRat (134791) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 5, 8⟩), [373, 388, 411, 387, 16], ⟨areaIndex (3, 6, 8), false, ((mkRat (441317) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 8, 9⟩), [418, 381, 44, 387, 417], ⟨areaIndex (6, 8, 9), false, ((mkRat (56911) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 5, 7, 8⟩), [16, 363, 387, 415, 388], ⟨areaIndex (0, 6, 7), true, ((mkRat (25983) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 8⟩), [39, 402, 393, 48, 404], ⟨areaIndex (4, 6, 8), true, ((mkRat (17409) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 5, 7, 8, 9⟩), [410, 419, 416, 363, 402], ⟨areaIndex (6, 7, 9), false, ((mkRat (263611) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 6, 8, 9⟩), [19, 363, 420, 54, 422], ⟨areaIndex (0, 7, 8), true, ((mkRat (219753) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 4, 5, 8⟩), [74, 414, 409, 51, 413], ⟨areaIndex (2, 7, 8), false, ((mkRat (52019) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 7, 9⟩), [37, 423, 396, 54, 424], ⟨areaIndex (0, 8, 9), true, ((mkRat (266227) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 5, 6⟩), [379, 405, 64, 388, 412], ⟨areaIndex (0, 6, 8), false, ((mkRat (53847) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 5, 6⟩), [412, 387, 379, 405, 388], ⟨areaIndex (0, 4, 8), true, ((mkRat (11772) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 6, 9⟩), [64, 419, 421, 425, 387], ⟨areaIndex (4, 8, 9), false, ((mkRat (2657) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [51, 425, 427, 54, 428], ⟨areaIndex (0, 7, 8), true, ((mkRat (223057) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 5, 6, 7⟩), [429, 402, 17, 363, 426], ⟨areaIndex (5, 7, 8), true, ((mkRat (30559) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 5, 7⟩), [146, 430, 408, 45, 403], ⟨areaIndex (2, 7, 8), true, ((mkRat (3497) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 4, 5, 7⟩), [431, 412, 408, 51, 75], ⟨areaIndex (5, 7, 8), true, ((mkRat (80839) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 4, 5, 7⟩), [75, 414, 408, 51, 412], ⟨areaIndex (2, 7, 8), false, ((mkRat (1911) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 5, 7, 9⟩), [37, 432, 408, 54, 433], ⟨areaIndex (5, 8, 9), true, ((mkRat (250433) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 4, 5, 6, 9⟩), [370, 419, 421, 434, 402], ⟨areaIndex (4, 8, 9), false, ((mkRat (50849) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 4, 5, 7, 9⟩), [51, 434, 412, 54, 414], ⟨areaIndex (4, 8, 9), true, ((mkRat (101809) 250000))⟩⟩]⟩, .interval 436 435⟩

def bittt_node_rpmpmmpmmmpmStage0Input : Box := [((mkRat (13317) 31250), (mkRat (96343) 100000)), ((mkRat (91773) 250000), (mkRat (911247) 1000000)), ((mkRat (102031) 1000000), (mkRat (80019) 200000)), ((mkRat (96517) 1000000), (mkRat (281437) 1000000)), ((mkRat (89541) 500000), (mkRat (463) 800)), ((mkRat (30061) 125000), (mkRat (599683) 1000000)), ((mkRat (118339) 500000), (mkRat (22447) 40000)), ((mkRat (15471) 31250), (mkRat (10461) 12500)), ((mkRat (43723) 50000), 1), ((mkRat (528877) 1000000), (mkRat (440701) 500000)), ((mkRat (189497) 250000), (mkRat (440339) 500000)), ((mkRat (132669) 200000), 1), ((mkRat (22687) 31250), (mkRat (872701) 1000000)), ((mkRat (41423) 125000), (mkRat (1741) 2500))]

def bittt_node_rpmpmmpmmmpmStage0Facts0 : List SFact := (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))

def bittt_node_rpmpmmpmmmpmStage0SignData1 : List SignStep := (bittt_node_rpmpmmpmmmpmStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpmmmpmStage0Facts1 : List SFact := bittt_node_rpmpmmpmmmpmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmpmStage0Facts0
theorem bittt_node_rpmpmmpmmmpmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts0 bittt_node_rpmpmmpmmmpmStage0SignData1 = some bittt_node_rpmpmmpmmmpmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpmStage0SignData2 : List SignStep := (bittt_node_rpmpmmpmmmpmStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpmmmpmStage0Facts2 : List SFact := bittt_node_rpmpmmpmmmpmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmpmStage0Facts1
theorem bittt_node_rpmpmmpmmmpmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts1 bittt_node_rpmpmmpmmmpmStage0SignData2 = some bittt_node_rpmpmmpmmmpmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpmStage0SignData3 : List SignStep := (bittt_node_rpmpmmpmmmpmStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpmmmpmStage0Facts3 : List SFact := bittt_node_rpmpmmpmmmpmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmpmStage0Facts2
theorem bittt_node_rpmpmmpmmmpmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts2 bittt_node_rpmpmmpmmmpmStage0SignData3 = some bittt_node_rpmpmmpmmmpmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpmStage0SignData4 : List SignStep := (bittt_node_rpmpmmpmmmpmStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpmmmpmStage0Facts4 : List SFact := bittt_node_rpmpmmpmmmpmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmpmStage0Facts3
theorem bittt_node_rpmpmmpmmmpmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts3 bittt_node_rpmpmmpmmmpmStage0SignData4 = some bittt_node_rpmpmmpmmmpmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpmStage0SignData5 : List SignStep := (bittt_node_rpmpmmpmmmpmStage0.signs.drop 32).take 8
def bittt_node_rpmpmmpmmmpmStage0Facts5 : List SFact := bittt_node_rpmpmmpmmmpmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmpmStage0Facts4
theorem bittt_node_rpmpmmpmmmpmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts4 bittt_node_rpmpmmpmmmpmStage0SignData5 = some bittt_node_rpmpmmpmmmpmStage0Facts5 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpmStage0SignData6 : List SignStep := (bittt_node_rpmpmmpmmmpmStage0.signs.drop 40).take 3
def bittt_node_rpmpmmpmmmpmStage0Facts6 : List SFact := bittt_node_rpmpmmpmmmpmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmpmStage0Facts5
theorem bittt_node_rpmpmmpmmmpmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts5 bittt_node_rpmpmmpmmmpmStage0SignData6 = some bittt_node_rpmpmmpmmmpmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts0 bittt_node_rpmpmmpmmmpmStage0.signs = some bittt_node_rpmpmmpmmmpmStage0Facts6 := by
  let chunks := bittt_node_rpmpmmpmmmpmStage0SignData1 ++ (bittt_node_rpmpmmpmmmpmStage0SignData2 ++ (bittt_node_rpmpmmpmmmpmStage0SignData3 ++ (bittt_node_rpmpmmpmmmpmStage0SignData4 ++ (bittt_node_rpmpmmpmmmpmStage0SignData5 ++ (bittt_node_rpmpmmpmmmpmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpmmmpmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts0 steps = some bittt_node_rpmpmmpmmmpmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmmmpmStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpmmmpmStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpmmmpmStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpmmmpmStage0Signs4_checked (replaySigns_compose bittt_node_rpmpmmpmmmpmStage0Signs5_checked (bittt_node_rpmpmmpmmmpmStage0Signs6_checked))))))

theorem bittt_node_rpmpmmpmmmpmStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpmmmpmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpmmmpmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpmmmpmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpmmmpmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpmmmpmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpmmmpmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmpmmmpmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Seeds7_checked :
    (listSlice bittt_node_rpmpmmpmmmpmStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Seeds8_checked :
    (listSlice bittt_node_rpmpmmpmmmpmStage0.area.seeds (64,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Seeds_checked : bittt_node_rpmpmmpmmmpmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmmpmStage0Seeds0_checked, bittt_node_rpmpmmpmmmpmStage0Seeds1_checked, bittt_node_rpmpmmpmmmpmStage0Seeds2_checked, bittt_node_rpmpmmpmmmpmStage0Seeds3_checked, bittt_node_rpmpmmpmmmpmStage0Seeds4_checked, bittt_node_rpmpmmpmmmpmStage0Seeds5_checked, bittt_node_rpmpmmpmmmpmStage0Seeds6_checked, bittt_node_rpmpmmpmmmpmStage0Seeds7_checked, bittt_node_rpmpmmpmmmpmStage0Seeds8_checked]

def bittt_node_rpmpmmpmmmpmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (13317) 31250))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (91773) 250000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (48536628921) 250000000000))⟩,
    ⟨28, true, ((mkRat (12175432137) 50000000000))⟩,
    ⟨34, true, ((mkRat (177479692697) 200000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (31099013559) 100000000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (130797001089) 1000000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (279) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (15301314411) 100000000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (29630502337) 100000000000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨357, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (87792269721) 100000000000))⟩,
    ⟨13, false, ((mkRat (96343) 100000))⟩,
    ⟨14, false, ((mkRat (27114484891) 100000000000))⟩,
    ⟨23, false, ((mkRat (72917073693) 200000000000))⟩,
    ⟨24, false, ((mkRat (911247) 1000000))⟩,
    ⟨34, false, ((mkRat (990152273973) 1000000000000))⟩,
    ⟨37, false, ((mkRat (39608998587) 50000000000))⟩,
    ⟨38, false, ((mkRat (230665431593) 250000000000))⟩,
    ⟨47, false, ((mkRat (948954378591) 1000000000000))⟩,
    ⟨48, false, ((mkRat (163330786127) 200000000000))⟩,
    ⟨49, false, ((mkRat (105089601309) 125000000000))⟩,
    ⟨68, false, ((mkRat (58002263673) 100000000000))⟩,
    ⟨147, false, ((mkRat (563940519039) 1000000000000))⟩,
    ⟨345, false, ((mkRat (637668838251) 1000000000000))⟩,
    ⟨347, false, ((mkRat (704148449193) 1000000000000))⟩,
    ⟨348, false, ((mkRat (704152269009) 1000000000000))⟩,
    ⟨357, false, ((mkRat (319899841289) 500000000000))⟩,
    ⟨36, false, ((mkRat (804153) 1000000))⟩,
    ⟨489, false, ((mkRat (518153) 1000000))⟩,
    ⟨45, true, ((mkRat (56691) 500000))⟩,
    ⟨35, true, ((mkRat (144233) 1000000))⟩,
    ⟨45, true, ((mkRat (63093) 500000))⟩,
    ⟨59, true, ((mkRat (46701) 500000))⟩,
    ⟨89, true, ((mkRat (136027) 1000000))⟩,
    ⟨39, true, ((mkRat (6331) 40000))⟩,
    ⟨134, true, ((mkRat (304779) 1000000))⟩,
    ⟨46, true, ((mkRat (9239) 62500))⟩,
    ⟨467, true, ((mkRat (26709) 250000))⟩,
    ⟨468, true, ((mkRat (26709) 250000))⟩,
    ⟨348, true, ((mkRat (4547) 15625))⟩,
    ⟨489, true, ((mkRat (136027) 1000000))⟩,
    ⟨78, true, ((mkRat (9311) 62500))⟩,
    ⟨135, true, ((mkRat (118169) 1000000))⟩,
    ⟨157, true, ((mkRat (72293) 500000))⟩,
    ⟨136, true, ((mkRat (157771) 1000000))⟩,
    ⟨159, true, ((mkRat (4257) 40000))⟩,
    ⟨356, true, ((mkRat (14483) 125000))⟩,
    ⟨245, true, ((mkRat (62029) 500000))⟩,
    ⟨89, true, ((mkRat (175313) 1000000))⟩,
    ⟨479, true, ((mkRat (42309) 250000))⟩,
    ⟨689, true, ((mkRat (1603) 12500))⟩,
    ⟨479, true, ((mkRat (188729) 1000000))⟩,
    ⟨13, false, ((mkRat (956519) 1000000))⟩,
    ⟨36, false, ((mkRat (749329) 1000000))⟩,
    ⟨36, true, ((mkRat (353097) 1000000))⟩,
    ⟨37, true, ((mkRat (13771) 40000))⟩,
    ⟨38, true, ((mkRat (106647) 250000))⟩,
    ⟨69, true, ((mkRat (139701) 500000))⟩,
    ⟨134, true, ((mkRat (343771) 1000000))⟩,
    ⟨147, true, ((mkRat (73209) 250000))⟩,
    ⟨345, true, ((mkRat (37733) 125000))⟩,
    ⟨347, true, ((mkRat (374729) 1000000))⟩,
    ⟨348, true, ((mkRat (322027) 1000000))⟩,
    ⟨368, true, ((mkRat (982) 3125))⟩,
    ⟨458, true, ((mkRat (73209) 250000))⟩,
    ⟨356, true, ((mkRat (127413) 1000000))⟩,
    ⟨457, true, ((mkRat (175179) 500000))⟩,
    ⟨359, true, ((mkRat (50943) 500000))⟩,
    ⟨26, false, ((mkRat (148809) 200000))⟩,
    ⟨467, true, ((mkRat (15141) 125000))⟩,
    ⟨678, true, ((mkRat (98257) 1000000))⟩,
    ⟨45, true, ((mkRat (138589) 1000000))⟩,
    ⟨145, true, ((mkRat (124123) 1000000))⟩,
    ⟨489, true, ((mkRat (190443) 1000000))⟩,
    ⟨689, true, ((mkRat (144831) 1000000))⟩,
    ⟨35, true, ((mkRat (173449) 1000000))⟩,
    ⟨59, true, ((mkRat (108783) 1000000))⟩,
    ⟨257, true, ((mkRat (152421) 1000000))⟩,
    ⟨579, true, ((mkRat (103901) 1000000))⟩,
    ⟨235, true, ((mkRat (20153) 200000))⟩,
    ⟨68, false, ((mkRat (275949) 500000))⟩,
    ⟨678, true, ((mkRat (12399) 125000))⟩,
    ⟨45, true, ((mkRat (28371) 200000))⟩,
    ⟨36, true, ((mkRat (225713) 500000))⟩,
    ⟨256, true, ((mkRat (1349) 12500))⟩,
    ⟨356, true, ((mkRat (34997) 200000))⟩,
    ⟨569, true, ((mkRat (66659) 500000))⟩,
    ⟨16, true, ((mkRat (70793) 500000))⟩,
    ⟨46, true, ((mkRat (15011) 100000))⟩,
    ⟨159, true, ((mkRat (30611) 250000))⟩,
    ⟨39, true, ((mkRat (173543) 1000000))⟩,
    ⟨49, false, ((mkRat (167293) 200000))⟩,
    ⟨36, false, ((mkRat (747043) 1000000))⟩,
    ⟨37, true, ((mkRat (359543) 1000000))⟩,
    ⟨38, true, ((mkRat (6904) 15625))⟩,
    ⟨345, true, ((mkRat (72197) 200000))⟩,
    ⟨348, true, ((mkRat (376443) 1000000))⟩,
    ⟨357, true, ((mkRat (298787) 1000000))⟩,
    ⟨368, true, ((mkRat (330831) 1000000))⟩,
    ⟨459, true, ((mkRat (159659) 500000))⟩,
    ⟨45, true, ((mkRat (5813) 40000))⟩,
    ⟨35, true, ((mkRat (35937) 200000))⟩,
    ⟨57, true, ((mkRat (52771) 500000))⟩,
    ⟨59, true, ((mkRat (110229) 1000000))⟩,
    ⟨89, true, ((mkRat (44241) 250000))⟩,
    ⟨39, true, ((mkRat (175559) 1000000))⟩,
    ⟨46, true, ((mkRat (18827) 125000))⟩,
    ⟨467, true, ((mkRat (24437) 200000))⟩,
    ⟨468, true, ((mkRat (61223) 500000))⟩,
    ⟨489, true, ((mkRat (206037) 1000000))⟩,
    ⟨568, true, ((mkRat (106537) 1000000))⟩,
    ⟨78, true, ((mkRat (156323) 1000000))⟩,
    ⟨135, true, ((mkRat (121709) 1000000))⟩,
    ⟨158, true, ((mkRat (176053) 1000000))⟩,
    ⟨136, true, ((mkRat (178113) 1000000))⟩,
    ⟨245, true, ((mkRat (259) 2000))⟩,
    ⟨89, true, ((mkRat (187567) 1000000))⟩,
    ⟨257, true, ((mkRat (15999) 100000))⟩,
    ⟨479, true, ((mkRat (197341) 1000000))⟩,
    ⟨13, false, ((mkRat (917527) 1000000))⟩,
    ⟨36, false, ((mkRat (746537) 1000000))⟩,
    ⟨38, true, ((mkRat (228063) 500000))⟩,
    ⟨68, true, ((mkRat (292537) 1000000))⟩,
    ⟨69, true, ((mkRat (336547) 1000000))⟩,
    ⟨134, true, ((mkRat (364113) 1000000))⟩,
    ⟨147, true, ((mkRat (61637) 200000))⟩,
    ⟨347, true, ((mkRat (383341) 1000000))⟩,
    ⟨348, true, ((mkRat (392037) 1000000))⟩,
    ⟨458, true, ((mkRat (321983) 1000000))⟩,
    ⟨457, true, ((mkRat (18349) 50000))⟩,
    ⟨359, true, ((mkRat (52487) 500000))⟩,
    ⟨467, true, ((mkRat (24699) 200000))⟩,
    ⟨468, true, ((mkRat (62409) 500000))⟩,
    ⟨45, true, ((mkRat (146799) 1000000))⟩,
    ⟨145, true, ((mkRat (126773) 1000000))⟩,
    ⟨568, true, ((mkRat (54891) 500000))⟩,
    ⟨689, true, ((mkRat (37271) 250000))⟩,
    ⟨35, true, ((mkRat (22881) 125000))⟩,
    ⟨59, true, ((mkRat (28187) 250000))⟩,
    ⟨345, false, ((mkRat (628937) 1000000))⟩,
    ⟨579, true, ((mkRat (52441) 500000))⟩,
    ⟨235, true, ((mkRat (101089) 1000000))⟩,
    ⟨678, true, ((mkRat (2501) 25000))⟩,
    ⟨256, true, ((mkRat (55033) 500000))⟩,
    ⟨356, true, ((mkRat (19037) 100000))⟩,
    ⟨569, true, ((mkRat (14409) 100000))⟩,
    ⟨16, true, ((mkRat (142261) 1000000))⟩,
    ⟨46, true, ((mkRat (6117) 40000))⟩,
    ⟨39, true, ((mkRat (44361) 250000))⟩,
    ⟨159, true, ((mkRat (25911) 200000))⟩,
    ⟨24, true, ((mkRat (369299) 1000000))⟩,
    ⟨26, true, ((mkRat (148033) 500000))⟩,
    ⟨36, false, ((mkRat (186057) 250000))⟩,
    ⟨37, true, ((mkRat (90861) 250000))⟩,
    ⟨38, true, ((mkRat (458011) 1000000))⟩,
    ⟨68, false, ((mkRat (538911) 1000000))⟩,
    ⟨68, true, ((mkRat (147891) 500000))⟩,
    ⟨345, true, ((mkRat (37637) 100000))⟩,
    ⟨357, true, ((mkRat (37857) 125000))⟩,
    ⟨368, true, ((mkRat (83771) 250000))⟩,
    ⟨459, true, ((mkRat (33009) 100000))⟩,
    ⟨25, true, ((mkRat (46557) 500000))⟩,
    ⟨45, true, ((mkRat (148503) 1000000))⟩,
    ⟨35, true, ((mkRat (92171) 500000))⟩,
    ⟨57, true, ((mkRat (53729) 500000))⟩,
    ⟨59, true, ((mkRat (5657) 50000))⟩,
    ⟨39, true, ((mkRat (177693) 1000000))⟩,
    ⟨46, true, ((mkRat (153177) 1000000))⟩,
    ⟨467, true, ((mkRat (62243) 500000))⟩,
    ⟨468, true, ((mkRat (15729) 125000))⟩,
    ⟨489, true, ((mkRat (42467) 200000))⟩,
    ⟨568, true, ((mkRat (29383) 250000))⟩,
    ⟨78, true, ((mkRat (79113) 500000))⟩,
    ⟨135, true, ((mkRat (61099) 500000))⟩,
    ⟨158, true, ((mkRat (181111) 1000000))⟩,
    ⟨136, true, ((mkRat (180053) 1000000))⟩,
    ⟨245, true, ((mkRat (17143) 125000))⟩,
    ⟨89, true, ((mkRat (94939) 500000))⟩,
    ⟨257, true, ((mkRat (164031) 1000000))⟩,
    ⟨479, true, ((mkRat (198913) 1000000))⟩,
    ⟨13, false, ((mkRat (179437) 200000))⟩,
    ⟨26, true, ((mkRat (14809) 50000))⟩,
    ⟨36, false, ((mkRat (92997) 125000))⟩,
    ⟨38, true, ((mkRat (462781) 1000000))⟩,
    ⟨36, true, ((mkRat (7308) 15625))⟩,
    ⟨68, true, ((mkRat (75883) 250000))⟩,
    ⟨69, true, ((mkRat (35023) 100000))⟩,
    ⟨134, true, ((mkRat (366053) 1000000))⟩,
    ⟨147, true, ((mkRat (155243) 500000))⟩,
    ⟨347, true, ((mkRat (384913) 1000000))⟩,
    ⟨348, true, ((mkRat (79667) 200000))⟩,
    ⟨458, true, ((mkRat (84091) 250000))⟩,
    ⟨24, false, ((mkRat (179437) 200000))⟩,
    ⟨457, true, ((mkRat (92609) 250000))⟩,
    ⟨359, true, ((mkRat (52973) 500000))⟩,
    ⟨467, true, ((mkRat (12473) 100000))⟩,
    ⟨468, true, ((mkRat (63403) 500000))⟩,
    ⟨45, true, ((mkRat (74441) 500000))⟩,
    ⟨145, true, ((mkRat (31783) 250000))⟩,
    ⟨568, true, ((mkRat (23911) 200000))⟩,
    ⟨689, true, ((mkRat (151523) 1000000))⟩,
    ⟨35, true, ((mkRat (11589) 62500))⟩,
    ⟨59, true, ((mkRat (7103) 62500))⟩,
    ⟨345, false, ((mkRat (624263) 1000000))⟩,
    ⟨579, true, ((mkRat (105061) 1000000))⟩,
    ⟨68, false, ((mkRat (536671) 1000000))⟩,
    ⟨235, true, ((mkRat (101153) 1000000))⟩,
    ⟨678, true, ((mkRat (100251) 1000000))⟩,
    ⟨25, true, ((mkRat (46761) 500000))⟩,
    ⟨256, true, ((mkRat (111993) 1000000))⟩,
    ⟨356, true, ((mkRat (96953) 500000))⟩,
    ⟨569, true, ((mkRat (36897) 250000))⟩,
    ⟨16, true, ((mkRat (14263) 100000))⟩,
    ⟨46, true, ((mkRat (7719) 50000))⟩,
    ⟨39, true, ((mkRat (178323) 1000000))⟩,
    ⟨159, true, ((mkRat (13063) 100000))⟩,
    ⟨24, true, ((mkRat (94887) 250000))⟩,
    ⟨26, true, ((mkRat (59703) 200000))⟩,
    ⟨36, false, ((mkRat (742773) 1000000))⟩,
    ⟨37, true, ((mkRat (364323) 1000000))⟩,
    ⟨68, false, ((mkRat (133867) 250000))⟩,
    ⟨68, true, ((mkRat (61111) 200000))⟩,
    ⟨345, true, ((mkRat (189953) 500000))⟩,
    ⟨357, true, ((mkRat (304007) 1000000))⟩,
    ⟨368, true, ((mkRat (337523) 1000000))⟩,
    ⟨459, true, ((mkRat (83397) 250000))⟩,
    ⟨25, true, ((mkRat (47069) 500000))⟩,
    ⟨45, true, ((mkRat (149647) 1000000))⟩,
    ⟨35, true, ((mkRat (92929) 500000))⟩,
    ⟨57, true, ((mkRat (54013) 500000))⟩,
    ⟨59, true, ((mkRat (56913) 500000))⟩,
    ⟨46, true, ((mkRat (77247) 500000))⟩,
    ⟨467, true, ((mkRat (62621) 500000))⟩,
    ⟨468, true, ((mkRat (15917) 125000))⟩,
    ⟨489, true, ((mkRat (42697) 200000))⟩,
    ⟨568, true, ((mkRat (122027) 1000000))⟩,
    ⟨78, true, ((mkRat (158641) 1000000))⟩,
    ⟨135, true, ((mkRat (124287) 1000000))⟩,
    ⟨158, true, ((mkRat (91973) 500000))⟩,
    ⟨136, true, ((mkRat (7221) 40000))⟩,
    ⟨245, true, ((mkRat (140879) 1000000))⟩,
    ⟨89, true, ((mkRat (47691) 250000))⟩,
    ⟨257, true, ((mkRat (168019) 1000000))⟩,
    ⟨479, true, ((mkRat (199547) 1000000))⟩,
    ⟨13, false, ((mkRat (179049) 200000))⟩,
    ⟨26, true, ((mkRat (299131) 1000000))⟩,
    ⟨36, false, ((mkRat (742659) 1000000))⟩,
    ⟨38, true, ((mkRat (469079) 1000000))⟩,
    ⟨36, true, ((mkRat (118191) 250000))⟩,
    ⟨68, true, ((mkRat (308027) 1000000))⟩,
    ⟨69, true, ((mkRat (177207) 500000))⟩,
    ⟨134, true, ((mkRat (14661) 40000))⟩,
    ⟨147, true, ((mkRat (155621) 500000))⟩,
    ⟨347, true, ((mkRat (385547) 1000000))⟩,
    ⟨348, true, ((mkRat (79897) 200000))⟩,
    ⟨458, true, ((mkRat (342363) 1000000))⟩,
    ⟨24, false, ((mkRat (179049) 200000))⟩,
    ⟨457, true, ((mkRat (372099) 1000000))⟩,
    ⟨359, true, ((mkRat (53213) 500000))⟩,
    ⟨467, true, ((mkRat (125341) 1000000))⟩,
    ⟨468, true, ((mkRat (25503) 200000))⟩,
    ⟨45, true, ((mkRat (37447) 250000))⟩,
    ⟨145, true, ((mkRat (31813) 250000))⟩,
    ⟨568, true, ((mkRat (122691) 1000000))⟩,
    ⟨689, true, ((mkRat (76249) 500000))⟩,
    ⟨35, true, ((mkRat (187093) 1000000))⟩,
    ⟨59, true, ((mkRat (114021) 1000000))⟩,
    ⟨345, false, ((mkRat (38907) 62500))⟩,
    ⟨579, true, ((mkRat (105133) 1000000))⟩,
    ⟨68, false, ((mkRat (106929) 200000))⟩,
    ⟨235, true, ((mkRat (5059) 50000))⟩,
    ⟨678, true, ((mkRat (50149) 500000))⟩,
    ⟨25, true, ((mkRat (9439) 100000))⟩,
    ⟨256, true, ((mkRat (113267) 1000000))⟩,
    ⟨356, true, ((mkRat (196079) 1000000))⟩,
    ⟨569, true, ((mkRat (74237) 500000))⟩,
    ⟨16, true, ((mkRat (142769) 1000000))⟩,
    ⟨46, true, ((mkRat (3099) 20000))⟩,
    ⟨39, true, ((mkRat (35831) 200000))⟩,
    ⟨159, true, ((mkRat (132557) 1000000))⟩,
    ⟨24, true, ((mkRat (385057) 1000000))⟩,
    ⟨26, true, ((mkRat (300657) 1000000))⟩,
    ⟨36, false, ((mkRat (742203) 1000000))⟩,
    ⟨37, true, ((mkRat (73031) 200000))⟩,
    ⟨68, false, ((mkRat (534189) 1000000))⟩,
    ⟨68, true, ((mkRat (308691) 1000000))⟩,
    ⟨345, true, ((mkRat (382079) 1000000))⟩,
    ⟨357, true, ((mkRat (304559) 1000000))⟩,
    ⟨368, true, ((mkRat (169249) 500000))⟩,
    ⟨459, true, ((mkRat (167237) 500000))⟩,
    ⟨28, true, ((mkRat (123801) 500000))⟩,
    ⟨25, true, ((mkRat (95449) 1000000))⟩,
    ⟨45, true, ((mkRat (37563) 250000))⟩,
    ⟨35, true, ((mkRat (187359) 1000000))⟩,
    ⟨57, true, ((mkRat (108219) 1000000))⟩,
    ⟨59, true, ((mkRat (114129) 1000000))⟩,
    ⟨46, true, ((mkRat (155019) 1000000))⟩,
    ⟨467, true, ((mkRat (25109) 200000))⟩,
    ⟨468, true, ((mkRat (127727) 1000000))⟩,
    ⟨489, true, ((mkRat (53487) 250000))⟩,
    ⟨568, true, ((mkRat (61983) 500000))⟩,
    ⟨78, true, ((mkRat (397) 2500))⟩,
    ⟨135, true, ((mkRat (124647) 1000000))⟩,
    ⟨158, true, ((mkRat (185171) 1000000))⟩,
    ⟨136, true, ((mkRat (90379) 500000))⟩,
    ⟨245, true, ((mkRat (141773) 1000000))⟩,
    ⟨89, true, ((mkRat (190937) 1000000))⟩,
    ⟨257, true, ((mkRat (170111) 1000000))⟩,
    ⟨479, true, ((mkRat (199663) 1000000))⟩,
    ⟨13, false, ((mkRat (894773) 1000000))⟩,
    ⟨26, true, ((mkRat (75429) 250000))⟩,
    ⟨36, false, ((mkRat (371067) 500000))⟩,
    ⟨38, true, ((mkRat (470229) 1000000))⟩,
    ⟨36, true, ((mkRat (238219) 500000))⟩,
    ⟨68, true, ((mkRat (154983) 500000))⟩,
    ⟨69, true, ((mkRat (355603) 1000000))⟩,
    ⟨134, true, ((mkRat (183379) 500000))⟩,
    ⟨147, true, ((mkRat (62309) 200000))⟩,
    ⟨347, true, ((mkRat (385663) 1000000))⟩,
    ⟨348, true, ((mkRat (99987) 250000))⟩,
    ⟨458, true, ((mkRat (344693) 1000000))⟩,
    ⟨24, false, ((mkRat (894773) 1000000))⟩,
    ⟨457, true, ((mkRat (186263) 500000))⟩,
    ⟨359, true, ((mkRat (2133) 20000))⟩,
    ⟨467, true, ((mkRat (125563) 1000000))⟩,
    ⟨468, true, ((mkRat (639) 5000))⟩,
    ⟨45, true, ((mkRat (150339) 1000000))⟩,
    ⟨145, true, ((mkRat (25461) 200000))⟩,
    ⟨568, true, ((mkRat (62157) 500000))⟩,
    ⟨689, true, ((mkRat (38219) 250000))⟩,
    ⟨35, true, ((mkRat (187621) 1000000))⟩,
    ⟨59, true, ((mkRat (57091) 500000))⟩,
    ⟨345, false, ((mkRat (621489) 1000000))⟩,
    ⟨579, true, ((mkRat (52573) 500000))⟩,
    ⟨68, false, ((mkRat (106767) 200000))⟩,
    ⟨235, true, ((mkRat (12649) 125000))⟩,
    ⟨678, true, ((mkRat (20063) 200000))⟩,
    ⟨25, true, ((mkRat (95697) 1000000))⟩,
    ⟨256, true, ((mkRat (113759) 1000000))⟩,
    ⟨356, true, ((mkRat (196769) 1000000))⟩,
    ⟨569, true, ((mkRat (149067) 1000000))⟩,
    ⟨16, true, ((mkRat (142851) 1000000))⟩,
    ⟨46, true, ((mkRat (155287) 1000000))⟩,
    ⟨39, true, ((mkRat (89653) 500000))⟩,
    ⟨159, true, ((mkRat (132991) 1000000))⟩,
    ⟨24, true, ((mkRat (387809) 1000000))⟩,
    ⟨26, true, ((mkRat (37807) 125000))⟩,
    ⟨36, false, ((mkRat (370933) 500000))⟩,
    ⟨37, true, ((mkRat (182653) 500000))⟩,
    ⟨68, false, ((mkRat (533567) 1000000))⟩,
    ⟨68, true, ((mkRat (155157) 500000))⟩,
    ⟨345, true, ((mkRat (382769) 1000000))⟩,
    ⟨357, true, ((mkRat (76199) 250000))⟩,
    ⟨368, true, ((mkRat (84719) 250000))⟩,
    ⟨459, true, ((mkRat (335067) 1000000))⟩,
    ⟨28, true, ((mkRat (62339) 250000))⟩,
    ⟨25, true, ((mkRat (4809) 50000))⟩,
    ⟨45, true, ((mkRat (37629) 250000))⟩,
    ⟨35, true, ((mkRat (187723) 1000000))⟩,
    ⟨57, true, ((mkRat (1083) 10000))⟩,
    ⟨59, true, ((mkRat (114223) 1000000))⟩,
    ⟨46, true, ((mkRat (77657) 500000))⟩,
    ⟨467, true, ((mkRat (62839) 500000))⟩,
    ⟨468, true, ((mkRat (127919) 1000000))⟩,
    ⟨489, true, ((mkRat (214033) 1000000))⟩,
    ⟨568, true, ((mkRat (124787) 1000000))⟩,
    ⟨78, true, ((mkRat (158831) 1000000))⟩,
    ⟨135, true, ((mkRat (124753) 1000000))⟩,
    ⟨158, true, ((mkRat (92731) 500000))⟩,
    ⟨136, true, ((mkRat (22603) 125000))⟩,
    ⟨245, true, ((mkRat (71087) 500000))⟩,
    ⟨89, true, ((mkRat (191003) 1000000))⟩,
    ⟨257, true, ((mkRat (171103) 1000000))⟩,
    ⟨479, true, ((mkRat (19971) 100000))⟩,
    ⟨13, false, ((mkRat (44727) 50000))⟩,
    ⟨26, true, ((mkRat (302939) 1000000))⟩,
    ⟨36, false, ((mkRat (741839) 1000000))⟩,
    ⟨38, true, ((mkRat (117673) 250000))⟩,
    ⟨36, true, ((mkRat (119373) 250000))⟩,
    ⟨68, true, ((mkRat (310787) 1000000))⟩,
    ⟨69, true, ((mkRat (35629) 100000))⟩,
    ⟨134, true, ((mkRat (45853) 125000))⟩,
    ⟨147, true, ((mkRat (155839) 500000))⟩,
    ⟨347, true, ((mkRat (38571) 100000))⟩,
    ⟨348, true, ((mkRat (400033) 1000000))⟩,
    ⟨458, true, ((mkRat (172853) 500000))⟩,
    ⟨24, false, ((mkRat (44727) 50000))⟩,
    ⟨457, true, ((mkRat (372693) 1000000))⟩,
    ⟨359, true, ((mkRat (106717) 1000000))⟩,
    ⟨467, true, ((mkRat (25137) 200000))⟩,
    ⟨468, true, ((mkRat (31983) 250000))⟩,
    ⟨45, true, ((mkRat (3011) 20000))⟩,
    ⟨145, true, ((mkRat (127327) 1000000))⟩,
    ⟨568, true, ((mkRat (124917) 1000000))⟩,
    ⟨689, true, ((mkRat (15303) 100000))⟩,
    ⟨35, true, ((mkRat (46957) 250000))⟩,
    ⟨59, true, ((mkRat (114243) 1000000))⟩,
    ⟨345, false, ((mkRat (124223) 200000))⟩,
    ⟨579, true, ((mkRat (1643) 15625))⟩,
    ⟨68, false, ((mkRat (16669) 31250))⟩,
    ⟨235, true, ((mkRat (25299) 250000))⟩,
    ⟨678, true, ((mkRat (100319) 1000000))⟩,
    ⟨25, true, ((mkRat (24073) 250000))⟩,
    ⟨256, true, ((mkRat (113989) 1000000))⟩,
    ⟨356, true, ((mkRat (196993) 1000000))⟩,
    ⟨569, true, ((mkRat (149271) 1000000))⟩,
    ⟨16, true, ((mkRat (142881) 1000000))⟩,
    ⟨46, true, ((mkRat (38853) 250000))⟩,
    ⟨39, true, ((mkRat (22421) 125000))⟩,
    ⟨159, true, ((mkRat (133111) 1000000))⟩,
    ⟨24, true, ((mkRat (48627) 125000))⟩,
    ⟨26, true, ((mkRat (303281) 1000000))⟩,
    ⟨36, false, ((mkRat (741741) 1000000))⟩,
    ⟨37, true, ((mkRat (45671) 125000))⟩,
    ⟨68, false, ((mkRat (53331) 100000))⟩,
    ⟨68, true, ((mkRat (310917) 1000000))⟩,
    ⟨345, true, ((mkRat (382993) 1000000))⟩,
    ⟨357, true, ((mkRat (304869) 1000000))⟩,
    ⟨368, true, ((mkRat (33903) 100000))⟩,
    ⟨459, true, ((mkRat (335271) 1000000))⟩,
    ⟨28, true, ((mkRat (250111) 1000000))⟩,
    ⟨25, true, ((mkRat (96501) 1000000))⟩,
    ⟨45, true, ((mkRat (18827) 125000))⟩,
    ⟨35, true, ((mkRat (93933) 500000))⟩,
    ⟨57, true, ((mkRat (4333) 40000))⟩,
    ⟨59, true, ((mkRat (114259) 1000000))⟩,
    ⟨46, true, ((mkRat (77711) 500000))⟩,
    ⟨467, true, ((mkRat (125727) 1000000))⟩,
    ⟨468, true, ((mkRat (15997) 125000))⟩,
    ⟨489, true, ((mkRat (214067) 1000000))⟩,
    ⟨568, true, ((mkRat (125081) 1000000))⟩,
    ⟨78, true, ((mkRat (158843) 1000000))⟩,
    ⟨135, true, ((mkRat (78) 625))⟩,
    ⟨158, true, ((mkRat (185573) 1000000))⟩,
    ⟨136, true, ((mkRat (180849) 1000000))⟩,
    ⟨245, true, ((mkRat (2847) 20000))⟩,
    ⟨89, true, ((mkRat (38203) 200000))⟩,
    ⟨257, true, ((mkRat (171523) 1000000))⟩,
    ⟨479, true, ((mkRat (199719) 1000000))⟩,
    ⟨13, false, ((mkRat (447237) 500000))⟩,
    ⟨26, true, ((mkRat (30349) 100000))⟩,
    ⟨36, false, ((mkRat (741731) 1000000))⟩,
    ⟨38, true, ((mkRat (470777) 1000000))⟩,
    ⟨36, true, ((mkRat (477859) 1000000))⟩,
    ⟨68, true, ((mkRat (311081) 1000000))⟩,
    ⟨69, true, ((mkRat (35653) 100000))⟩,
    ⟨134, true, ((mkRat (366849) 1000000))⟩,
    ⟨147, true, ((mkRat (311727) 1000000))⟩,
    ⟨347, true, ((mkRat (385719) 1000000))⟩,
    ⟨348, true, ((mkRat (400067) 1000000))⟩,
    ⟨458, true, ((mkRat (346057) 1000000))⟩,
    ⟨24, false, ((mkRat (447237) 500000))⟩,
    ⟨457, true, ((mkRat (93189) 250000))⟩,
    ⟨359, true, ((mkRat (13343) 125000))⟩,
    ⟨467, true, ((mkRat (125729) 1000000))⟩,
    ⟨468, true, ((mkRat (127981) 1000000))⟩,
    ⟨45, true, ((mkRat (150629) 1000000))⟩,
    ⟨145, true, ((mkRat (25467) 200000))⟩,
    ⟨568, true, ((mkRat (62563) 500000))⟩,
    ⟨689, true, ((mkRat (76543) 500000))⟩,
    ⟨35, true, ((mkRat (187889) 1000000))⟩,
    ⟨59, true, ((mkRat (14283) 125000))⟩,
    ⟨345, false, ((mkRat (310487) 500000))⟩,
    ⟨579, true, ((mkRat (105153) 1000000))⟩,
    ⟨68, false, ((mkRat (533251) 1000000))⟩,
    ⟨235, true, ((mkRat (50599) 500000))⟩,
    ⟨678, true, ((mkRat (627) 6250))⟩,
    ⟨25, true, ((mkRat (96549) 1000000))⟩,
    ⟨256, true, ((mkRat (114087) 1000000))⟩,
    ⟨356, true, ((mkRat (98537) 500000))⟩,
    ⟨569, true, ((mkRat (29867) 200000))⟩,
    ⟨16, true, ((mkRat (142893) 1000000))⟩,
    ⟨46, true, ((mkRat (155459) 1000000))⟩,
    ⟨39, true, ((mkRat (179379) 1000000))⟩,
    ⟨159, true, ((mkRat (133161) 1000000))⟩,
    ⟨24, true, ((mkRat (48691) 125000))⟩,
    ⟨26, true, ((mkRat (75909) 250000))⟩,
    ⟨36, false, ((mkRat (370847) 500000))⟩,
    ⟨37, true, ((mkRat (365379) 1000000))⟩,
    ⟨68, false, ((mkRat (266607) 500000))⟩,
    ⟨68, true, ((mkRat (155563) 500000))⟩,
    ⟨345, true, ((mkRat (191537) 500000))⟩,
    ⟨357, true, ((mkRat (304897) 1000000))⟩,
    ⟨368, true, ((mkRat (169543) 500000))⟩,
    ⟨459, true, ((mkRat (67067) 200000))⟩,
    ⟨28, true, ((mkRat (62597) 250000))⟩,
    ⟨25, true, ((mkRat (96629) 1000000))⟩,
    ⟨45, true, ((mkRat (150651) 1000000))⟩,
    ⟨35, true, ((mkRat (93951) 500000))⟩,
    ⟨57, true, ((mkRat (54167) 500000))⟩,
    ⟨46, true, ((mkRat (155463) 1000000))⟩,
    ⟨467, true, ((mkRat (25149) 200000))⟩,
    ⟨468, true, ((mkRat (63999) 500000))⟩,
    ⟨489, true, ((mkRat (107037) 500000))⟩,
    ⟨568, true, ((mkRat (62593) 500000))⟩,
    ⟨78, true, ((mkRat (31769) 200000))⟩,
    ⟨135, true, ((mkRat (24963) 200000))⟩,
    ⟨158, true, ((mkRat (185601) 1000000))⟩,
    ⟨136, true, ((mkRat (22607) 125000))⟩,
    ⟨245, true, ((mkRat (8901) 62500))⟩,
    ⟨89, true, ((mkRat (9551) 50000))⟩,
    ⟨257, true, ((mkRat (171699) 1000000))⟩,
    ⟨479, true, ((mkRat (99861) 500000))⟩,
    ⟨13, false, ((mkRat (894449) 1000000))⟩,
    ⟨26, true, ((mkRat (75929) 250000))⟩,
    ⟨36, false, ((mkRat (74169) 100000))⟩,
    ⟨38, true, ((mkRat (470811) 1000000))⟩,
    ⟨36, true, ((mkRat (59747) 125000))⟩,
    ⟨68, true, ((mkRat (155593) 500000))⟩,
    ⟨134, true, ((mkRat (45857) 125000))⟩,
    ⟨147, true, ((mkRat (62349) 200000))⟩,
    ⟨347, true, ((mkRat (192861) 500000))⟩,
    ⟨348, true, ((mkRat (200037) 500000))⟩,
    ⟨458, true, ((mkRat (43273) 125000))⟩,
    ⟨24, false, ((mkRat (894449) 1000000))⟩,
    ⟨457, true, ((mkRat (186389) 500000))⟩,
    ⟨359, true, ((mkRat (106753) 1000000))⟩,
    ⟨468, true, ((mkRat (127999) 1000000))⟩,
    ⟨45, true, ((mkRat (30131) 200000))⟩,
    ⟨145, true, ((mkRat (63669) 500000))⟩,
    ⟨568, true, ((mkRat (62601) 500000))⟩,
    ⟨689, true, ((mkRat (30621) 200000))⟩,
    ⟨35, true, ((mkRat (18791) 100000))⟩,
    ⟨345, false, ((mkRat (9702) 15625))⟩,
    ⟨68, false, ((mkRat (66649) 125000))⟩,
    ⟨25, true, ((mkRat (96647) 1000000))⟩,
    ⟨256, true, ((mkRat (114127) 1000000))⟩,
    ⟨356, true, ((mkRat (98551) 500000))⟩,
    ⟨569, true, ((mkRat (149357) 1000000))⟩,
    ⟨16, true, ((mkRat (8931) 62500))⟩,
    ⟨46, true, ((mkRat (6219) 40000))⟩,
    ⟨39, true, ((mkRat (179383) 1000000))⟩,
    ⟨159, true, ((mkRat (16647) 125000))⟩,
    ⟨24, true, ((mkRat (194859) 500000))⟩,
    ⟨26, true, ((mkRat (151887) 500000))⟩,
    ⟨36, false, ((mkRat (370839) 500000))⟩,
    ⟨37, true, ((mkRat (365383) 1000000))⟩,
    ⟨68, false, ((mkRat (26659) 50000))⟩,
    ⟨68, true, ((mkRat (155601) 500000))⟩,
    ⟨345, true, ((mkRat (191551) 500000))⟩,
    ⟨357, true, ((mkRat (152453) 500000))⟩,
    ⟨368, true, ((mkRat (67821) 200000))⟩,
    ⟨459, true, ((mkRat (335357) 1000000))⟩,
    ⟨28, true, ((mkRat (62623) 250000))⟩,
    ⟨25, true, ((mkRat (96677) 1000000))⟩,
    ⟨45, true, ((mkRat (75331) 500000))⟩,
    ⟨35, true, ((mkRat (93957) 500000))⟩,
    ⟨57, true, ((mkRat (108337) 1000000))⟩,
    ⟨46, true, ((mkRat (38869) 250000))⟩,
    ⟨468, true, ((mkRat (32001) 250000))⟩,
    ⟨489, true, ((mkRat (53519) 250000))⟩,
    ⟨568, true, ((mkRat (125223) 1000000))⟩,
    ⟨78, true, ((mkRat (79423) 500000))⟩,
    ⟨135, true, ((mkRat (6241) 50000))⟩,
    ⟨136, true, ((mkRat (90429) 500000))⟩,
    ⟨245, true, ((mkRat (3561) 25000))⟩,
    ⟨89, true, ((mkRat (191021) 1000000))⟩,
    ⟨257, true, ((mkRat (42941) 250000))⟩,
    ⟨479, true, ((mkRat (199723) 1000000))⟩,
    ⟨13, false, ((mkRat (447221) 500000))⟩,
    ⟨26, true, ((mkRat (75951) 250000))⟩,
    ⟨36, false, ((mkRat (741677) 1000000))⟩,
    ⟨38, true, ((mkRat (235409) 500000))⟩,
    ⟨36, true, ((mkRat (7469) 15625))⟩,
    ⟨68, false, ((mkRat (266587) 500000))⟩,
    ⟨68, true, ((mkRat (311223) 1000000))⟩,
    ⟨134, true, ((mkRat (183429) 500000))⟩,
    ⟨347, true, ((mkRat (385723) 1000000))⟩,
    ⟨348, true, ((mkRat (100019) 250000))⟩,
    ⟨458, true, ((mkRat (346227) 1000000))⟩,
    ⟨24, false, ((mkRat (447221) 500000))⟩,
    ⟨359, true, ((mkRat (26689) 250000))⟩,
    ⟨467, true, ((mkRat (125751) 1000000))⟩,
    ⟨45, true, ((mkRat (18833) 125000))⟩,
    ⟨568, true, ((mkRat (31307) 250000))⟩,
    ⟨689, true, ((mkRat (19139) 125000))⟩,
    ⟨35, true, ((mkRat (187917) 1000000))⟩,
    ⟨345, false, ((mkRat (620913) 1000000))⟩,
    ⟨25, true, ((mkRat (24171) 250000))⟩,
    ⟨256, true, ((mkRat (57071) 500000))⟩,
    ⟨356, true, ((mkRat (197111) 1000000))⟩,
    ⟨569, true, ((mkRat (37341) 250000))⟩,
    ⟨16, true, ((mkRat (71449) 500000))⟩,
    ⟨46, true, ((mkRat (3887) 25000))⟩,
    ⟨39, true, ((mkRat (22423) 125000))⟩,
    ⟨24, true, ((mkRat (97447) 250000))⟩,
    ⟨26, true, ((mkRat (151913) 500000))⟩,
    ⟨36, false, ((mkRat (741673) 1000000))⟩,
    ⟨37, true, ((mkRat (45673) 125000))⟩,
    ⟨68, false, ((mkRat (53317) 100000))⟩,
    ⟨68, true, ((mkRat (77807) 250000))⟩,
    ⟨345, true, ((mkRat (383111) 1000000))⟩,
    ⟨357, true, ((mkRat (304909) 1000000))⟩,
    ⟨368, true, ((mkRat (42389) 125000))⟩,
    ⟨28, true, ((mkRat (7829) 31250))⟩,
    ⟨25, true, ((mkRat (19339) 200000))⟩,
    ⟨45, true, ((mkRat (75333) 500000))⟩,
    ⟨35, true, ((mkRat (93959) 500000))⟩,
    ⟨59, true, ((mkRat (57137) 500000))⟩,
    ⟨467, true, ((mkRat (15719) 125000))⟩,
    ⟨468, true, ((mkRat (64003) 500000))⟩,
    ⟨489, true, ((mkRat (214077) 1000000))⟩,
    ⟨568, true, ((mkRat (25047) 200000))⟩,
    ⟨135, true, ((mkRat (62411) 500000))⟩,
    ⟨136, true, ((mkRat (180859) 1000000))⟩,
    ⟨245, true, ((mkRat (142449) 1000000))⟩,
    ⟨13, false, ((mkRat (22361) 25000))⟩,
    ⟨24, true, ((mkRat (38981) 100000))⟩,
    ⟨36, true, ((mkRat (478029) 1000000))⟩,
    ⟨68, true, ((mkRat (62247) 200000))⟩,
    ⟨69, true, ((mkRat (178319) 500000))⟩,
    ⟨134, true, ((mkRat (366859) 1000000))⟩,
    ⟨147, true, ((mkRat (38969) 125000))⟩,
    ⟨348, true, ((mkRat (400077) 1000000))⟩,
    ⟨458, true, ((mkRat (346241) 1000000))⟩,
    ⟨24, false, ((mkRat (22361) 25000))⟩,
    ⟨345, false, ((mkRat (620909) 1000000))⟩,
    ⟨67, false, ((mkRat (162443) 250000))⟩,
    ⟨356, true, ((mkRat (39423) 200000))⟩,
    ⟨367, false, ((mkRat (589043) 1000000))⟩]
theorem bittt_node_rpmpmmpmmmpmStage0Records_eq : bittt_node_rpmpmmpmmmpmStage0Records = bittt_node_rpmpmmpmmmpmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmmmpmStage0Area0_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area1_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area2_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area3_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area4_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area5_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area6_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area7_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area8_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area9_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area10_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area11_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area12_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area13_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area14_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area15_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area16_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area17_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area18_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area19_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area20_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area21_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area22_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area23_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area24_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area25_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area26_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area27_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area28_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area29_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area30_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area31_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area32_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area33_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area34_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area35_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area36_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area37_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area38_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area39_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area40_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area41_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area42_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (504,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area43_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (516,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area44_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (528,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area45_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (540,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area46_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (552,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area47_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (564,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area48_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (576,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area49_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records (588,5) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Area_checked :
    bittt_node_rpmpmmpmmmpmStage0.area.check .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmmmpmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 12), (576, 12), (588, 5)] bittt_node_rpmpmmpmmmpmStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpmmmpmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmmpmStage0Area0_checked, bittt_node_rpmpmmpmmmpmStage0Area1_checked, bittt_node_rpmpmmpmmmpmStage0Area2_checked, bittt_node_rpmpmmpmmmpmStage0Area3_checked, bittt_node_rpmpmmpmmmpmStage0Area4_checked, bittt_node_rpmpmmpmmmpmStage0Area5_checked, bittt_node_rpmpmmpmmmpmStage0Area6_checked, bittt_node_rpmpmmpmmmpmStage0Area7_checked, bittt_node_rpmpmmpmmmpmStage0Area8_checked, bittt_node_rpmpmmpmmmpmStage0Area9_checked, bittt_node_rpmpmmpmmmpmStage0Area10_checked, bittt_node_rpmpmmpmmmpmStage0Area11_checked, bittt_node_rpmpmmpmmmpmStage0Area12_checked, bittt_node_rpmpmmpmmmpmStage0Area13_checked, bittt_node_rpmpmmpmmmpmStage0Area14_checked, bittt_node_rpmpmmpmmmpmStage0Area15_checked, bittt_node_rpmpmmpmmmpmStage0Area16_checked, bittt_node_rpmpmmpmmmpmStage0Area17_checked, bittt_node_rpmpmmpmmmpmStage0Area18_checked, bittt_node_rpmpmmpmmmpmStage0Area19_checked, bittt_node_rpmpmmpmmmpmStage0Area20_checked, bittt_node_rpmpmmpmmmpmStage0Area21_checked, bittt_node_rpmpmmpmmmpmStage0Area22_checked, bittt_node_rpmpmmpmmmpmStage0Area23_checked, bittt_node_rpmpmmpmmmpmStage0Area24_checked, bittt_node_rpmpmmpmmmpmStage0Area25_checked, bittt_node_rpmpmmpmmmpmStage0Area26_checked, bittt_node_rpmpmmpmmmpmStage0Area27_checked, bittt_node_rpmpmmpmmmpmStage0Area28_checked, bittt_node_rpmpmmpmmmpmStage0Area29_checked, bittt_node_rpmpmmpmmmpmStage0Area30_checked, bittt_node_rpmpmmpmmmpmStage0Area31_checked, bittt_node_rpmpmmpmmmpmStage0Area32_checked, bittt_node_rpmpmmpmmmpmStage0Area33_checked, bittt_node_rpmpmmpmmmpmStage0Area34_checked, bittt_node_rpmpmmpmmmpmStage0Area35_checked, bittt_node_rpmpmmpmmmpmStage0Area36_checked, bittt_node_rpmpmmpmmmpmStage0Area37_checked, bittt_node_rpmpmmpmmmpmStage0Area38_checked, bittt_node_rpmpmmpmmmpmStage0Area39_checked, bittt_node_rpmpmmpmmmpmStage0Area40_checked, bittt_node_rpmpmmpmmmpmStage0Area41_checked, bittt_node_rpmpmmpmmmpmStage0Area42_checked, bittt_node_rpmpmmpmmmpmStage0Area43_checked, bittt_node_rpmpmmpmmmpmStage0Area44_checked, bittt_node_rpmpmmpmmmpmStage0Area45_checked, bittt_node_rpmpmmpmmmpmStage0Area46_checked, bittt_node_rpmpmmpmmmpmStage0Area47_checked, bittt_node_rpmpmmpmmmpmStage0Area48_checked, bittt_node_rpmpmmpmmmpmStage0Area49_checked]

theorem bittt_node_rpmpmmpmmmpmStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpmmmpmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpmmmpmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmpmmmpmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Factors3_checked :
    (listSlice bittt_node_rpmpmmpmmmpmStage0.coordinate.factors (24,2)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Factors_checked : bittt_node_rpmpmmpmmmpmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmmpmStage0Factors0_checked, bittt_node_rpmpmmpmmmpmStage0Factors1_checked, bittt_node_rpmpmmpmmmpmStage0Factors2_checked, bittt_node_rpmpmmpmmmpmStage0Factors3_checked]

def bittt_node_rpmpmmpmmmpmStage0CutData1 : List Cut := (bittt_node_rpmpmmpmmmpmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpmmmpmStage0CutBox1 : Box := [((mkRat (13317) 31250), (mkRat (22361) 25000)), ((mkRat (38981) 100000), (mkRat (22361) 25000)), ((mkRat (102057) 1000000), (mkRat (80019) 200000)), ((mkRat (96517) 1000000), (mkRat (14071) 50000)), ((mkRat (89541) 500000), (mkRat (463) 800)), ((mkRat (30061) 125000), (mkRat (599683) 1000000)), ((mkRat (118339) 500000), (mkRat (22447) 40000)), ((mkRat (15471) 31250), (mkRat (10461) 12500)), ((mkRat (43723) 50000), 1), ((mkRat (528877) 1000000), (mkRat (440701) 500000)), ((mkRat (189497) 250000), (mkRat (440339) 500000)), ((mkRat (132669) 200000), 1), ((mkRat (22687) 31250), (mkRat (872701) 1000000)), ((mkRat (41423) 125000), (mkRat (1741) 2500))]
theorem bittt_node_rpmpmmpmmmpmStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0CutData1 = some bittt_node_rpmpmmpmmmpmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpmStage0CutData2 : List Cut := (bittt_node_rpmpmmpmmmpmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpmmmpmStage0CutBox2 : Box := [((mkRat (13317) 31250), (mkRat (210283) 250000)), ((mkRat (38981) 100000), (mkRat (22361) 25000)), ((mkRat (102057) 1000000), (mkRat (80019) 200000)), ((mkRat (4159) 40000), (mkRat (14071) 50000)), ((mkRat (89541) 500000), (mkRat (463) 800)), ((mkRat (30061) 125000), (mkRat (599683) 1000000)), ((mkRat (118339) 500000), (mkRat (22447) 40000)), ((mkRat (15471) 31250), (mkRat (10461) 12500)), ((mkRat (43723) 50000), 1), ((mkRat (532539) 1000000), (mkRat (440701) 500000)), ((mkRat (94753) 125000), (mkRat (440339) 500000)), ((mkRat (83517) 125000), 1), ((mkRat (22687) 31250), (mkRat (872701) 1000000)), ((mkRat (41423) 125000), (mkRat (1741) 2500))]
theorem bittt_node_rpmpmmpmmmpmStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpmStage0CutBox1 bittt_node_rpmpmmpmmmpmStage0CutData2 = some bittt_node_rpmpmmpmmmpmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpmStage0CutData3 : List Cut := (bittt_node_rpmpmmpmmmpmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpmmmpmStage0CutBox3 : Box := [((mkRat (53837) 125000), (mkRat (749229) 1000000)), ((mkRat (22327) 50000), (mkRat (22361) 25000)), ((mkRat (102057) 1000000), (mkRat (80019) 200000)), ((mkRat (4159) 40000), (mkRat (14071) 50000)), ((mkRat (89541) 500000), (mkRat (96643) 200000)), ((mkRat (30061) 125000), (mkRat (599683) 1000000)), ((mkRat (118339) 500000), (mkRat (22447) 40000)), ((mkRat (15471) 31250), (mkRat (10461) 12500)), ((mkRat (43723) 50000), 1), ((mkRat (532539) 1000000), (mkRat (110033) 125000)), ((mkRat (94753) 125000), (mkRat (440339) 500000)), ((mkRat (83517) 125000), 1), ((mkRat (22687) 31250), (mkRat (872701) 1000000)), ((mkRat (41423) 125000), (mkRat (1741) 2500))]
theorem bittt_node_rpmpmmpmmmpmStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpmStage0CutBox2 bittt_node_rpmpmmpmmmpmStage0CutData3 = some bittt_node_rpmpmmpmmmpmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpmStage0CutData4 : List Cut := (bittt_node_rpmpmmpmmmpmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpmmmpmStage0CutBox4 : Box := [((mkRat (53837) 125000), (mkRat (749229) 1000000)), ((mkRat (22327) 50000), (mkRat (22361) 25000)), ((mkRat (102057) 1000000), (mkRat (80019) 200000)), ((mkRat (4159) 40000), (mkRat (14071) 50000)), ((mkRat (89541) 500000), (mkRat (96643) 200000)), ((mkRat (30061) 125000), (mkRat (247623) 500000)), ((mkRat (118339) 500000), (mkRat (22447) 40000)), ((mkRat (15471) 31250), (mkRat (417597) 500000)), ((mkRat (218679) 250000), 1), ((mkRat (532539) 1000000), (mkRat (110033) 125000)), ((mkRat (94753) 125000), (mkRat (440339) 500000)), ((mkRat (83517) 125000), 1), ((mkRat (22687) 31250), (mkRat (872701) 1000000)), ((mkRat (16671) 50000), (mkRat (346991) 500000))]
theorem bittt_node_rpmpmmpmmmpmStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpmStage0CutBox3 bittt_node_rpmpmmpmmmpmStage0CutData4 = some bittt_node_rpmpmmpmmmpmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpmStage0CutData5 : List Cut := (bittt_node_rpmpmmpmmmpmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpmmmpmStage0CutBox5 : Box := [((mkRat (53837) 125000), (mkRat (749229) 1000000)), ((mkRat (22327) 50000), (mkRat (22361) 25000)), ((mkRat (102057) 1000000), (mkRat (80019) 200000)), ((mkRat (4159) 40000), (mkRat (14071) 50000)), ((mkRat (179501) 1000000), (mkRat (96643) 200000)), ((mkRat (12089) 50000), (mkRat (247623) 500000)), ((mkRat (24281) 100000), (mkRat (22447) 40000)), ((mkRat (68553) 125000), (mkRat (417597) 500000)), ((mkRat (218679) 250000), 1), ((mkRat (532539) 1000000), (mkRat (110033) 125000)), ((mkRat (94753) 125000), (mkRat (440339) 500000)), ((mkRat (83517) 125000), 1), ((mkRat (22687) 31250), (mkRat (87187) 100000)), ((mkRat (16671) 50000), (mkRat (346991) 500000))]
theorem bittt_node_rpmpmmpmmmpmStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpmStage0CutBox4 bittt_node_rpmpmmpmmmpmStage0CutData5 = some bittt_node_rpmpmmpmmmpmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpmStage0CutData6 : List Cut := (bittt_node_rpmpmmpmmmpmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpmmmpmStage0CutBox6 : Box := [((mkRat (22327) 50000), (mkRat (749229) 1000000)), ((mkRat (22327) 50000), (mkRat (749229) 1000000)), ((mkRat (102057) 1000000), (mkRat (197551) 500000)), ((mkRat (4159) 40000), (mkRat (14071) 50000)), ((mkRat (179501) 1000000), (mkRat (96643) 200000)), ((mkRat (12089) 50000), (mkRat (247623) 500000)), ((mkRat (24281) 100000), (mkRat (533201) 1000000)), ((mkRat (68553) 125000), (mkRat (417597) 500000)), ((mkRat (218679) 250000), 1), ((mkRat (532539) 1000000), (mkRat (110033) 125000)), ((mkRat (94753) 125000), (mkRat (440339) 500000)), ((mkRat (83517) 125000), 1), ((mkRat (728667) 1000000), (mkRat (87187) 100000)), ((mkRat (16671) 50000), (mkRat (346991) 500000))]
theorem bittt_node_rpmpmmpmmmpmStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpmStage0CutBox5 bittt_node_rpmpmmpmmmpmStage0CutData6 = some bittt_node_rpmpmmpmmmpmStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpmStage0CutData7 : List Cut := (bittt_node_rpmpmmpmmmpmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpmmmpmStage0CutBox7 : Box := [((mkRat (22327) 50000), (mkRat (749229) 1000000)), ((mkRat (22327) 50000), (mkRat (749229) 1000000)), ((mkRat (124127) 1000000), (mkRat (197551) 500000)), ((mkRat (124127) 1000000), (mkRat (139701) 500000)), ((mkRat (179501) 1000000), (mkRat (96643) 200000)), ((mkRat (12089) 50000), (mkRat (247623) 500000)), ((mkRat (24281) 100000), (mkRat (533201) 1000000)), ((mkRat (68553) 125000), (mkRat (417597) 500000)), ((mkRat (218679) 250000), 1), ((mkRat (532539) 1000000), (mkRat (110033) 125000)), ((mkRat (763469) 1000000), (mkRat (877007) 1000000)), ((mkRat (83517) 125000), 1), ((mkRat (728667) 1000000), (mkRat (87187) 100000)), ((mkRat (16671) 50000), (mkRat (346991) 500000))]
theorem bittt_node_rpmpmmpmmmpmStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpmStage0CutBox6 bittt_node_rpmpmmpmmmpmStage0CutData7 = some bittt_node_rpmpmmpmmmpmStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpmStage0CutData8 : List Cut := (bittt_node_rpmpmmpmmmpmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpmmmpmStage0CutBox8 : Box := [((mkRat (60149) 125000), (mkRat (29449) 40000)), ((mkRat (22327) 50000), (mkRat (749229) 1000000)), ((mkRat (124127) 1000000), (mkRat (197551) 500000)), ((mkRat (124127) 1000000), (mkRat (139701) 500000)), ((mkRat (179501) 1000000), (mkRat (96643) 200000)), ((mkRat (12089) 50000), (mkRat (247623) 500000)), ((mkRat (24281) 100000), (mkRat (533201) 1000000)), ((mkRat (68553) 125000), (mkRat (417597) 500000)), ((mkRat (218679) 250000), 1), ((mkRat (564513) 1000000), (mkRat (35059) 40000)), ((mkRat (763469) 1000000), (mkRat (877007) 1000000)), ((mkRat (140779) 200000), 1), ((mkRat (728667) 1000000), (mkRat (87187) 100000)), ((mkRat (16671) 50000), (mkRat (346991) 500000))]
theorem bittt_node_rpmpmmpmmmpmStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpmStage0CutBox7 bittt_node_rpmpmmpmmmpmStage0CutData8 = some bittt_node_rpmpmmpmmmpmStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpmStage0CutData9 : List Cut := (bittt_node_rpmpmmpmmmpmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpmmmpmStage0CutBox9 : Box := [((mkRat (60149) 125000), (mkRat (29449) 40000)), ((mkRat (91073) 200000), (mkRat (749229) 1000000)), ((mkRat (124127) 1000000), (mkRat (197551) 500000)), ((mkRat (124127) 1000000), (mkRat (139701) 500000)), ((mkRat (179501) 1000000), (mkRat (376859) 1000000)), ((mkRat (12089) 50000), (mkRat (6808) 15625)), ((mkRat (24281) 100000), (mkRat (533201) 1000000)), ((mkRat (68553) 125000), (mkRat (829979) 1000000)), ((mkRat (3521) 4000), 1), ((mkRat (564513) 1000000), (mkRat (35059) 40000)), ((mkRat (763469) 1000000), (mkRat (877007) 1000000)), ((mkRat (140779) 200000), 1), ((mkRat (728667) 1000000), (mkRat (87187) 100000)), ((mkRat (16671) 50000), (mkRat (346991) 500000))]
theorem bittt_node_rpmpmmpmmmpmStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpmStage0CutBox8 bittt_node_rpmpmmpmmmpmStage0CutData9 = some bittt_node_rpmpmmpmmmpmStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpmStage0CutData10 : List Cut := (bittt_node_rpmpmmpmmmpmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpmmmpmStage0CutBox10 : Box := [((mkRat (60149) 125000), (mkRat (29449) 40000)), ((mkRat (91073) 200000), (mkRat (749229) 1000000)), ((mkRat (124127) 1000000), (mkRat (197551) 500000)), ((mkRat (124127) 1000000), (mkRat (139701) 500000)), ((mkRat (182783) 1000000), (mkRat (376859) 1000000)), ((mkRat (12089) 50000), (mkRat (6808) 15625)), ((mkRat (51987) 200000), (mkRat (533201) 1000000)), ((mkRat (68553) 125000), (mkRat (829979) 1000000)), ((mkRat (3521) 4000), 1), ((mkRat (564513) 1000000), (mkRat (35059) 40000)), ((mkRat (763469) 1000000), (mkRat (877007) 1000000)), ((mkRat (140779) 200000), 1), ((mkRat (728667) 1000000), (mkRat (430459) 500000)), ((mkRat (89609) 250000), (mkRat (343357) 500000))]
theorem bittt_node_rpmpmmpmmmpmStage0Cut10_checked : fastRefineBox (bittt_node_rpmpmmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpmStage0CutBox9 bittt_node_rpmpmmpmmmpmStage0CutData10 = some bittt_node_rpmpmmpmmmpmStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpmStage0CutData11 : List Cut := (bittt_node_rpmpmmpmmmpmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpmmmpmStage0CutBox11 : Box := [((mkRat (60149) 125000), (mkRat (29449) 40000)), ((mkRat (91073) 200000), (mkRat (29449) 40000)), ((mkRat (124127) 1000000), (mkRat (76237) 200000)), ((mkRat (124127) 1000000), (mkRat (139701) 500000)), ((mkRat (182783) 1000000), (mkRat (376859) 1000000)), ((mkRat (126373) 500000), (mkRat (6808) 15625)), ((mkRat (51987) 200000), (mkRat (533201) 1000000)), ((mkRat (11917) 20000), (mkRat (829979) 1000000)), ((mkRat (3521) 4000), 1), ((mkRat (564513) 1000000), (mkRat (35059) 40000)), ((mkRat (763469) 1000000), (mkRat (877007) 1000000)), ((mkRat (140779) 200000), 1), ((mkRat (738491) 1000000), (mkRat (430459) 500000)), ((mkRat (89609) 250000), (mkRat (343357) 500000))]
theorem bittt_node_rpmpmmpmmmpmStage0Cut11_checked : fastRefineBox (bittt_node_rpmpmmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpmStage0CutBox10 bittt_node_rpmpmmpmmmpmStage0CutData11 = some bittt_node_rpmpmmpmmmpmStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpmStage0CutData12 : List Cut := (bittt_node_rpmpmmpmmmpmStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpmmmpmStage0CutBox12 : Box := [((mkRat (60149) 125000), (mkRat (29449) 40000)), ((mkRat (91073) 200000), (mkRat (29449) 40000)), ((mkRat (1579) 12500), (mkRat (76237) 200000)), ((mkRat (1579) 12500), (mkRat (32499) 125000)), ((mkRat (182783) 1000000), (mkRat (376859) 1000000)), ((mkRat (126373) 500000), (mkRat (6808) 15625)), ((mkRat (51987) 200000), (mkRat (533201) 1000000)), ((mkRat (11917) 20000), (mkRat (829979) 1000000)), ((mkRat (3521) 4000), 1), ((mkRat (564513) 1000000), (mkRat (35059) 40000)), ((mkRat (195343) 250000), (mkRat (438013) 500000)), ((mkRat (140779) 200000), 1), ((mkRat (738491) 1000000), (mkRat (430459) 500000)), ((mkRat (89609) 250000), (mkRat (343357) 500000))]
theorem bittt_node_rpmpmmpmmmpmStage0Cut12_checked : fastRefineBox (bittt_node_rpmpmmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpmStage0CutBox11 bittt_node_rpmpmmpmmmpmStage0CutData12 = some bittt_node_rpmpmmpmmmpmStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpmStage0CutData13 : List Cut := (bittt_node_rpmpmmpmmmpmStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmpmmmpmStage0CutBox13 : Box := [((mkRat (252129) 500000), (mkRat (365281) 500000)), ((mkRat (91073) 200000), (mkRat (29449) 40000)), ((mkRat (1579) 12500), (mkRat (76237) 200000)), ((mkRat (1579) 12500), (mkRat (32499) 125000)), ((mkRat (182783) 1000000), (mkRat (376859) 1000000)), ((mkRat (126373) 500000), (mkRat (6808) 15625)), ((mkRat (51987) 200000), (mkRat (533201) 1000000)), ((mkRat (11917) 20000), (mkRat (829979) 1000000)), ((mkRat (3521) 4000), 1), ((mkRat (141953) 250000), (mkRat (54747) 62500)), ((mkRat (195343) 250000), (mkRat (438013) 500000)), ((mkRat (141643) 200000), 1), ((mkRat (738491) 1000000), (mkRat (430459) 500000)), ((mkRat (89609) 250000), (mkRat (343357) 500000))]
theorem bittt_node_rpmpmmpmmmpmStage0Cut13_checked : fastRefineBox (bittt_node_rpmpmmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpmStage0CutBox12 bittt_node_rpmpmmpmmmpmStage0CutData13 = some bittt_node_rpmpmmpmmmpmStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpmStage0CutData14 : List Cut := (bittt_node_rpmpmmpmmmpmStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmpmmmpmStage0CutBox14 : Box := [((mkRat (252129) 500000), (mkRat (365281) 500000)), ((mkRat (474103) 1000000), (mkRat (29449) 40000)), ((mkRat (1579) 12500), (mkRat (76237) 200000)), ((mkRat (1579) 12500), (mkRat (32499) 125000)), ((mkRat (182783) 1000000), (mkRat (354221) 1000000)), ((mkRat (126373) 500000), (mkRat (84573) 200000)), ((mkRat (51987) 200000), (mkRat (533201) 1000000)), ((mkRat (11917) 20000), (mkRat (829259) 1000000)), ((mkRat (897443) 1000000), 1), ((mkRat (141953) 250000), (mkRat (54747) 62500)), ((mkRat (195343) 250000), (mkRat (438013) 500000)), ((mkRat (141643) 200000), 1), ((mkRat (738491) 1000000), (mkRat (430459) 500000)), ((mkRat (89609) 250000), (mkRat (343357) 500000))]
theorem bittt_node_rpmpmmpmmmpmStage0Cut14_checked : fastRefineBox (bittt_node_rpmpmmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpmStage0CutBox13 bittt_node_rpmpmmpmmmpmStage0CutData14 = some bittt_node_rpmpmmpmmmpmStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpmStage0CutData15 : List Cut := (bittt_node_rpmpmmpmmmpmStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmmpmmmpmStage0CutBox15 : Box := [((mkRat (252129) 500000), (mkRat (365281) 500000)), ((mkRat (474103) 1000000), (mkRat (29449) 40000)), ((mkRat (1579) 12500), (mkRat (76237) 200000)), ((mkRat (1579) 12500), (mkRat (32499) 125000)), ((mkRat (47843) 250000), (mkRat (354221) 1000000)), ((mkRat (126373) 500000), (mkRat (84573) 200000)), ((mkRat (51987) 200000), (mkRat (533201) 1000000)), ((mkRat (11917) 20000), (mkRat (829259) 1000000)), ((mkRat (897443) 1000000), 1), ((mkRat (141953) 250000), (mkRat (54747) 62500)), ((mkRat (195343) 250000), (mkRat (438013) 500000)), ((mkRat (9139) 12500), 1), ((mkRat (738491) 1000000), (mkRat (429357) 500000)), ((mkRat (46481) 125000), (mkRat (684483) 1000000))]
theorem bittt_node_rpmpmmpmmmpmStage0Cut15_checked : fastRefineBox (bittt_node_rpmpmmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpmStage0CutBox14 bittt_node_rpmpmmpmmmpmStage0CutData15 = some bittt_node_rpmpmmpmmmpmStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpmStage0CutData16 : List Cut := (bittt_node_rpmpmmpmmmpmStage0.coordinate.updates.drop 75).take 5
def bittt_node_rpmpmmpmmmpmStage0CutBox16 : Box := [((mkRat (252129) 500000), (mkRat (365281) 500000)), ((mkRat (474103) 1000000), (mkRat (365281) 500000)), ((mkRat (1579) 12500), (mkRat (76237) 200000)), ((mkRat (1579) 12500), (mkRat (32499) 125000)), ((mkRat (47843) 250000), (mkRat (354221) 1000000)), ((mkRat (265877) 1000000), (mkRat (84573) 200000)), ((mkRat (265639) 1000000), (mkRat (533201) 1000000)), ((mkRat (30707) 50000), (mkRat (829259) 1000000)), ((mkRat (897443) 1000000), 1), ((mkRat (141953) 250000), (mkRat (54747) 62500)), ((mkRat (195343) 250000), (mkRat (438013) 500000)), ((mkRat (9139) 12500), 1), ((mkRat (740971) 1000000), (mkRat (429357) 500000)), ((mkRat (46481) 125000), (mkRat (684483) 1000000))]
theorem bittt_node_rpmpmmpmmmpmStage0Cut16_checked : fastRefineBox (bittt_node_rpmpmmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpmStage0CutBox15 bittt_node_rpmpmmpmmmpmStage0CutData16 = some bittt_node_rpmpmmpmmmpmStage0CutBox16 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpmStage0CutData17 : List Cut := (bittt_node_rpmpmmpmmmpmStage0.coordinate.updates.drop 80).take 1
def bittt_node_rpmpmmpmmmpmStage0CutBox17 : Box := [((mkRat (252129) 500000), (mkRat (365281) 500000)), ((mkRat (474103) 1000000), (mkRat (365281) 500000)), ((mkRat (1579) 12500), (mkRat (379631) 1000000)), ((mkRat (1579) 12500), (mkRat (32499) 125000)), ((mkRat (47843) 250000), (mkRat (354221) 1000000)), ((mkRat (265877) 1000000), (mkRat (84573) 200000)), ((mkRat (265639) 1000000), (mkRat (533201) 1000000)), ((mkRat (30707) 50000), (mkRat (829259) 1000000)), ((mkRat (897443) 1000000), 1), ((mkRat (141953) 250000), (mkRat (54747) 62500)), ((mkRat (195343) 250000), (mkRat (438013) 500000)), ((mkRat (9139) 12500), 1), ((mkRat (740971) 1000000), (mkRat (429357) 500000)), ((mkRat (46481) 125000), (mkRat (684483) 1000000))]
theorem bittt_node_rpmpmmpmmmpmStage0Cut17_checked : fastRefineBox (bittt_node_rpmpmmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpmStage0CutBox16 bittt_node_rpmpmmpmmmpmStage0CutData17 = some bittt_node_rpmpmmpmmmpmStage0CutBox17 := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0.coordinate.updates = some bittt_node_rpmpmmpmmmpmStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpmmmpmStage0CutData1 ++ (bittt_node_rpmpmmpmmmpmStage0CutData2 ++ (bittt_node_rpmpmmpmmmpmStage0CutData3 ++ (bittt_node_rpmpmmpmmmpmStage0CutData4 ++ (bittt_node_rpmpmmpmmmpmStage0CutData5 ++ (bittt_node_rpmpmmpmmmpmStage0CutData6 ++ (bittt_node_rpmpmmpmmmpmStage0CutData7 ++ (bittt_node_rpmpmmpmmmpmStage0CutData8 ++ (bittt_node_rpmpmmpmmmpmStage0CutData9 ++ (bittt_node_rpmpmmpmmmpmStage0CutData10 ++ (bittt_node_rpmpmmpmmmpmStage0CutData11 ++ (bittt_node_rpmpmmpmmmpmStage0CutData12 ++ (bittt_node_rpmpmmpmmmpmStage0CutData13 ++ (bittt_node_rpmpmmpmmmpmStage0CutData14 ++ (bittt_node_rpmpmmpmmmpmStage0CutData15 ++ (bittt_node_rpmpmmpmmmpmStage0CutData16 ++ (bittt_node_rpmpmmpmmmpmStage0CutData17))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpmmmpmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpmmmpmStage0CutBox17 = bittt_node_rpmpmmpmmmpmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpmStage0Input updates = some bittt_node_rpmpmmpmmmpmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpmmmpmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmpmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpmmmpmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpmStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpmStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpmStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpmStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpmStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpmStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpmStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpmStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpmStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpmStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpmStage0Cut15_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmpmStage0Cut16_checked (bittt_node_rpmpmmpmmmpmStage0Cut17_checked))))))))))))))))))

theorem bittt_node_rpmpmmpmmmpmStage0Coordinate_checked :
    bittt_node_rpmpmmpmmmpmStage0.coordinate.check .bittt bittt_node_rpmpmmpmmmpmStage0Input bittt_node_rpmpmmpmmmpmStage0Facts6 bittt_node_rpmpmmpmmmpmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpmmmpmStage0Factors_checked bittt_node_rpmpmmpmmmpmStage0Cuts_checked

theorem bittt_node_rpmpmmpmmmpmStage0_checked : bittt_node_rpmpmmpmmmpmStage0.check .bittt bittt_node_rpmpmmpmmmpmStage0Input (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpmmmpmStage0Signs_checked bittt_node_rpmpmmpmmmpmStage0Area_checked (bittt_node_rpmpmmpmmmpmStage0Records_eq ▸ bittt_node_rpmpmmpmmmpmStage0Coordinate_checked)

def bittt_node_rpmpmmpmmmpmEndInput : Box := [((mkRat (252129) 500000), (mkRat (365281) 500000)), ((mkRat (474103) 1000000), (mkRat (365281) 500000)), ((mkRat (1579) 12500), (mkRat (379631) 1000000)), ((mkRat (1579) 12500), (mkRat (32499) 125000)), ((mkRat (47843) 250000), (mkRat (354221) 1000000)), ((mkRat (265877) 1000000), (mkRat (84573) 200000)), ((mkRat (265639) 1000000), (mkRat (533201) 1000000)), ((mkRat (30707) 50000), (mkRat (829259) 1000000)), ((mkRat (897443) 1000000), 1), ((mkRat (141953) 250000), (mkRat (54747) 62500)), ((mkRat (195343) 250000), (mkRat (438013) 500000)), ((mkRat (9139) 12500), 1), ((mkRat (740971) 1000000), (mkRat (429357) 500000)), ((mkRat (46481) 125000), (mkRat (684483) 1000000))]

def bittt_node_rpmpmmpmmmpmEndFacts0 : List SFact := (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))

def bittt_node_rpmpmmpmmmpmEndSignData1 : List SignStep := (bittt_node_rpmpmmpmmmpmEnd.signs.drop 0).take 8
def bittt_node_rpmpmmpmmmpmEndFacts1 : List SFact := bittt_node_rpmpmmpmmmpmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmpmEndFacts0
theorem bittt_node_rpmpmmpmmmpmEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts0 bittt_node_rpmpmmpmmmpmEndSignData1 = some bittt_node_rpmpmmpmmmpmEndFacts1 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpmEndSignData2 : List SignStep := (bittt_node_rpmpmmpmmmpmEnd.signs.drop 8).take 8
def bittt_node_rpmpmmpmmmpmEndFacts2 : List SFact := bittt_node_rpmpmmpmmmpmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmpmEndFacts1
theorem bittt_node_rpmpmmpmmmpmEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts1 bittt_node_rpmpmmpmmmpmEndSignData2 = some bittt_node_rpmpmmpmmmpmEndFacts2 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpmEndSignData3 : List SignStep := (bittt_node_rpmpmmpmmmpmEnd.signs.drop 16).take 8
def bittt_node_rpmpmmpmmmpmEndFacts3 : List SFact := bittt_node_rpmpmmpmmmpmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmpmEndFacts2
theorem bittt_node_rpmpmmpmmmpmEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts2 bittt_node_rpmpmmpmmmpmEndSignData3 = some bittt_node_rpmpmmpmmmpmEndFacts3 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpmEndSignData4 : List SignStep := (bittt_node_rpmpmmpmmmpmEnd.signs.drop 24).take 8
def bittt_node_rpmpmmpmmmpmEndFacts4 : List SFact := bittt_node_rpmpmmpmmmpmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmpmEndFacts3
theorem bittt_node_rpmpmmpmmmpmEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts3 bittt_node_rpmpmmpmmmpmEndSignData4 = some bittt_node_rpmpmmpmmmpmEndFacts4 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpmEndSignData5 : List SignStep := (bittt_node_rpmpmmpmmmpmEnd.signs.drop 32).take 8
def bittt_node_rpmpmmpmmmpmEndFacts5 : List SFact := bittt_node_rpmpmmpmmmpmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmpmEndFacts4
theorem bittt_node_rpmpmmpmmmpmEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts4 bittt_node_rpmpmmpmmmpmEndSignData5 = some bittt_node_rpmpmmpmmmpmEndFacts5 := by
  decide +kernel

def bittt_node_rpmpmmpmmmpmEndSignData6 : List SignStep := (bittt_node_rpmpmmpmmmpmEnd.signs.drop 40).take 5
def bittt_node_rpmpmmpmmmpmEndFacts6 : List SFact := bittt_node_rpmpmmpmmmpmEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmpmEndFacts5
theorem bittt_node_rpmpmmpmmmpmEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts5 bittt_node_rpmpmmpmmmpmEndSignData6 = some bittt_node_rpmpmmpmmmpmEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts0 bittt_node_rpmpmmpmmmpmEnd.signs = some bittt_node_rpmpmmpmmmpmEndFacts6 := by
  let chunks := bittt_node_rpmpmmpmmmpmEndSignData1 ++ (bittt_node_rpmpmmpmmmpmEndSignData2 ++ (bittt_node_rpmpmmpmmmpmEndSignData3 ++ (bittt_node_rpmpmmpmmmpmEndSignData4 ++ (bittt_node_rpmpmmpmmmpmEndSignData5 ++ (bittt_node_rpmpmmpmmmpmEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpmmmpmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts0 steps = some bittt_node_rpmpmmpmmmpmEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmmmpmEndSigns1_checked (replaySigns_compose bittt_node_rpmpmmpmmmpmEndSigns2_checked (replaySigns_compose bittt_node_rpmpmmpmmmpmEndSigns3_checked (replaySigns_compose bittt_node_rpmpmmpmmmpmEndSigns4_checked (replaySigns_compose bittt_node_rpmpmmpmmmpmEndSigns5_checked (bittt_node_rpmpmmpmmmpmEndSigns6_checked))))))

theorem bittt_node_rpmpmmpmmmpmEndSeeds0_checked :
    (listSlice bittt_node_rpmpmmpmmmpmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndSeeds1_checked :
    (listSlice bittt_node_rpmpmmpmmmpmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndSeeds2_checked :
    (listSlice bittt_node_rpmpmmpmmmpmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndSeeds3_checked :
    (listSlice bittt_node_rpmpmmpmmmpmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndSeeds4_checked :
    (listSlice bittt_node_rpmpmmpmmmpmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndSeeds5_checked :
    (listSlice bittt_node_rpmpmmpmmmpmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndSeeds6_checked :
    (listSlice bittt_node_rpmpmmpmmmpmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndSeeds7_checked :
    (listSlice bittt_node_rpmpmmpmmmpmEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndSeeds8_checked :
    (listSlice bittt_node_rpmpmmpmmmpmEnd.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndSeeds9_checked :
    (listSlice bittt_node_rpmpmmpmmmpmEnd.area.seeds (72,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndSeeds10_checked :
    (listSlice bittt_node_rpmpmmpmmmpmEnd.area.seeds (80,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndSeeds_checked : bittt_node_rpmpmmpmmmpmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 8), (80, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmmpmEndSeeds0_checked, bittt_node_rpmpmmpmmmpmEndSeeds1_checked, bittt_node_rpmpmmpmmmpmEndSeeds2_checked, bittt_node_rpmpmmpmmmpmEndSeeds3_checked, bittt_node_rpmpmmpmmmpmEndSeeds4_checked, bittt_node_rpmpmmpmmmpmEndSeeds5_checked, bittt_node_rpmpmmpmmmpmEndSeeds6_checked, bittt_node_rpmpmmpmmmpmEndSeeds7_checked, bittt_node_rpmpmmpmmmpmEndSeeds8_checked, bittt_node_rpmpmmpmmmpmEndSeeds9_checked, bittt_node_rpmpmmpmmmpmEndSeeds10_checked]

def bittt_node_rpmpmmpmmmpmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (252129) 500000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (12062607747) 125000000000))⟩,
    ⟨16, true, ((mkRat (66975295431) 500000000000))⟩,
    ⟨18, true, ((mkRat (49251635247) 125000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (474103) 1000000))⟩,
    ⟨25, true, ((mkRat (126053083331) 1000000000000))⟩,
    ⟨27, true, ((mkRat (67300343159) 250000000000))⟩,
    ⟨28, true, ((mkRat (4332827317) 12500000000))⟩,
    ⟨34, true, ((mkRat (112662372131) 125000000000))⟩,
    ⟨38, true, ((mkRat (199276686797) 500000000000))⟩,
    ⟨46, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (57037714711) 250000000000))⟩,
    ⟨124, true, ((mkRat (110012977977) 500000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨128, true, ((mkRat (250784518381) 500000000000))⟩,
    ⟨129, true, ((mkRat (138453420049) 500000000000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (279) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (411100503) 1250000000))⟩,
    ⟨235, true, ((mkRat (59588381123) 500000000000))⟩,
    ⟨238, true, ((mkRat (279) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (10851907321) 25000000000))⟩,
    ⟨248, true, ((mkRat (493566423) 1250000000))⟩,
    ⟨259, true, ((mkRat (28882986293) 250000000000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (1906992257) 6250000000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨459, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (133430208961) 250000000000))⟩,
    ⟨13, false, ((mkRat (365281) 500000))⟩,
    ⟨18, false, ((mkRat (159997826653) 250000000000))⟩,
    ⟨24, false, ((mkRat (365281) 500000))⟩,
    ⟨34, false, ((mkRat (153756759) 156250000))⟩,
    ⟨36, false, ((mkRat (9946293519) 12500000000))⟩,
    ⟨37, false, ((mkRat (9532337503) 12500000000))⟩,
    ⟨38, false, ((mkRat (2816553403) 3125000000))⟩,
    ⟨47, false, ((mkRat (2900856213) 3125000000))⟩,
    ⟨48, false, ((mkRat (244897163) 312500000))⟩,
    ⟨49, false, ((mkRat (634173563) 781250000))⟩,
    ⟨68, false, ((mkRat (266119229527) 500000000000))⟩,
    ⟨78, false, ((mkRat (34770475121) 62500000000))⟩,
    ⟨89, false, ((mkRat (17755074517) 31250000000))⟩,
    ⟨134, false, ((mkRat (37125178531) 62500000000))⟩,
    ⟨148, false, ((mkRat (101406418363) 250000000000))⟩,
    ⟨189, false, ((mkRat (34100810831) 62500000000))⟩,
    ⟨234, false, ((mkRat (657926208073) 1000000000000))⟩,
    ⟨238, false, ((mkRat (6088534749) 12500000000))⟩,
    ⟨247, false, ((mkRat (51908638401) 62500000000))⟩,
    ⟨248, false, ((mkRat (374853) 500000))⟩,
    ⟨278, false, ((mkRat (87856493643) 250000000000))⟩,
    ⟨345, false, ((mkRat (75401101823) 125000000000))⟩,
    ⟨347, false, ((mkRat (127917673) 195312500))⟩,
    ⟨348, false, ((mkRat (4093769613) 6250000000))⟩,
    ⟨368, false, ((mkRat (2905597609) 5000000000))⟩,
    ⟨378, false, ((mkRat (640197441) 3906250000))⟩,
    ⟨458, false, ((mkRat (275188208919) 500000000000))⟩,
    ⟨468, false, ((mkRat (109813) 500000))⟩,
    ⟨479, false, ((mkRat (468939) 1000000))⟩,
    ⟨489, false, ((mkRat (117251) 250000))⟩,
    ⟨35, true, ((mkRat (133371) 1000000))⟩,
    ⟨45, true, ((mkRat (120929) 1000000))⟩,
    ⟨35, true, ((mkRat (8423) 50000))⟩,
    ⟨45, true, ((mkRat (27503) 200000))⟩,
    ⟨158, true, ((mkRat (159343) 1000000))⟩,
    ⟨38, true, ((mkRat (210821) 500000))⟩,
    ⟨134, true, ((mkRat (353987) 1000000))⟩,
    ⟨249, true, ((mkRat (1107) 4000))⟩,
    ⟨46, true, ((mkRat (160159) 1000000))⟩,
    ⟨468, true, ((mkRat (110997) 1000000))⟩,
    ⟨346, false, ((mkRat (61757) 250000))⟩,
    ⟨348, true, ((mkRat (74721) 250000))⟩,
    ⟨489, true, ((mkRat (69529) 500000))⟩,
    ⟨78, true, ((mkRat (156077) 1000000))⟩,
    ⟨178, true, ((mkRat (25581) 250000))⟩,
    ⟨89, true, ((mkRat (150383) 1000000))⟩,
    ⟨489, true, ((mkRat (141153) 1000000))⟩,
    ⟨78, true, ((mkRat (83717) 500000))⟩,
    ⟨268, true, ((mkRat (227781) 1000000))⟩,
    ⟨278, true, ((mkRat (102933) 1000000))⟩,
    ⟨189, true, ((mkRat (159811) 1000000))⟩,
    ⟨689, true, ((mkRat (96761) 1000000))⟩,
    ⟨479, true, ((mkRat (68351) 500000))⟩,
    ⟨258, true, ((mkRat (37923) 200000))⟩,
    ⟨135, true, ((mkRat (172851) 1000000))⟩,
    ⟨158, true, ((mkRat (103447) 500000))⟩,
    ⟨159, true, ((mkRat (6207) 40000))⟩,
    ⟨126, true, ((mkRat (185799) 1000000))⟩,
    ⟨169, true, ((mkRat (63251) 500000))⟩,
    ⟨256, true, ((mkRat (117911) 1000000))⟩,
    ⟨458, true, ((mkRat (144249) 500000))⟩,
    ⟨568, true, ((mkRat (42097) 250000))⟩,
    ⟨138, true, ((mkRat (64591) 200000))⟩,
    ⟨136, true, ((mkRat (208083) 1000000))⟩,
    ⟨189, true, ((mkRat (6499) 40000))⟩,
    ⟨356, true, ((mkRat (191437) 1000000))⟩,
    ⟨569, true, ((mkRat (29731) 200000))⟩,
    ⟨235, true, ((mkRat (122223) 1000000))⟩,
    ⟨236, true, ((mkRat (50451) 250000))⟩,
    ⟨245, true, ((mkRat (191371) 1000000))⟩,
    ⟨479, true, ((mkRat (8703) 50000))⟩,
    ⟨39, true, ((mkRat (1879) 10000))⟩,
    ⟨489, true, ((mkRat (18) 125))⟩,
    ⟨68, true, ((mkRat (13951) 50000))⟩,
    ⟨689, true, ((mkRat (16621) 125000))⟩,
    ⟨479, true, ((mkRat (3909) 20000))⟩,
    ⟨89, true, ((mkRat (53693) 250000))⟩,
    ⟨18, true, ((mkRat (198197) 500000))⟩,
    ⟨26, true, ((mkRat (84241) 250000))⟩,
    ⟨36, false, ((mkRat (146177) 200000))⟩,
    ⟨36, true, ((mkRat (452897) 1000000))⟩,
    ⟨38, true, ((mkRat (61959) 125000))⟩,
    ⟨69, false, ((mkRat (69823) 125000))⟩,
    ⟨68, true, ((mkRat (88597) 250000))⟩,
    ⟨134, true, ((mkRat (394083) 1000000))⟩,
    ⟨148, true, ((mkRat (296997) 1000000))⟩,
    ⟨149, true, ((mkRat (156251) 500000))⟩,
    ⟨348, true, ((mkRat (33) 100))⟩,
    ⟨368, true, ((mkRat (39871) 125000))⟩,
    ⟨459, true, ((mkRat (66931) 200000))⟩,
    ⟨238, true, ((mkRat (285109) 1000000))⟩,
    ⟨689, true, ((mkRat (160883) 1000000))⟩,
    ⟨589, true, ((mkRat (154609) 1000000))⟩,
    ⟨345, true, ((mkRat (222011) 500000))⟩,
    ⟨356, true, ((mkRat (247039) 1000000))⟩,
    ⟨459, true, ((mkRat (178949) 500000))⟩,
    ⟨458, true, ((mkRat (395287) 1000000))⟩,
    ⟨568, true, ((mkRat (46173) 250000))⟩,
    ⟨358, true, ((mkRat (348011) 1000000))⟩,
    ⟨359, true, ((mkRat (117859) 1000000))⟩,
    ⟨68, false, ((mkRat (501387) 1000000))⟩,
    ⟨468, true, ((mkRat (59649) 500000))⟩,
    ⟨45, true, ((mkRat (75799) 500000))⟩,
    ⟨58, false, ((mkRat (4101) 20000))⟩,
    ⟨145, true, ((mkRat (13131) 100000))⟩,
    ⟨489, true, ((mkRat (48799) 250000))⟩,
    ⟨35, true, ((mkRat (50711) 250000))⟩,
    ⟨235, true, ((mkRat (31631) 200000))⟩,
    ⟨257, true, ((mkRat (226097) 1000000))⟩,
    ⟨258, true, ((mkRat (221697) 1000000))⟩,
    ⟨69, true, ((mkRat (35773) 100000))⟩,
    ⟨67, false, ((mkRat (620423) 1000000))⟩,
    ⟨68, false, ((mkRat (124223) 250000))⟩,
    ⟨678, true, ((mkRat (101527) 1000000))⟩,
    ⟨15, true, ((mkRat (99261) 1000000))⟩,
    ⟨25, true, ((mkRat (127943) 1000000))⟩,
    ⟨45, true, ((mkRat (159867) 1000000))⟩,
    ⟨345, false, ((mkRat (600161) 1000000))⟩,
    ⟨358, false, ((mkRat (336341) 500000))⟩,
    ⟨458, false, ((mkRat (132857) 250000))⟩,
    ⟨36, true, ((mkRat (591197) 1000000))⟩,
    ⟨236, true, ((mkRat (16519) 62500))⟩,
    ⟨256, true, ((mkRat (145061) 1000000))⟩,
    ⟨356, true, ((mkRat (275183) 1000000))⟩,
    ⟨569, true, ((mkRat (25173) 125000))⟩,
    ⟨16, true, ((mkRat (78849) 500000))⟩,
    ⟨46, true, ((mkRat (41109) 250000))⟩,
    ⟨259, true, ((mkRat (172519) 1000000))⟩,
    ⟨39, true, ((mkRat (198347) 1000000))⟩,
    ⟨459, false, ((mkRat (101029) 200000))⟩,
    ⟨368, false, ((mkRat (548819) 1000000))⟩,
    ⟨68, false, ((mkRat (19733) 40000))⟩,
    ⟨24, true, ((mkRat (479181) 1000000))⟩,
    ⟨26, true, ((mkRat (91501) 250000))⟩,
    ⟨36, false, ((mkRat (45413) 62500))⟩,
    ⟨38, true, ((mkRat (506119) 1000000))⟩,
    ⟨68, true, ((mkRat (92673) 250000))⟩,
    ⟨148, true, ((mkRat (152649) 500000))⟩,
    ⟨345, true, ((mkRat (461183) 1000000))⟩,
    ⟨348, true, ((mkRat (95299) 250000))⟩,
    ⟨368, true, ((mkRat (346883) 1000000))⟩,
    ⟨459, true, ((mkRat (48423) 125000))⟩,
    ⟨18, true, ((mkRat (201731) 500000))⟩,
    ⟨15, true, ((mkRat (27141) 250000))⟩,
    ⟨25, true, ((mkRat (67171) 500000))⟩,
    ⟨45, true, ((mkRat (161263) 1000000))⟩,
    ⟨35, true, ((mkRat (211107) 1000000))⟩,
    ⟨45, true, ((mkRat (161829) 1000000))⟩,
    ⟨59, true, ((mkRat (126709) 1000000))⟩,
    ⟨39, true, ((mkRat (19983) 100000))⟩,
    ⟨239, true, ((mkRat (931) 10000))⟩,
    ⟨134, true, ((mkRat (9909) 25000))⟩,
    ⟨46, true, ((mkRat (8237) 50000))⟩,
    ⟨468, true, ((mkRat (25881) 200000))⟩,
    ⟨346, false, ((mkRat (220927) 1000000))⟩,
    ⟨489, true, ((mkRat (53913) 250000))⟩,
    ⟨78, true, ((mkRat (90101) 500000))⟩,
    ⟨135, true, ((mkRat (92703) 500000))⟩,
    ⟨159, true, ((mkRat (34329) 200000))⟩,
    ⟨158, true, ((mkRat (240349) 1000000))⟩,
    ⟨136, true, ((mkRat (243729) 1000000))⟩,
    ⟨245, true, ((mkRat (207753) 1000000))⟩,
    ⟨256, true, ((mkRat (154217) 1000000))⟩,
    ⟨258, true, ((mkRat (270433) 1000000))⟩,
    ⟨139, true, ((mkRat (143459) 1000000))⟩,
    ⟨156, true, ((mkRat (55561) 500000))⟩,
    ⟨689, true, ((mkRat (83459) 500000))⟩,
    ⟨568, true, ((mkRat (94639) 500000))⟩,
    ⟨479, true, ((mkRat (203943) 1000000))⟩,
    ⟨89, true, ((mkRat (112809) 500000))⟩,
    ⟨13, true, ((mkRat (505077) 1000000))⟩,
    ⟨18, true, ((mkRat (441913) 1000000))⟩,
    ⟨26, true, ((mkRat (381559) 1000000))⟩,
    ⟨36, false, ((mkRat (22697) 31250))⟩,
    ⟨37, true, ((mkRat (38583) 100000))⟩,
    ⟨38, true, ((mkRat (32403) 62500))⟩,
    ⟨458, false, ((mkRat (264421) 500000))⟩,
    ⟨68, false, ((mkRat (244763) 500000))⟩,
    ⟨69, false, ((mkRat (554003) 1000000))⟩,
    ⟨68, true, ((mkRat (187639) 500000))⟩,
    ⟨69, true, ((mkRat (421093) 1000000))⟩,
    ⟨134, true, ((mkRat (429729) 1000000))⟩,
    ⟨148, true, ((mkRat (63081) 200000))⟩,
    ⟨347, true, ((mkRat (389943) 1000000))⟩,
    ⟨348, true, ((mkRat (100413) 250000))⟩,
    ⟨368, true, ((mkRat (176459) 500000))⟩,
    ⟨689, true, ((mkRat (172047) 1000000))⟩,
    ⟨589, true, ((mkRat (1497) 8000))⟩,
    ⟨356, true, ((mkRat (308459) 1000000))⟩,
    ⟨359, true, ((mkRat (124373) 1000000))⟩,
    ⟨458, true, ((mkRat (424303) 1000000))⟩,
    ⟨468, true, ((mkRat (132829) 1000000))⟩,
    ⟨35, false, ((mkRat (64969) 200000))⟩,
    ⟨45, true, ((mkRat (16329) 100000))⟩,
    ⟨57, false, ((mkRat (114043) 500000))⟩,
    ⟨58, false, ((mkRat (1907) 12500))⟩,
    ⟨59, false, ((mkRat (44439) 200000))⟩,
    ⟨145, true, ((mkRat (34029) 250000))⟩,
    ⟨568, true, ((mkRat (25571) 125000))⟩,
    ⟨35, true, ((mkRat (42997) 200000))⟩,
    ⟨59, true, ((mkRat (129369) 1000000))⟩,
    ⟨68, false, ((mkRat (243051) 500000))⟩,
    ⟨678, true, ((mkRat (10299) 100000))⟩,
    ⟨15, true, ((mkRat (28679) 250000))⟩,
    ⟨25, true, ((mkRat (69657) 500000))⟩,
    ⟨45, true, ((mkRat (41073) 250000))⟩,
    ⟨235, true, ((mkRat (162527) 1000000))⟩,
    ⟨345, false, ((mkRat (286469) 500000))⟩,
    ⟨356, false, ((mkRat (3047) 8000))⟩,
    ⟨358, false, ((mkRat (165357) 250000))⟩,
    ⟨458, false, ((mkRat (525829) 1000000))⟩,
    ⟨256, true, ((mkRat (159991) 1000000))⟩,
    ⟨569, true, ((mkRat (224657) 1000000))⟩,
    ⟨16, true, ((mkRat (163413) 1000000))⟩,
    ⟨36, false, ((mkRat (717311) 1000000))⟩,
    ⟨46, true, ((mkRat (21621) 125000))⟩,
    ⟨468, true, ((mkRat (13407) 100000))⟩,
    ⟨39, true, ((mkRat (201581) 1000000))⟩,
    ⟨259, true, ((mkRat (184269) 1000000))⟩,
    ⟨459, false, ((mkRat (241761) 500000))⟩,
    ⟨368, false, ((mkRat (270973) 500000))⟩,
    ⟨67, false, ((mkRat (597171) 1000000))⟩,
    ⟨68, false, ((mkRat (468159) 1000000))⟩,
    ⟨69, false, ((mkRat (27111) 50000))⟩,
    ⟨13, true, ((mkRat (515107) 1000000))⟩,
    ⟨18, true, ((mkRat (89613) 200000))⟩,
    ⟨24, true, ((mkRat (511359) 1000000))⟩,
    ⟨26, true, ((mkRat (78461) 200000))⟩,
    ⟨36, true, ((mkRat (154111) 250000))⟩,
    ⟨37, true, ((mkRat (387581) 1000000))⟩,
    ⟨38, true, ((mkRat (520199) 1000000))⟩,
    ⟨68, true, ((mkRat (48821) 125000))⟩,
    ⟨568, false, ((mkRat (282159) 1000000))⟩,
    ⟨69, true, ((mkRat (223513) 500000))⟩,
    ⟨148, true, ((mkRat (32007) 100000))⟩,
    ⟨345, true, ((mkRat (494459) 1000000))⟩,
    ⟨358, true, ((mkRat (202249) 500000))⟩,
    ⟨368, true, ((mkRat (358047) 1000000))⟩,
    ⟨458, true, ((mkRat (215819) 500000))⟩,
    ⟨459, true, ((mkRat (410657) 1000000))⟩,
    ⟨15, true, ((mkRat (12147) 100000))⟩,
    ⟨25, true, ((mkRat (146789) 1000000))⟩,
    ⟨35, true, ((mkRat (112897) 500000))⟩,
    ⟨45, true, ((mkRat (172223) 1000000))⟩,
    ⟨39, true, ((mkRat (20183) 100000))⟩,
    ⟨123, true, ((mkRat (29083) 125000))⟩,
    ⟨239, true, ((mkRat (94281) 1000000))⟩,
    ⟨359, true, ((mkRat (127637) 1000000))⟩,
    ⟨46, true, ((mkRat (34851) 200000))⟩,
    ⟨45, true, ((mkRat (175867) 1000000))⟩,
    ⟨35, true, ((mkRat (234991) 1000000))⟩,
    ⟨59, true, ((mkRat (135723) 1000000))⟩,
    ⟨568, true, ((mkRat (214373) 1000000))⟩,
    ⟨468, true, ((mkRat (13977) 100000))⟩,
    ⟨178, true, ((mkRat (67183) 500000))⟩,
    ⟨78, true, ((mkRat (182353) 1000000))⟩,
    ⟨135, true, ((mkRat (191433) 1000000))⟩,
    ⟨159, true, ((mkRat (89231) 500000))⟩,
    ⟨489, true, ((mkRat (230139) 1000000))⟩,
    ⟨158, true, ((mkRat (8017) 31250))⟩,
    ⟨136, true, ((mkRat (50489) 200000))⟩,
    ⟨138, true, ((mkRat (452319) 1000000))⟩,
    ⟨245, true, ((mkRat (27721) 125000))⟩,
    ⟨256, true, ((mkRat (165549) 1000000))⟩,
    ⟨258, true, ((mkRat (291771) 1000000))⟩,
    ⟨139, true, ((mkRat (40813) 250000))⟩,
    ⟨28, true, ((mkRat (179467) 500000))⟩,
    ⟨136, true, ((mkRat (130067) 500000))⟩,
    ⟨156, true, ((mkRat (59223) 500000))⟩,
    ⟨689, true, ((mkRat (176809) 1000000))⟩,
    ⟨479, true, ((mkRat (103027) 500000))⟩,
    ⟨89, true, ((mkRat (116107) 500000))⟩,
    ⟨189, true, ((mkRat (30699) 125000))⟩,
    ⟨26, true, ((mkRat (202669) 500000))⟩,
    ⟨34, true, ((mkRat (905317) 1000000))⟩,
    ⟨36, false, ((mkRat (716789) 1000000))⟩,
    ⟨36, true, ((mkRat (12729) 20000))⟩,
    ⟨38, false, ((mkRat (868167) 1000000))⟩,
    ⟨38, true, ((mkRat (131761) 250000))⟩,
    ⟨458, false, ((mkRat (128701) 250000))⟩,
    ⟨49, true, ((mkRat (722247) 1000000))⟩,
    ⟨48, true, ((mkRat (704593) 1000000))⟩,
    ⟨68, true, ((mkRat (400373) 1000000))⟩,
    ⟨69, true, ((mkRat (22669) 50000))⟩,
    ⟨134, true, ((mkRat (223067) 500000))⟩,
    ⟨138, true, ((mkRat (125461) 250000))⟩,
    ⟨148, true, ((mkRat (32577) 100000))⟩,
    ⟨348, true, ((mkRat (416139) 1000000))⟩,
    ⟨368, true, ((mkRat (362809) 1000000))⟩,
    ⟨468, false, ((mkRat (207431) 1000000))⟩,
    ⟨458, true, ((mkRat (447143) 1000000))⟩,
    ⟨89, true, ((mkRat (122949) 500000))⟩,
    ⟨689, true, ((mkRat (188163) 1000000))⟩,
    ⟨589, true, ((mkRat (102001) 500000))⟩,
    ⟨489, true, ((mkRat (1179) 5000))⟩,
    ⟨356, true, ((mkRat (65331) 200000))⟩,
    ⟨359, true, ((mkRat (13199) 100000))⟩,
    ⟨468, true, ((mkRat (140279) 1000000))⟩,
    ⟨35, false, ((mkRat (148567) 500000))⟩,
    ⟨58, false, ((mkRat (125687) 1000000))⟩,
    ⟨59, false, ((mkRat (198583) 1000000))⟩,
    ⟨568, true, ((mkRat (22953) 100000))⟩,
    ⟨59, true, ((mkRat (140893) 1000000))⟩,
    ⟨579, true, ((mkRat (6651) 62500))⟩,
    ⟨346, false, ((mkRat (169961) 1000000))⟩,
    ⟨467, false, ((mkRat (226937) 1000000))⟩,
    ⟨578, true, ((mkRat (138203) 1000000))⟩,
    ⟨678, true, ((mkRat (103237) 1000000))⟩,
    ⟨25, true, ((mkRat (75911) 500000))⟩,
    ⟨135, false, ((mkRat (144471) 500000))⟩,
    ⟨145, true, ((mkRat (139239) 1000000))⟩,
    ⟨345, false, ((mkRat (544179) 1000000))⟩,
    ⟨358, false, ((mkRat (315451) 500000))⟩,
    ⟨457, false, ((mkRat (586077) 1000000))⟩,
    ⟨458, false, ((mkRat (20541) 40000))⟩,
    ⟨256, true, ((mkRat (5253) 31250))⟩,
    ⟨569, true, ((mkRat (118777) 500000))⟩,
    ⟨36, false, ((mkRat (698479) 1000000))⟩,
    ⟨46, true, ((mkRat (184773) 1000000))⟩,
    ⟨146, true, ((mkRat (2501) 25000))⟩,
    ⟨468, true, ((mkRat (73767) 500000))⟩,
    ⟨39, true, ((mkRat (50843) 250000))⟩,
    ⟨459, false, ((mkRat (9151) 20000))⟩,
    ⟨468, false, ((mkRat (38199) 200000))⟩,
    ⟨68, false, ((mkRat (88133) 200000))⟩,
    ⟨69, false, ((mkRat (261061) 500000))⟩,
    ⟨26, true, ((mkRat (206459) 500000))⟩,
    ⟨36, true, ((mkRat (327323) 500000))⟩,
    ⟨35, false, ((mkRat (34853) 125000))⟩,
    ⟨38, true, ((mkRat (54227) 100000))⟩,
    ⟨48, true, ((mkRat (18317) 25000))⟩,
    ⟨68, true, ((mkRat (41553) 100000))⟩,
    ⟨568, false, ((mkRat (50933) 200000))⟩,
    ⟨148, true, ((mkRat (170287) 500000))⟩,
    ⟨345, true, ((mkRat (102531) 200000))⟩,
    ⟨357, true, ((mkRat (165703) 500000))⟩,
    ⟨358, true, ((mkRat (6703) 15625))⟩,
    ⟨368, true, ((mkRat (374163) 1000000))⟩,
    ⟨458, true, ((mkRat (29379) 62500))⟩,
    ⟨459, true, ((mkRat (211777) 500000))⟩,
    ⟨28, true, ((mkRat (187949) 500000))⟩,
    ⟨35, true, ((mkRat (126301) 500000))⟩,
    ⟨38, false, ((mkRat (166629) 250000))⟩,
    ⟨45, true, ((mkRat (193623) 1000000))⟩,
    ⟨235, true, ((mkRat (16791) 100000))⟩,
    ⟨145, true, ((mkRat (139929) 1000000))⟩,
    ⟨568, true, ((mkRat (252041) 1000000))⟩,
    ⟨358, false, ((mkRat (436859) 1000000))⟩,
    ⟨356, false, ((mkRat (167261) 500000))⟩,
    ⟨58, false, ((mkRat (2381) 25000))⟩,
    ⟨245, true, ((mkRat (3079) 12500))⟩,
    ⟨256, true, ((mkRat (88277) 500000))⟩,
    ⟨258, true, ((mkRat (176461) 500000))⟩,
    ⟨257, true, ((mkRat (320849) 1000000))⟩,
    ⟨567, false, ((mkRat (322313) 1000000))⟩,
    ⟨356, true, ((mkRat (41163) 125000))⟩,
    ⟨458, true, ((mkRat (126379) 250000))⟩,
    ⟨457, true, ((mkRat (545671) 1000000))⟩,
    ⟨578, false, ((mkRat (34527) 200000))⟩,
    ⟨567, true, ((mkRat (147689) 500000))⟩,
    ⟨569, true, ((mkRat (244827) 1000000))⟩,
    ⟨36, true, ((mkRat (134791) 200000))⟩,
    ⟨368, false, ((mkRat (441317) 1000000))⟩,
    ⟨689, false, ((mkRat (56911) 200000))⟩,
    ⟨67, true, ((mkRat (25983) 50000))⟩,
    ⟨468, true, ((mkRat (17409) 100000))⟩,
    ⟨679, false, ((mkRat (263611) 1000000))⟩,
    ⟨78, true, ((mkRat (219753) 1000000))⟩,
    ⟨278, false, ((mkRat (52019) 250000))⟩,
    ⟨89, true, ((mkRat (266227) 1000000))⟩,
    ⟨68, false, ((mkRat (53847) 125000))⟩,
    ⟨48, true, ((mkRat (11772) 15625))⟩,
    ⟨489, false, ((mkRat (2657) 6250))⟩,
    ⟨78, true, ((mkRat (223057) 1000000))⟩,
    ⟨578, true, ((mkRat (30559) 200000))⟩,
    ⟨278, true, ((mkRat (3497) 20000))⟩,
    ⟨578, true, ((mkRat (80839) 500000))⟩,
    ⟨278, false, ((mkRat (1911) 10000))⟩,
    ⟨589, true, ((mkRat (250433) 1000000))⟩,
    ⟨489, false, ((mkRat (50849) 125000))⟩,
    ⟨489, true, ((mkRat (101809) 250000))⟩]
theorem bittt_node_rpmpmmpmmmpmEndRecords_eq : bittt_node_rpmpmmpmmmpmEndRecords = bittt_node_rpmpmmpmmmpmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmmmpmEndArea0_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea1_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea2_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea3_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea4_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea5_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea6_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea7_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea8_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea9_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea10_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea11_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea12_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea13_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea14_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea15_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea16_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea17_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea18_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea19_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea20_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea21_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea22_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea23_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea24_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea25_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea26_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea27_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea28_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea29_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 bittt_node_rpmpmmpmmmpmEndRecords (348,6) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmpmEndArea_checked :
    bittt_node_rpmpmmpmmmpmEnd.area.check .bittt bittt_node_rpmpmmpmmmpmEndInput bittt_node_rpmpmmpmmmpmEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmmmpmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 6)] bittt_node_rpmpmmpmmmpmEndRecords_eq (by decide +kernel) bittt_node_rpmpmmpmmmpmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmmpmEndArea0_checked, bittt_node_rpmpmmpmmmpmEndArea1_checked, bittt_node_rpmpmmpmmmpmEndArea2_checked, bittt_node_rpmpmmpmmmpmEndArea3_checked, bittt_node_rpmpmmpmmmpmEndArea4_checked, bittt_node_rpmpmmpmmmpmEndArea5_checked, bittt_node_rpmpmmpmmmpmEndArea6_checked, bittt_node_rpmpmmpmmmpmEndArea7_checked, bittt_node_rpmpmmpmmmpmEndArea8_checked, bittt_node_rpmpmmpmmmpmEndArea9_checked, bittt_node_rpmpmmpmmmpmEndArea10_checked, bittt_node_rpmpmmpmmmpmEndArea11_checked, bittt_node_rpmpmmpmmmpmEndArea12_checked, bittt_node_rpmpmmpmmmpmEndArea13_checked, bittt_node_rpmpmmpmmmpmEndArea14_checked, bittt_node_rpmpmmpmmmpmEndArea15_checked, bittt_node_rpmpmmpmmmpmEndArea16_checked, bittt_node_rpmpmmpmmmpmEndArea17_checked, bittt_node_rpmpmmpmmmpmEndArea18_checked, bittt_node_rpmpmmpmmmpmEndArea19_checked, bittt_node_rpmpmmpmmmpmEndArea20_checked, bittt_node_rpmpmmpmmmpmEndArea21_checked, bittt_node_rpmpmmpmmmpmEndArea22_checked, bittt_node_rpmpmmpmmmpmEndArea23_checked, bittt_node_rpmpmmpmmmpmEndArea24_checked, bittt_node_rpmpmmpmmmpmEndArea25_checked, bittt_node_rpmpmmpmmmpmEndArea26_checked, bittt_node_rpmpmmpmmmpmEndArea27_checked, bittt_node_rpmpmmpmmmpmEndArea28_checked, bittt_node_rpmpmmpmmmpmEndArea29_checked]

theorem bittt_node_rpmpmmpmmmpmEnd_checked : bittt_node_rpmpmmpmmmpmEnd.check .bittt bittt_node_rpmpmmpmmmpmEndInput (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rpmpmmpmmmpmEndSigns_checked bittt_node_rpmpmmpmmmpmEndArea_checked
  rw [← bittt_node_rpmpmmpmmmpmEndRecords_eq]
  decide +kernel

def bittt_node_rpmpmmpmmmpm : Branch :=
  .refine bittt_node_rpmpmmpmmmpmStage0 (.area bittt_node_rpmpmmpmmmpmEnd)

theorem bittt_node_rpmpmmpmmmpm_checked : bittt_node_rpmpmmpmmmpm.check .bittt [((mkRat (13317) 31250), (mkRat (96343) 100000)), ((mkRat (91773) 250000), (mkRat (911247) 1000000)), ((mkRat (102031) 1000000), (mkRat (80019) 200000)), ((mkRat (96517) 1000000), (mkRat (281437) 1000000)), ((mkRat (89541) 500000), (mkRat (463) 800)), ((mkRat (30061) 125000), (mkRat (599683) 1000000)), ((mkRat (118339) 500000), (mkRat (22447) 40000)), ((mkRat (15471) 31250), (mkRat (10461) 12500)), ((mkRat (43723) 50000), 1), ((mkRat (528877) 1000000), (mkRat (440701) 500000)), ((mkRat (189497) 250000), (mkRat (440339) 500000)), ((mkRat (132669) 200000), 1), ((mkRat (22687) 31250), (mkRat (872701) 1000000)), ((mkRat (41423) 125000), (mkRat (1741) 2500))] (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true := by
  change bittt_node_rpmpmmpmmmpmStage0.check .bittt bittt_node_rpmpmmpmmmpmStage0Input (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) && (bittt_node_rpmpmmpmmmpmEnd.check .bittt bittt_node_rpmpmmpmmmpmEndInput (Bracket.fact (1, 6, 7) false :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))) = true
  rw [bittt_node_rpmpmmpmmmpmStage0_checked, bittt_node_rpmpmmpmmmpmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
