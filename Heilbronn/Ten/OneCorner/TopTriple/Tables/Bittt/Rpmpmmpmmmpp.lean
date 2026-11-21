module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmpmmmpp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpmmmppStage0 : Stage :=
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
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨0, 1, 5, 6, 8⟩ ((0, 6, 8), false),
    .plucker ⟨0, 1, 5, 7, 9⟩ ((0, 5, 9), false),
    .plucker ⟨5, 0, 1, 6, 7⟩ ((5, 6, 7), false),
    .plucker ⟨7, 0, 1, 5, 9⟩ ((5, 7, 9), false)],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 8) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (91773) 250000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [5], ((mkRat (279) 1000))),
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
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (102589586169) 250000000000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (15301314411) 100000000000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (87792269721) 100000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (96343) 100000))),
    (.cap (0, 1, 4) false .box, ((mkRat (27114484891) 100000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (96343) 100000))),
    (.cap (0, 1, 8) false .box, ((mkRat (42423580277) 50000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (911247) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (990152273973) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (39608998587) 50000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (230665431593) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (948954378591) 1000000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (163330786127) 200000000000))),
    (.cap (0, 6, 8) false .box, ((mkRat (58002263673) 100000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (28069381377) 31250000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (779371) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (429647594307) 500000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (15814972269) 31250000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (637668838251) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (704148449193) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (704152269009) 1000000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (74447461179) 125000000000)))], #[⟨.relation (.fan (0, 3, 4) 6), [58, 39, 12], ⟨areaIndex (0, 3, 6), false, ((mkRat (804153) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [65, 24, 30], ⟨areaIndex (3, 6, 7), false, ((mkRat (593371) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [70, 41, 44], ⟨areaIndex (4, 8, 9), false, ((mkRat (518153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [9, 2, 60, 54, 62], ⟨areaIndex (0, 1, 3), true, ((mkRat (447777) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 6, 8⟩), [12, 2, 0, 18, 62], ⟨areaIndex (0, 1, 6), true, ((mkRat (27701) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 8⟩), [2, 16, 76, 17, 63], ⟨areaIndex (0, 1, 5), true, ((mkRat (129041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 6⟩), [9, 16, 10, 12, 72], ⟨areaIndex (0, 4, 5), true, ((mkRat (56691) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [9, 17, 11, 78, 62], ⟨areaIndex (0, 3, 5), true, ((mkRat (144233) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 18, 11, 12, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (42323) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [14, 16, 12, 17, 63], ⟨areaIndex (0, 4, 5), true, ((mkRat (63093) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [13, 17, 81, 19, 62], ⟨areaIndex (0, 5, 7), true, ((mkRat (46701) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 7, 8, 9⟩), [14, 20, 15, 19, 61], ⟨areaIndex (0, 8, 9), true, ((mkRat (136027) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [23, 31, 25, 29, 66], ⟨areaIndex (1, 4, 7), true, ((mkRat (52653) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [26, 30, 24, 31, 65], ⟨areaIndex (1, 6, 8), true, ((mkRat (9391) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [35, 75, 25, 3, 59], ⟨areaIndex (1, 2, 3), true, ((mkRat (134041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [41, 11, 44, 9, 70], ⟨areaIndex (0, 3, 9), true, ((mkRat (6331) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [35, 26, 42, 86, 65], ⟨areaIndex (2, 3, 8), true, ((mkRat (98807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 81, 45, 9, 68], ⟨areaIndex (0, 4, 6), true, ((mkRat (9239) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [40, 14, 47, 9, 61], ⟨areaIndex (3, 4, 8), true, ((mkRat (4547) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [47, 15, 48, 14, 61], ⟨areaIndex (4, 8, 9), true, ((mkRat (136027) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [42, 84, 47, 25, 69], ⟨areaIndex (1, 7, 8), true, ((mkRat (105567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 6⟩), [29, 18, 85, 14, 56], ⟨areaIndex (4, 6, 8), true, ((mkRat (107393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [47, 83, 14, 51, 74], ⟨areaIndex (0, 7, 8), true, ((mkRat (9311) 62500))⟩⟩,
    ⟨.relation (.six 0 1 4 5 6 8), [45, 2, 49, 0, 93, 77, 71], ⟨areaIndex (0, 1, 6), true, ((mkRat (73079) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [86, 81, 33, 0, 21, 9, 57], ⟨areaIndex (1, 3, 5), true, ((mkRat (59309) 500000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 6 7), [24, 82, 30, 79, 25, 16, 73], ⟨areaIndex (0, 1, 5), true, ((mkRat (4563) 31250))⟩⟩,
    ⟨.relation (.six 0 5 1 3 7 8), [25, 17, 42, 97, 92, 79, 66], ⟨areaIndex (0, 5, 7), true, ((mkRat (13579) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 6 8), [16, 26, 18, 96, 17, 24, 53], ⟨areaIndex (5, 6, 8), true, ((mkRat (110319) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 27, 32, 97, 9, 21, 57], ⟨areaIndex (1, 3, 5), true, ((mkRat (4983) 40000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [47, 95, 94, 28, 14, 30, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (96937) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 0 4 6 8), [89, 92, 18, 84, 14, 30, 55], ⟨areaIndex (4, 6, 8), true, ((mkRat (22737) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [94, 41, 51, 9, 20, 90, 69], ⟨areaIndex (0, 8, 9), true, ((mkRat (175313) 1000000))⟩⟩,
    ⟨.relation (.six 4 5 0 1 6 8), [101, 81, 18, 27, 2, 45, 71], ⟨areaIndex (0, 1, 6), true, ((mkRat (21559) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 4 8), [0, 99, 29, 16, 2, 45, 62], ⟨areaIndex (1, 5, 6), true, ((mkRat (51093) 500000))⟩⟩,
    ⟨.relation (.six 5 6 1 2 3 8), [86, 99, 88, 105, 26, 37, 64], ⟨areaIndex (3, 5, 6), true, ((mkRat (99559) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 1 3 7 8), [25, 99, 42, 105, 92, 106, 66], ⟨areaIndex (5, 6, 7), true, ((mkRat (28097) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 51, 90, 20, 14, 43, 60], ⟨areaIndex (4, 7, 9), true, ((mkRat (188729) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [39, 58, 89], ⟨areaIndex (0, 3, 6), false, ((mkRat (749329) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [43, 87, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (13771) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [44, 87, 103], ⟨areaIndex (0, 3, 8), true, ((mkRat (106647) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [98, 16, 107], ⟨areaIndex (0, 6, 7), true, ((mkRat (15701) 50000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [17, 16, 99], ⟨areaIndex (0, 6, 8), true, ((mkRat (296319) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [105, 101, 99], ⟨areaIndex (1, 5, 8), true, ((mkRat (154721) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 44, 91], ⟨areaIndex (3, 4, 8), true, ((mkRat (322027) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [45, 102, 99], ⟨areaIndex (4, 5, 8), true, ((mkRat (79251) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [52, 21, 5, 97, 80, 24, 34], ⟨areaIndex (3, 5, 6), true, ((mkRat (23803) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [55, 30, 112, 104, 14, 29, 47], ⟨areaIndex (4, 6, 8), true, ((mkRat (75507) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 2, 7, false⟩, [56, 114, 17, 97, 7, 22, 38], ⟨areaIndex (2, 5, 7), true, ((mkRat (164673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 3, 7, false⟩, [56, 101, 113, 104, 110, 25, 42], ⟨areaIndex (3, 6, 7), true, ((mkRat (829) 2500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 0, 4, true⟩, [109, 117, 16, 79, 9, 89], ⟨areaIndex (0, 4, 5), true, ((mkRat (138589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [109, 117, 16, 79, 0, 23, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (29021) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [59, 43, 20, 87, 14, 115, 47], ⟨areaIndex (4, 8, 9), true, ((mkRat (190443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [62, 116, 17, 121, 9, 111], ⟨areaIndex (0, 3, 5), true, ((mkRat (173449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 9, false⟩, [62, 116, 17, 121, 15, 103], ⟨areaIndex (0, 5, 9), true, ((mkRat (108783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 2, 3, false⟩, [62, 116, 17, 121, 3, 32, 88], ⟨areaIndex (2, 3, 5), true, ((mkRat (100819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 4, 8, false⟩, [62, 116, 17, 121, 62], ⟨areaIndex (4, 5, 8), false, ((mkRat (117013) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 4, false⟩, [62, 118, 113, 89, 62], ⟨areaIndex (0, 4, 6), false, ((mkRat (369321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 0, 8, true⟩, [62, 118, 113, 89, 62], ⟨areaIndex (0, 6, 8), false, ((mkRat (64727) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [62, 118, 113, 89, 3, 32, 88], ⟨areaIndex (2, 3, 6), true, ((mkRat (57913) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 1, true⟩, [129, 99, 17, 16, 104, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (77809) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 2, false⟩, [129, 99, 17, 16, 6, 8], ⟨areaIndex (0, 2, 5), true, ((mkRat (46921) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 4, true⟩, [129, 99, 17, 16, 89, 14], ⟨areaIndex (0, 4, 5), true, ((mkRat (151191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [65, 120, 30, 24, 21, 126, 119], ⟨areaIndex (2, 5, 6), true, ((mkRat (20497) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [68, 45, 117, 39, 9, 133], ⟨areaIndex (0, 4, 6), true, ((mkRat (151471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [70, 123, 44, 41, 9, 111], ⟨areaIndex (0, 3, 9), true, ((mkRat (173543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, false⟩, [70, 123, 44, 41, 58, 62], ⟨areaIndex (0, 4, 9), false, ((mkRat (167293) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 1, true⟩, [127, 99, 118, 45, 0, 131, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (40939) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 1, 0, 2, 3), true, ((mkRat (833) 1000), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 1, 7) false [5, 6]), ((mkRat (347) 500))⟩, ⟨.seed (.cost (0, 1, 2) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 3, 7) true [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (1, 2, 7) true .box), ((mkRat (58332386089) 62500000000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 2, 3) true .box), ((mkRat (37831711409) 50000000000))⟩⟩) ⟨areaIndex (1, 3, 7), areaIndex (2, 3, 7), areaIndex (1, 2, 7), (mkRat (110889) 40000)⟩, [25, 67], ⟨areaIndex (1, 2, 7), true, ((mkRat (567307) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [100, 124, 131], ⟨areaIndex (0, 1, 3), true, ((mkRat (226821) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [134, 132, 16], ⟨areaIndex (0, 2, 6), true, ((mkRat (289327) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [43, 136, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (359543) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [44, 136, 103], ⟨areaIndex (0, 3, 8), true, ((mkRat (6904) 15625))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [62, 133, 17], ⟨areaIndex (4, 5, 8), false, ((mkRat (572463) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [62, 118, 135], ⟨areaIndex (0, 6, 8), false, ((mkRat (514169) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 9) 5), [125, 16, 50], ⟨areaIndex (0, 6, 9), true, ((mkRat (294783) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 44, 123], ⟨areaIndex (3, 4, 8), true, ((mkRat (376443) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 8⟩), [2, 16, 138, 17, 145], ⟨areaIndex (0, 1, 5), true, ((mkRat (3251) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [3, 13, 4, 142, 58], ⟨areaIndex (0, 2, 7), true, ((mkRat (198481) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 8⟩), [8, 16, 141, 17, 145], ⟨areaIndex (0, 2, 5), true, ((mkRat (12047) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [9, 17, 143, 133, 62], ⟨areaIndex (0, 3, 5), true, ((mkRat (182859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 113, 143, 135, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (201971) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [14, 16, 135, 17, 145], ⟨areaIndex (0, 4, 5), true, ((mkRat (38231) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 7, 8, 9⟩), [14, 20, 15, 94, 61], ⟨areaIndex (0, 8, 9), true, ((mkRat (44241) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [23, 92, 25, 29, 66], ⟨areaIndex (1, 4, 7), true, ((mkRat (54693) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [35, 140, 25, 3, 59], ⟨areaIndex (1, 2, 3), true, ((mkRat (13473) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [41, 143, 44, 9, 70], ⟨areaIndex (0, 3, 9), true, ((mkRat (175559) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [35, 26, 42, 156, 65], ⟨areaIndex (2, 3, 8), true, ((mkRat (98889) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 5, 6, 8⟩), [45, 14, 118, 153, 144], ⟨areaIndex (0, 4, 6), true, ((mkRat (30617) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [47, 15, 108, 14, 61], ⟨areaIndex (4, 8, 9), true, ((mkRat (206037) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 5⟩), [39, 16, 45, 152, 128], ⟨areaIndex (3, 5, 6), true, ((mkRat (7821) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 5, 9⟩), [45, 146, 46, 16, 128], ⟨areaIndex (5, 6, 9), true, ((mkRat (6103) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [42, 155, 47, 25, 69], ⟨areaIndex (1, 7, 8), true, ((mkRat (53053) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [47, 154, 14, 51, 74], ⟨areaIndex (0, 7, 8), true, ((mkRat (156323) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 7 8), [25, 17, 42, 148, 163, 151, 66], ⟨areaIndex (0, 5, 7), true, ((mkRat (57641) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 6 8), [16, 26, 113, 100, 17, 24, 53], ⟨areaIndex (5, 6, 8), true, ((mkRat (28571) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 122, 32, 148, 9, 21, 57], ⟨areaIndex (1, 3, 5), true, ((mkRat (32427) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [47, 138, 164, 28, 14, 30, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (51697) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [23, 150, 9, 21, 0, 126, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (61651) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [164, 41, 51, 9, 20, 147, 69], ⟨areaIndex (0, 8, 9), true, ((mkRat (187567) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 4 8), [0, 166, 29, 16, 2, 45, 62], ⟨areaIndex (1, 5, 6), true, ((mkRat (102637) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 1 3 7 8), [25, 166, 42, 171, 163, 161, 66], ⟨areaIndex (5, 6, 7), true, ((mkRat (5943) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 51, 147, 20, 14, 43, 60], ⟨areaIndex (4, 7, 9), true, ((mkRat (197341) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [134, 150, 16], ⟨areaIndex (0, 2, 6), true, ((mkRat (291861) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [39, 58, 159], ⟨areaIndex (0, 3, 6), false, ((mkRat (186017) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [43, 157, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (361559) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [44, 157, 170], ⟨areaIndex (0, 3, 8), true, ((mkRat (228063) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [62, 153, 17], ⟨areaIndex (4, 5, 8), false, ((mkRat (57073) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [118, 62, 159], ⟨areaIndex (0, 6, 8), false, ((mkRat (102511) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [165, 16, 172], ⟨areaIndex (0, 6, 7), true, ((mkRat (163571) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [17, 16, 166], ⟨areaIndex (0, 6, 8), true, ((mkRat (75071) 250000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [171, 168, 166], ⟨areaIndex (1, 5, 8), true, ((mkRat (64063) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 44, 160], ⟨areaIndex (3, 4, 8), true, ((mkRat (392037) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [45, 118, 166], ⟨areaIndex (4, 5, 8), true, ((mkRat (179149) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [45, 46, 162], ⟨areaIndex (4, 5, 9), true, ((mkRat (4432) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [52, 21, 150, 148, 152, 24, 130], ⟨areaIndex (3, 5, 6), true, ((mkRat (32541) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 2, 7, false⟩, [56, 182, 17, 148, 149, 139, 38], ⟨areaIndex (2, 5, 7), true, ((mkRat (184809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 3, 7, false⟩, [56, 168, 181, 138, 176, 25, 42], ⟨areaIndex (3, 6, 7), true, ((mkRat (338427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [175, 186, 16, 151, 0, 23, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (116247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [62, 184, 17, 153, 9, 177], ⟨areaIndex (0, 3, 5), true, ((mkRat (186469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [62, 184, 17, 153, 62], ⟨areaIndex (0, 4, 5), false, ((mkRat (91339) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 9, false⟩, [62, 184, 17, 153, 15, 170], ⟨areaIndex (0, 5, 9), true, ((mkRat (22831) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [62, 184, 17, 153, 58, 183], ⟨areaIndex (3, 4, 5), false, ((mkRat (618571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [62, 118, 181, 159, 3, 32, 158], ⟨areaIndex (2, 3, 6), true, ((mkRat (11617) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [137, 185, 192, 153, 3, 32, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (10119) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 1, true⟩, [179, 166, 17, 16, 138, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (81531) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 2, false⟩, [179, 166, 17, 16, 174, 8], ⟨areaIndex (0, 2, 5), true, ((mkRat (97139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 4, true⟩, [179, 166, 17, 16, 159, 14], ⟨areaIndex (0, 4, 5), true, ((mkRat (76849) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [65, 188, 30, 24, 21, 195, 187], ⟨areaIndex (2, 5, 6), true, ((mkRat (26233) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [193, 45, 186, 39, 9, 198], ⟨areaIndex (0, 4, 6), true, ((mkRat (6261) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [70, 160, 44, 41, 9, 177], ⟨areaIndex (0, 3, 9), true, ((mkRat (44361) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 1, true⟩, [178, 166, 118, 45, 0, 196, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (20947) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [167, 190, 196], ⟨areaIndex (0, 1, 3), true, ((mkRat (479239) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [169, 197, 198], ⟨areaIndex (0, 2, 4), true, ((mkRat (374139) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [199, 197, 16], ⟨areaIndex (0, 2, 6), true, ((mkRat (295071) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [43, 201, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (90861) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [44, 201, 170], ⟨areaIndex (0, 3, 8), true, ((mkRat (458011) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [62, 118, 200], ⟨areaIndex (0, 6, 8), false, ((mkRat (101823) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 8⟩), [2, 16, 202, 17, 208], ⟨areaIndex (0, 1, 5), true, ((mkRat (41259) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [3, 13, 204, 206, 58], ⟨areaIndex (0, 2, 7), true, ((mkRat (101257) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 8⟩), [8, 16, 205, 17, 208], ⟨areaIndex (0, 2, 5), true, ((mkRat (49191) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [9, 17, 207, 198, 62], ⟨areaIndex (0, 3, 5), true, ((mkRat (23407) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 181, 207, 200, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (207041) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [14, 16, 200, 17, 208], ⟨areaIndex (0, 4, 5), true, ((mkRat (31073) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [15, 17, 214, 170, 62], ⟨areaIndex (0, 5, 9), true, ((mkRat (28679) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [23, 163, 25, 29, 66], ⟨areaIndex (1, 4, 7), true, ((mkRat (109561) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [35, 203, 25, 3, 59], ⟨areaIndex (1, 2, 3), true, ((mkRat (27547) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [41, 207, 44, 9, 70], ⟨areaIndex (0, 3, 9), true, ((mkRat (177693) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [35, 26, 42, 217, 65], ⟨areaIndex (2, 3, 8), true, ((mkRat (6203) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 214, 45, 9, 193], ⟨areaIndex (0, 4, 6), true, ((mkRat (6271) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [47, 15, 173, 14, 61], ⟨areaIndex (4, 8, 9), true, ((mkRat (42467) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 9⟩), [185, 16, 45, 215, 191], ⟨areaIndex (5, 6, 9), true, ((mkRat (50701) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [42, 216, 47, 25, 69], ⟨areaIndex (1, 7, 8), true, ((mkRat (106129) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [47, 170, 14, 51, 74], ⟨areaIndex (0, 7, 8), true, ((mkRat (79113) 500000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 7 8), [25, 17, 42, 209, 223, 212, 66], ⟨areaIndex (0, 5, 7), true, ((mkRat (116099) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 6 7), [16, 25, 180, 167, 225, 24, 53], ⟨areaIndex (5, 6, 7), true, ((mkRat (61121) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 6 8), [16, 26, 181, 167, 17, 24, 53], ⟨areaIndex (5, 6, 8), true, ((mkRat (29099) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 189, 32, 209, 9, 21, 57], ⟨areaIndex (1, 3, 5), true, ((mkRat (65071) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [47, 202, 224, 28, 14, 30, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (6503) 62500))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [23, 211, 9, 21, 0, 195, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (123919) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [224, 41, 51, 9, 20, 183, 69], ⟨areaIndex (0, 8, 9), true, ((mkRat (94939) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 4 8), [0, 227, 29, 16, 2, 45, 62], ⟨areaIndex (1, 5, 6), true, ((mkRat (51439) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 51, 183, 20, 14, 43, 60], ⟨areaIndex (4, 7, 9), true, ((mkRat (198913) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [199, 211, 16], ⟨areaIndex (0, 2, 6), true, ((mkRat (148157) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [39, 58, 220], ⟨areaIndex (0, 3, 6), false, ((mkRat (370189) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [183, 9, 62], ⟨areaIndex (0, 3, 8), true, ((mkRat (462781) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [43, 218, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (363693) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [62, 214, 17], ⟨areaIndex (4, 5, 8), false, ((mkRat (568289) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [118, 62, 220], ⟨areaIndex (0, 6, 8), false, ((mkRat (101773) 200000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [225, 16, 226], ⟨areaIndex (0, 6, 7), true, ((mkRat (331341) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [17, 16, 227], ⟨areaIndex (0, 6, 8), true, ((mkRat (75599) 250000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [232, 229, 227], ⟨areaIndex (1, 5, 8), true, ((mkRat (161661) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 44, 221], ⟨areaIndex (3, 4, 8), true, ((mkRat (79667) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [45, 118, 227], ⟨areaIndex (4, 5, 8), true, ((mkRat (36041) 100000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [45, 46, 222], ⟨areaIndex (4, 5, 9), true, ((mkRat (143701) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [52, 21, 211, 209, 213, 24, 194], ⟨areaIndex (3, 5, 6), true, ((mkRat (16421) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 2, 7, false⟩, [56, 242, 17, 209, 210, 139, 38], ⟨areaIndex (2, 5, 7), true, ((mkRat (1167) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 3, 7, false⟩, [56, 229, 241, 202, 237, 25, 42], ⟨areaIndex (3, 6, 7), true, ((mkRat (340391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [235, 246, 16, 212, 0, 23, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (116363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [62, 244, 17, 214, 9, 236], ⟨areaIndex (0, 3, 5), true, ((mkRat (94549) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [62, 244, 17, 214, 62], ⟨areaIndex (0, 4, 5), false, ((mkRat (90811) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 9, false⟩, [62, 244, 17, 214, 15, 231], ⟨areaIndex (0, 5, 9), true, ((mkRat (23031) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [62, 244, 17, 214, 58, 243], ⟨areaIndex (3, 4, 5), false, ((mkRat (613241) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [62, 118, 241, 220, 3, 32, 219], ⟨areaIndex (2, 3, 6), true, ((mkRat (116421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [137, 245, 252, 214, 3, 32, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (101261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 1, true⟩, [239, 227, 17, 16, 202, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (165117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 2, false⟩, [239, 227, 17, 16, 234, 8], ⟨areaIndex (0, 2, 5), true, ((mkRat (98657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 4, true⟩, [239, 227, 17, 16, 220, 14], ⟨areaIndex (0, 4, 5), true, ((mkRat (155487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [65, 248, 30, 24, 21, 255, 247], ⟨areaIndex (2, 5, 6), true, ((mkRat (105169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [253, 45, 246, 39, 9, 258], ⟨areaIndex (0, 4, 6), true, ((mkRat (39539) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [70, 221, 44, 41, 9, 236], ⟨areaIndex (0, 3, 9), true, ((mkRat (178323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 1, true⟩, [238, 227, 118, 45, 0, 256, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (210517) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [228, 250, 256], ⟨areaIndex (0, 1, 3), true, ((mkRat (484357) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [230, 257, 258], ⟨areaIndex (0, 2, 4), true, ((mkRat (378063) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [259, 257, 16], ⟨areaIndex (0, 2, 6), true, ((mkRat (148413) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [43, 261, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (364323) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [62, 118, 260], ⟨areaIndex (0, 6, 8), false, ((mkRat (126871) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 8⟩), [2, 16, 262, 17, 267], ⟨areaIndex (0, 1, 5), true, ((mkRat (165759) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [3, 13, 264, 266, 58], ⟨areaIndex (0, 2, 7), true, ((mkRat (20429) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 8⟩), [8, 16, 265, 17, 267], ⟨areaIndex (0, 2, 5), true, ((mkRat (4951) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [9, 17, 236, 258, 62], ⟨areaIndex (0, 3, 5), true, ((mkRat (189167) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 241, 236, 260, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (83643) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [14, 16, 260, 17, 267], ⟨areaIndex (0, 4, 5), true, ((mkRat (156163) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [15, 17, 273, 231, 62], ⟨areaIndex (0, 5, 9), true, ((mkRat (115341) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [23, 223, 25, 29, 66], ⟨areaIndex (1, 4, 7), true, ((mkRat (1712) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [35, 263, 25, 3, 59], ⟨areaIndex (1, 2, 3), true, ((mkRat (4323) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [35, 26, 42, 276, 65], ⟨areaIndex (2, 3, 8), true, ((mkRat (2483) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 273, 45, 9, 253], ⟨areaIndex (0, 4, 6), true, ((mkRat (158259) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [47, 15, 233, 14, 61], ⟨areaIndex (4, 8, 9), true, ((mkRat (42697) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 9⟩), [245, 16, 45, 274, 251], ⟨areaIndex (5, 6, 9), true, ((mkRat (12889) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [42, 275, 47, 25, 69], ⟨areaIndex (1, 7, 8), true, ((mkRat (10613) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [47, 231, 14, 51, 74], ⟨areaIndex (0, 7, 8), true, ((mkRat (158641) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 7 8), [25, 17, 42, 268, 281, 271, 66], ⟨areaIndex (0, 5, 7), true, ((mkRat (116413) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 6 7), [16, 25, 240, 228, 283, 24, 53], ⟨areaIndex (5, 6, 7), true, ((mkRat (122987) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 6 8), [16, 26, 241, 228, 17, 24, 53], ⟨areaIndex (5, 6, 8), true, ((mkRat (116817) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 249, 32, 268, 9, 21, 57], ⟨areaIndex (1, 3, 5), true, ((mkRat (5211) 40000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [47, 262, 282, 28, 14, 30, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (1628) 15625))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [23, 270, 9, 21, 0, 255, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (12411) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [282, 41, 51, 9, 20, 243, 69], ⟨areaIndex (0, 8, 9), true, ((mkRat (47691) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 4 8), [0, 285, 29, 16, 2, 45, 62], ⟨areaIndex (1, 5, 6), true, ((mkRat (51463) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 51, 243, 20, 14, 43, 60], ⟨areaIndex (4, 7, 9), true, ((mkRat (199547) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [259, 270, 16], ⟨areaIndex (0, 2, 6), true, ((mkRat (297189) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [39, 58, 278], ⟨areaIndex (0, 3, 6), false, ((mkRat (369447) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [243, 9, 62], ⟨areaIndex (0, 3, 8), true, ((mkRat (469079) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [62, 273, 17], ⟨areaIndex (4, 5, 8), false, ((mkRat (567491) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [118, 62, 278], ⟨areaIndex (0, 6, 8), false, ((mkRat (507381) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [283, 16, 284], ⟨areaIndex (0, 6, 7), true, ((mkRat (831) 2500))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [17, 16, 285], ⟨areaIndex (0, 6, 8), true, ((mkRat (302817) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [290, 287, 285], ⟨areaIndex (1, 5, 8), true, ((mkRat (64787) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 44, 279], ⟨areaIndex (3, 4, 8), true, ((mkRat (79897) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [45, 118, 285], ⟨areaIndex (4, 5, 8), true, ((mkRat (360831) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [45, 46, 280], ⟨areaIndex (4, 5, 9), true, ((mkRat (36139) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [52, 21, 270, 268, 272, 24, 254], ⟨areaIndex (3, 5, 6), true, ((mkRat (4121) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 2, 7, false⟩, [56, 299, 17, 268, 269, 139, 38], ⟨areaIndex (2, 5, 7), true, ((mkRat (187477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 3, 7, false⟩, [56, 287, 298, 262, 266, 25, 42], ⟨areaIndex (3, 6, 7), true, ((mkRat (340813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [293, 303, 16, 271, 0, 23, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (11641) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [62, 301, 17, 273, 9, 294], ⟨areaIndex (0, 3, 5), true, ((mkRat (38151) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [62, 301, 17, 273, 62], ⟨areaIndex (0, 4, 5), false, ((mkRat (362823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 9, false⟩, [62, 301, 17, 273, 15, 289], ⟨areaIndex (0, 5, 9), true, ((mkRat (11551) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [62, 301, 17, 273, 58, 300], ⟨areaIndex (3, 4, 5), false, ((mkRat (38229) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [62, 118, 298, 278, 3, 32, 277], ⟨areaIndex (2, 3, 6), true, ((mkRat (116477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [137, 302, 309, 273, 3, 32, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (101287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 1, true⟩, [296, 285, 17, 16, 262, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (5181) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 2, false⟩, [296, 285, 17, 16, 292, 8], ⟨areaIndex (0, 2, 5), true, ((mkRat (49553) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 4, true⟩, [296, 285, 17, 16, 278, 14], ⟨areaIndex (0, 4, 5), true, ((mkRat (78107) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [65, 305, 30, 24, 21, 312, 304], ⟨areaIndex (2, 5, 6), true, ((mkRat (52631) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [310, 45, 303, 39, 9, 315], ⟨areaIndex (0, 4, 6), true, ((mkRat (6347) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [70, 279, 44, 41, 9, 294], ⟨areaIndex (0, 3, 9), true, ((mkRat (35831) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 1, true⟩, [295, 285, 118, 45, 0, 313, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (210861) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [286, 307, 313], ⟨areaIndex (0, 1, 3), true, ((mkRat (243411) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [288, 314, 315], ⟨areaIndex (0, 2, 4), true, ((mkRat (37943) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [316, 314, 16], ⟨areaIndex (0, 2, 6), true, ((mkRat (37171) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [43, 318, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (73031) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [62, 118, 317], ⟨areaIndex (0, 6, 8), false, ((mkRat (101393) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 8⟩), [2, 16, 319, 17, 324], ⟨areaIndex (0, 1, 5), true, ((mkRat (165991) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [3, 13, 321, 323, 58], ⟨areaIndex (0, 2, 7), true, ((mkRat (25639) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [3, 14, 321, 294, 58], ⟨areaIndex (0, 2, 8), true, ((mkRat (30617) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 8⟩), [327, 16, 322, 17, 324], ⟨areaIndex (0, 2, 5), true, ((mkRat (49741) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [9, 17, 294, 315, 62], ⟨areaIndex (0, 3, 5), true, ((mkRat (2981) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 298, 294, 317, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (42019) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [14, 16, 317, 17, 324], ⟨areaIndex (0, 4, 5), true, ((mkRat (78209) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [15, 17, 331, 289, 62], ⟨areaIndex (0, 5, 9), true, ((mkRat (11557) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [23, 281, 25, 29, 66], ⟨areaIndex (1, 4, 7), true, ((mkRat (109569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [35, 320, 25, 3, 59], ⟨areaIndex (1, 2, 3), true, ((mkRat (1109) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [35, 26, 42, 334, 65], ⟨areaIndex (2, 3, 8), true, ((mkRat (49677) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 331, 45, 9, 310], ⟨areaIndex (0, 4, 6), true, ((mkRat (79353) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [47, 15, 291, 14, 61], ⟨areaIndex (4, 8, 9), true, ((mkRat (53487) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 9⟩), [302, 16, 45, 332, 308], ⟨areaIndex (5, 6, 9), true, ((mkRat (103729) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [47, 289, 14, 51, 74], ⟨areaIndex (0, 7, 8), true, ((mkRat (397) 2500))⟩⟩,
    ⟨.relation (.six 0 5 1 3 7 8), [25, 17, 42, 325, 281, 329, 66], ⟨areaIndex (0, 5, 7), true, ((mkRat (58319) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 6 7), [16, 25, 297, 286, 340, 24, 53], ⟨areaIndex (5, 6, 7), true, ((mkRat (61599) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 6 8), [16, 26, 298, 286, 17, 24, 53], ⟨areaIndex (5, 6, 8), true, ((mkRat (29229) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 306, 32, 325, 9, 21, 57], ⟨areaIndex (1, 3, 5), true, ((mkRat (130319) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [47, 319, 339, 28, 14, 30, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (104241) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [23, 328, 9, 21, 0, 312, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (62123) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [339, 41, 51, 9, 20, 300, 69], ⟨areaIndex (0, 8, 9), true, ((mkRat (190937) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 4 8), [0, 342, 29, 16, 2, 45, 62], ⟨areaIndex (1, 5, 6), true, ((mkRat (102937) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 51, 300, 20, 14, 43, 60], ⟨areaIndex (4, 7, 9), true, ((mkRat (199663) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [316, 328, 16], ⟨areaIndex (0, 2, 6), true, ((mkRat (18609) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [39, 58, 336], ⟨areaIndex (0, 3, 6), false, ((mkRat (738447) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [300, 9, 62], ⟨areaIndex (0, 3, 8), true, ((mkRat (470229) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [62, 331, 17], ⟨areaIndex (4, 5, 8), false, ((mkRat (141809) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [118, 62, 336], ⟨areaIndex (0, 6, 8), false, ((mkRat (253467) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [340, 16, 341], ⟨areaIndex (0, 6, 7), true, ((mkRat (83209) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [17, 16, 342], ⟨areaIndex (0, 6, 8), true, ((mkRat (75729) 250000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [347, 344, 342], ⟨areaIndex (1, 5, 8), true, ((mkRat (162047) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 44, 337], ⟨areaIndex (3, 4, 8), true, ((mkRat (99987) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [45, 118, 342], ⟨areaIndex (4, 5, 8), true, ((mkRat (36093) 100000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [45, 46, 338], ⟨areaIndex (4, 5, 9), true, ((mkRat (289729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [52, 21, 328, 325, 330, 24, 311], ⟨areaIndex (3, 5, 6), true, ((mkRat (66049) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 2, 7, false⟩, [56, 356, 17, 325, 326, 139, 38], ⟨areaIndex (2, 5, 7), true, ((mkRat (46953) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 3, 7, false⟩, [56, 344, 355, 319, 323, 25, 42], ⟨areaIndex (3, 6, 7), true, ((mkRat (341001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [350, 360, 16, 329, 0, 23, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (14553) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [62, 358, 17, 331, 9, 351], ⟨areaIndex (0, 3, 5), true, ((mkRat (191121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [62, 358, 17, 331, 62], ⟨areaIndex (0, 4, 5), false, ((mkRat (90681) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 9, false⟩, [62, 358, 17, 331, 15, 346], ⟨areaIndex (0, 5, 9), true, ((mkRat (115603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [62, 358, 17, 331, 58, 357], ⟨areaIndex (3, 4, 5), false, ((mkRat (305571) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [62, 118, 355, 336, 3, 32, 335], ⟨areaIndex (2, 3, 6), true, ((mkRat (23299) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [137, 359, 366, 331, 3, 32, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (50647) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 1, true⟩, [353, 342, 17, 16, 319, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (83001) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 2, false⟩, [353, 342, 17, 16, 349, 327], ⟨areaIndex (0, 2, 5), true, ((mkRat (99557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 4, true⟩, [353, 342, 17, 16, 336, 14], ⟨areaIndex (0, 4, 5), true, ((mkRat (156433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [65, 362, 30, 24, 21, 369, 361], ⟨areaIndex (2, 5, 6), true, ((mkRat (105303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [367, 45, 360, 39, 9, 372], ⟨areaIndex (0, 4, 6), true, ((mkRat (39711) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [70, 337, 44, 41, 9, 351], ⟨areaIndex (0, 3, 9), true, ((mkRat (89653) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 1, true⟩, [352, 342, 118, 45, 0, 370, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (21097) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [343, 364, 370], ⟨areaIndex (0, 1, 3), true, ((mkRat (243721) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [345, 371, 372], ⟨areaIndex (0, 2, 4), true, ((mkRat (95059) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [373, 371, 16], ⟨areaIndex (0, 2, 6), true, ((mkRat (14893) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [43, 375, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (182653) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [62, 118, 374], ⟨areaIndex (0, 6, 8), false, ((mkRat (126699) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 8⟩), [2, 16, 376, 17, 381], ⟨areaIndex (0, 1, 5), true, ((mkRat (166067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [3, 13, 378, 380, 58], ⟨areaIndex (0, 2, 7), true, ((mkRat (205467) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [3, 14, 378, 351, 58], ⟨areaIndex (0, 2, 8), true, ((mkRat (768) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 8⟩), [384, 16, 379, 17, 381], ⟨areaIndex (0, 2, 5), true, ((mkRat (99757) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [9, 17, 351, 372, 62], ⟨areaIndex (0, 3, 5), true, ((mkRat (19113) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 355, 351, 374, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (420619) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [14, 16, 374, 17, 381], ⟨areaIndex (0, 4, 5), true, ((mkRat (156501) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [15, 17, 388, 346, 62], ⟨areaIndex (0, 5, 9), true, ((mkRat (57811) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [35, 377, 25, 3, 59], ⟨areaIndex (1, 2, 3), true, ((mkRat (69349) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [35, 26, 42, 390, 65], ⟨areaIndex (2, 3, 8), true, ((mkRat (99363) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 388, 45, 9, 367], ⟨areaIndex (0, 4, 6), true, ((mkRat (79427) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [47, 15, 348, 14, 61], ⟨areaIndex (4, 8, 9), true, ((mkRat (214033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 9⟩), [359, 16, 45, 389, 365], ⟨areaIndex (5, 6, 9), true, ((mkRat (103929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [47, 346, 14, 51, 74], ⟨areaIndex (0, 7, 8), true, ((mkRat (158831) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 7 8), [25, 17, 42, 382, 281, 386, 66], ⟨areaIndex (0, 5, 7), true, ((mkRat (116689) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 6 7), [16, 25, 354, 343, 396, 24, 53], ⟨areaIndex (5, 6, 7), true, ((mkRat (123277) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 6 8), [16, 26, 355, 343, 17, 24, 53], ⟨areaIndex (5, 6, 8), true, ((mkRat (116943) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 363, 32, 382, 9, 21, 57], ⟨areaIndex (1, 3, 5), true, ((mkRat (130333) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [47, 376, 395, 28, 14, 30, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (20851) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [23, 385, 9, 21, 0, 369, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (124327) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [395, 41, 51, 9, 20, 357, 69], ⟨areaIndex (0, 8, 9), true, ((mkRat (191003) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 4 8), [0, 398, 29, 16, 2, 45, 62], ⟨areaIndex (1, 5, 6), true, ((mkRat (5147) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 51, 357, 20, 14, 43, 60], ⟨areaIndex (4, 7, 9), true, ((mkRat (19971) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [373, 385, 16], ⟨areaIndex (0, 2, 6), true, ((mkRat (14903) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [39, 58, 392], ⟨areaIndex (0, 3, 6), false, ((mkRat (738299) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [357, 9, 62], ⟨areaIndex (0, 3, 8), true, ((mkRat (117673) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [62, 388, 17], ⟨areaIndex (4, 5, 8), false, ((mkRat (567153) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [118, 62, 392], ⟨areaIndex (0, 6, 8), false, ((mkRat (253393) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [396, 16, 397], ⟨areaIndex (0, 6, 7), true, ((mkRat (166483) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [17, 16, 398], ⟨areaIndex (0, 6, 8), true, ((mkRat (302943) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [403, 400, 398], ⟨areaIndex (1, 5, 8), true, ((mkRat (162069) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 44, 393], ⟨areaIndex (3, 4, 8), true, ((mkRat (400033) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [45, 118, 398], ⟨areaIndex (4, 5, 8), true, ((mkRat (360957) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [45, 46, 394], ⟨areaIndex (4, 5, 9), true, ((mkRat (289929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [52, 21, 385, 382, 387, 24, 368], ⟨areaIndex (3, 5, 6), true, ((mkRat (132149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 2, 7, false⟩, [56, 412, 17, 382, 383, 139, 38], ⟨areaIndex (2, 5, 7), true, ((mkRat (187953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 3, 7, false⟩, [56, 400, 411, 376, 380, 25, 42], ⟨areaIndex (3, 6, 7), true, ((mkRat (341043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [406, 416, 16, 386, 0, 23, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (116429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [62, 414, 17, 388, 9, 407], ⟨areaIndex (0, 3, 5), true, ((mkRat (95629) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [62, 414, 17, 388, 62], ⟨areaIndex (0, 4, 5), false, ((mkRat (362697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 9, false⟩, [62, 414, 17, 388, 15, 402], ⟨areaIndex (0, 5, 9), true, ((mkRat (23127) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [62, 414, 17, 388, 58, 413], ⟨areaIndex (3, 4, 5), false, ((mkRat (76373) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [62, 118, 411, 392, 3, 32, 391], ⟨areaIndex (2, 3, 6), true, ((mkRat (116499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [137, 415, 422, 388, 3, 32, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (6331) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 1, true⟩, [409, 398, 17, 16, 376, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (16607) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 2, false⟩, [409, 398, 17, 16, 405, 384], ⟨areaIndex (0, 2, 5), true, ((mkRat (24949) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 4, true⟩, [409, 398, 17, 16, 392, 14], ⟨areaIndex (0, 4, 5), true, ((mkRat (78253) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [65, 418, 30, 24, 21, 425, 417], ⟨areaIndex (2, 5, 6), true, ((mkRat (2633) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [423, 45, 416, 39, 9, 428], ⟨areaIndex (0, 4, 6), true, ((mkRat (9931) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [70, 393, 44, 41, 9, 407], ⟨areaIndex (0, 3, 9), true, ((mkRat (22421) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 1, true⟩, [408, 398, 118, 45, 0, 426, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (105503) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [399, 420, 426], ⟨areaIndex (0, 1, 3), true, ((mkRat (487661) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [401, 427, 428], ⟨areaIndex (0, 2, 4), true, ((mkRat (380629) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [429, 427, 16], ⟨areaIndex (0, 2, 6), true, ((mkRat (74529) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [43, 431, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (45671) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [62, 118, 430], ⟨areaIndex (0, 6, 8), false, ((mkRat (63343) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 8⟩), [2, 16, 432, 17, 437], ⟨areaIndex (0, 1, 5), true, ((mkRat (16609) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [3, 13, 434, 436, 58], ⟨areaIndex (0, 2, 7), true, ((mkRat (51409) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [3, 14, 434, 407, 58], ⟨areaIndex (0, 2, 8), true, ((mkRat (61531) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 8⟩), [440, 16, 435, 17, 437], ⟨areaIndex (0, 2, 5), true, ((mkRat (99881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [9, 17, 407, 428, 62], ⟨areaIndex (0, 3, 5), true, ((mkRat (191261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 411, 407, 430, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (13149) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [14, 16, 430, 17, 437], ⟨areaIndex (0, 4, 5), true, ((mkRat (156527) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [15, 17, 444, 402, 62], ⟨areaIndex (0, 5, 9), true, ((mkRat (115641) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 7⟩), [35, 433, 25, 3, 59], ⟨areaIndex (1, 2, 3), true, ((mkRat (34681) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [35, 26, 42, 446, 65], ⟨areaIndex (2, 3, 8), true, ((mkRat (49683) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 444, 45, 9, 423], ⟨areaIndex (0, 4, 6), true, ((mkRat (158899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [47, 15, 404, 14, 61], ⟨areaIndex (4, 8, 9), true, ((mkRat (214067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 9⟩), [415, 16, 45, 445, 421], ⟨areaIndex (5, 6, 9), true, ((mkRat (103993) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [47, 402, 14, 51, 74], ⟨areaIndex (0, 7, 8), true, ((mkRat (158843) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 7 8), [25, 17, 42, 438, 281, 442, 66], ⟨areaIndex (0, 5, 7), true, ((mkRat (29177) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 6 7), [16, 25, 410, 399, 452, 24, 53], ⟨areaIndex (5, 6, 7), true, ((mkRat (123301) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 6 8), [16, 26, 411, 399, 17, 24, 53], ⟨areaIndex (5, 6, 8), true, ((mkRat (116951) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 419, 32, 438, 9, 21, 57], ⟨areaIndex (1, 3, 5), true, ((mkRat (130337) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [47, 432, 451, 28, 14, 30, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (104259) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [23, 441, 9, 21, 0, 425, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (124363) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [451, 41, 51, 9, 20, 413, 69], ⟨areaIndex (0, 8, 9), true, ((mkRat (38203) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 4 8), [0, 454, 29, 16, 2, 45, 62], ⟨areaIndex (1, 5, 6), true, ((mkRat (102941) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 51, 413, 20, 14, 43, 60], ⟨areaIndex (4, 7, 9), true, ((mkRat (199719) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [429, 441, 16], ⟨areaIndex (0, 2, 6), true, ((mkRat (298201) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [39, 58, 448], ⟨areaIndex (0, 3, 6), false, ((mkRat (369127) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [413, 9, 62], ⟨areaIndex (0, 3, 8), true, ((mkRat (470777) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [62, 444, 17], ⟨areaIndex (4, 5, 8), false, ((mkRat (567127) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [118, 62, 448], ⟨areaIndex (0, 6, 8), false, ((mkRat (506741) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [452, 16, 453], ⟨areaIndex (0, 6, 7), true, ((mkRat (333009) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [17, 16, 454], ⟨areaIndex (0, 6, 8), true, ((mkRat (302951) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [459, 456, 454], ⟨areaIndex (1, 5, 8), true, ((mkRat (324151) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 44, 449], ⟨areaIndex (3, 4, 8), true, ((mkRat (400067) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [45, 118, 454], ⟨areaIndex (4, 5, 8), true, ((mkRat (72193) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [45, 46, 450], ⟨areaIndex (4, 5, 9), true, ((mkRat (289993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [52, 21, 441, 438, 443, 24, 424], ⟨areaIndex (3, 5, 6), true, ((mkRat (66083) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 2, 7, false⟩, [56, 468, 17, 438, 439, 139, 38], ⟨areaIndex (2, 5, 7), true, ((mkRat (188019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 3, 7, false⟩, [56, 456, 467, 432, 436, 25, 42], ⟨areaIndex (3, 6, 7), true, ((mkRat (170529) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 6), 5, 1, 4, true⟩, [462, 472, 16, 442, 0, 23, 28], ⟨areaIndex (1, 4, 5), true, ((mkRat (11643) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 4, false⟩, [62, 470, 17, 444, 62], ⟨areaIndex (0, 4, 5), false, ((mkRat (362689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [62, 470, 17, 444, 58, 469], ⟨areaIndex (3, 4, 5), false, ((mkRat (610933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 2, 3, false⟩, [62, 118, 467, 448, 3, 32, 447], ⟨areaIndex (2, 3, 6), true, ((mkRat (116501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 1, true⟩, [465, 454, 17, 16, 432, 2], ⟨areaIndex (0, 1, 5), true, ((mkRat (166091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 2, false⟩, [465, 454, 17, 16, 461, 440], ⟨areaIndex (0, 2, 5), true, ((mkRat (99897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 4, true⟩, [465, 454, 17, 16, 448, 14], ⟨areaIndex (0, 4, 5), true, ((mkRat (9783) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [65, 474, 30, 24, 21, 425, 473], ⟨areaIndex (2, 5, 6), true, ((mkRat (6583) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [477, 45, 472, 39, 9, 481], ⟨areaIndex (0, 4, 6), true, ((mkRat (2483) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [70, 449, 44, 41, 9, 463], ⟨areaIndex (0, 3, 9), true, ((mkRat (179379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 1, true⟩, [464, 454, 118, 45, 0, 479, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (211017) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [457, 480, 481], ⟨areaIndex (0, 2, 4), true, ((mkRat (95197) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [482, 480, 16], ⟨areaIndex (0, 2, 6), true, ((mkRat (11929) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [43, 484, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (365379) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [62, 118, 483], ⟨areaIndex (0, 6, 8), false, ((mkRat (63341) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 8⟩), [2, 16, 485, 17, 489], ⟨areaIndex (0, 1, 5), true, ((mkRat (83049) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [3, 13, 486, 488, 58], ⟨areaIndex (0, 2, 7), true, ((mkRat (205699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [3, 14, 486, 463, 58], ⟨areaIndex (0, 2, 8), true, ((mkRat (246233) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 8⟩), [492, 16, 487, 17, 489], ⟨areaIndex (0, 2, 5), true, ((mkRat (24981) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [9, 17, 463, 481, 62], ⟨areaIndex (0, 3, 5), true, ((mkRat (19129) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 467, 463, 483, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (210401) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [14, 16, 483, 17, 489], ⟨areaIndex (0, 4, 5), true, ((mkRat (31307) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 8, 9⟩), [15, 17, 496, 458, 62], ⟨areaIndex (0, 5, 9), true, ((mkRat (23129) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [39, 496, 45, 9, 477], ⟨areaIndex (0, 4, 6), true, ((mkRat (79457) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [47, 15, 460, 14, 61], ⟨areaIndex (4, 8, 9), true, ((mkRat (107037) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 4, 6, 9⟩), [471, 16, 45, 497, 476], ⟨areaIndex (5, 6, 9), true, ((mkRat (26003) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 4, 7, 9⟩), [47, 458, 14, 51, 74], ⟨areaIndex (0, 7, 8), true, ((mkRat (31769) 200000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 7 8), [25, 17, 42, 490, 281, 494, 66], ⟨areaIndex (0, 5, 7), true, ((mkRat (14589) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 6 7), [16, 25, 466, 455, 502, 24, 53], ⟨areaIndex (5, 6, 7), true, ((mkRat (123309) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 6 8), [16, 26, 467, 455, 17, 24, 53], ⟨areaIndex (5, 6, 8), true, ((mkRat (116953) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [3, 475, 32, 490, 9, 21, 57], ⟨areaIndex (1, 3, 5), true, ((mkRat (130339) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 4 7 8), [47, 485, 501, 28, 14, 30, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (104261) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [23, 493, 9, 21, 0, 425, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (199) 1600))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [501, 41, 51, 9, 20, 469, 69], ⟨areaIndex (0, 8, 9), true, ((mkRat (9551) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 51, 469, 20, 14, 43, 60], ⟨areaIndex (4, 7, 9), true, ((mkRat (99861) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [482, 493, 16], ⟨areaIndex (0, 2, 6), true, ((mkRat (74563) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [469, 9, 62], ⟨areaIndex (0, 3, 8), true, ((mkRat (470811) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [62, 496, 17], ⟨areaIndex (4, 5, 8), false, ((mkRat (567119) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [118, 62, 498], ⟨areaIndex (0, 6, 8), false, ((mkRat (253363) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [502, 16, 503], ⟨areaIndex (0, 6, 7), true, ((mkRat (333021) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [17, 16, 504], ⟨areaIndex (0, 6, 8), true, ((mkRat (302953) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [459, 506, 504], ⟨areaIndex (1, 5, 8), true, ((mkRat (64831) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 44, 499], ⟨areaIndex (3, 4, 8), true, ((mkRat (200037) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [45, 118, 504], ⟨areaIndex (4, 5, 8), true, ((mkRat (360967) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [45, 46, 500], ⟨areaIndex (4, 5, 9), true, ((mkRat (72503) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [52, 21, 493, 490, 495, 24, 478], ⟨areaIndex (3, 5, 6), true, ((mkRat (13217) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 2, 7, false⟩, [56, 516, 17, 490, 491, 139, 38], ⟨areaIndex (2, 5, 7), true, ((mkRat (47011) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 3, 7, false⟩, [56, 506, 515, 485, 488, 25, 42], ⟨areaIndex (3, 6, 7), true, ((mkRat (341061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 9, false⟩, [62, 518, 17, 496, 15, 508], ⟨areaIndex (0, 5, 9), true, ((mkRat (57823) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [62, 518, 17, 496, 58, 517], ⟨areaIndex (3, 4, 5), false, ((mkRat (305459) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 2, 3, false⟩, [137, 519, 523, 496, 3, 32, 36], ⟨areaIndex (2, 3, 5), true, ((mkRat (101297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 2, false⟩, [513, 504, 17, 16, 510, 492], ⟨areaIndex (0, 2, 5), true, ((mkRat (99929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 4, true⟩, [513, 504, 17, 16, 498, 14], ⟨areaIndex (0, 4, 5), true, ((mkRat (19567) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [65, 522, 30, 24, 21, 525, 521], ⟨areaIndex (2, 5, 6), true, ((mkRat (105331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [524, 45, 520, 39, 9, 527], ⟨areaIndex (0, 4, 6), true, ((mkRat (79459) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, false⟩, [70, 499, 44, 41, 9, 511], ⟨areaIndex (0, 3, 9), true, ((mkRat (179383) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 1, true⟩, [512, 504, 118, 45, 0, 490, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (10551) 50000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [507, 526, 527], ⟨areaIndex (0, 2, 4), true, ((mkRat (9521) 25000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [528, 526, 16], ⟨areaIndex (0, 2, 6), true, ((mkRat (14913) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [43, 530, 20], ⟨areaIndex (0, 3, 7), true, ((mkRat (365383) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [62, 118, 529], ⟨areaIndex (0, 6, 8), false, ((mkRat (253361) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 8⟩), [2, 16, 531, 17, 535], ⟨areaIndex (0, 1, 5), true, ((mkRat (1661) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [3, 13, 532, 534, 58], ⟨areaIndex (0, 2, 7), true, ((mkRat (5143) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [3, 14, 532, 511, 58], ⟨areaIndex (0, 2, 8), true, ((mkRat (24627) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 8⟩), [538, 16, 533, 17, 535], ⟨areaIndex (0, 2, 5), true, ((mkRat (99939) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [9, 17, 511, 527, 62], ⟨areaIndex (0, 3, 5), true, ((mkRat (191301) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 515, 511, 529, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (84163) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 8⟩), [14, 16, 529, 17, 535], ⟨areaIndex (0, 4, 5), true, ((mkRat (78269) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [47, 15, 509, 14, 61], ⟨areaIndex (4, 8, 9), true, ((mkRat (53519) 250000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 7 8), [25, 17, 42, 536, 281, 540, 66], ⟨areaIndex (0, 5, 7), true, ((mkRat (58357) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 6 7), [16, 25, 514, 505, 544, 24, 53], ⟨areaIndex (5, 6, 7), true, ((mkRat (123311) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 6 8), [16, 26, 515, 505, 17, 24, 53], ⟨areaIndex (5, 6, 8), true, ((mkRat (58477) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [23, 539, 9, 21, 0, 525, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (6219) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [9, 51, 517, 20, 14, 43, 60], ⟨areaIndex (4, 7, 9), true, ((mkRat (199723) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 5, 6)), [528, 539, 16], ⟨areaIndex (0, 2, 6), true, ((mkRat (29827) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [517, 9, 62], ⟨areaIndex (0, 3, 8), true, ((mkRat (235409) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [62, 542, 17], ⟨areaIndex (4, 5, 8), false, ((mkRat (141779) 250000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [544, 16, 545], ⟨areaIndex (0, 6, 7), true, ((mkRat (13321) 40000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 8)), [17, 16, 546], ⟨areaIndex (0, 6, 8), true, ((mkRat (151477) 500000))⟩⟩,
    ⟨.relation (.affine (1, 5, 6, 8)), [459, 506, 546], ⟨areaIndex (1, 5, 8), true, ((mkRat (81039) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 43, 548], ⟨areaIndex (3, 4, 7), true, ((mkRat (385723) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 44, 543], ⟨areaIndex (3, 4, 8), true, ((mkRat (100019) 250000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 8)), [45, 118, 546], ⟨areaIndex (4, 5, 8), true, ((mkRat (45121) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 6, false⟩, [52, 21, 539, 536, 541, 24, 478], ⟨areaIndex (3, 5, 6), true, ((mkRat (33043) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 2, 7, false⟩, [56, 554, 17, 536, 537, 139, 38], ⟨areaIndex (2, 5, 7), true, ((mkRat (47013) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 0, 1, false⟩, [56, 506, 553, 531, 56], ⟨areaIndex (0, 1, 6), false, ((mkRat (441257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 3, 7, false⟩, [56, 506, 553, 531, 534, 25, 42], ⟨areaIndex (3, 6, 7), true, ((mkRat (170531) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 1, false⟩, [62, 557, 17, 542, 54, 56], ⟨areaIndex (0, 1, 5), false, ((mkRat (81539) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 3, false⟩, [62, 557, 17, 542, 9, 550], ⟨areaIndex (0, 3, 5), true, ((mkRat (191303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 4, true⟩, [62, 557, 17, 542, 58, 556], ⟨areaIndex (3, 4, 5), false, ((mkRat (610913) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 6), 5, 0, 2, false⟩, [535, 546, 17, 16, 549, 538], ⟨areaIndex (0, 2, 5), true, ((mkRat (4997) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 2, 5, true⟩, [65, 561, 30, 24, 21, 525, 559], ⟨areaIndex (2, 5, 6), true, ((mkRat (26333) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [564, 45, 558, 39, 9, 542], ⟨areaIndex (0, 4, 6), true, ((mkRat (158919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 0, 1, true⟩, [551, 546, 118, 45, 0, 536, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (211021) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 5), [547, 565, 542], ⟨areaIndex (0, 2, 4), true, ((mkRat (190429) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 6) 5), [566, 565, 16], ⟨areaIndex (0, 2, 6), true, ((mkRat (9321) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [62, 118, 567], ⟨areaIndex (0, 6, 8), false, ((mkRat (506721) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 8⟩), [2, 16, 568, 17, 571], ⟨areaIndex (0, 1, 5), true, ((mkRat (166101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [3, 14, 569, 550, 58], ⟨areaIndex (0, 2, 8), true, ((mkRat (123141) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 5, 6, 8⟩), [573, 16, 570, 17, 571], ⟨areaIndex (0, 2, 5), true, ((mkRat (99943) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [47, 15, 548, 14, 61], ⟨areaIndex (4, 8, 9), true, ((mkRat (214077) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 5 6 7), [16, 25, 552, 505, 544, 24, 53], ⟨areaIndex (5, 6, 7), true, ((mkRat (7707) 62500))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [23, 574, 9, 21, 0, 525, 53], ⟨areaIndex (2, 4, 5), true, ((mkRat (124381) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [505, 563, 572], ⟨areaIndex (0, 1, 3), true, ((mkRat (487743) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [577, 574, 542], ⟨areaIndex (0, 2, 4), true, ((mkRat (190431) 500000))⟩⟩,
    ⟨.relation (.affine (0, 5, 6, 7)), [544, 16, 576], ⟨areaIndex (0, 6, 7), true, ((mkRat (166513) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 44, 575], ⟨areaIndex (3, 4, 8), true, ((mkRat (400077) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 579 (0, 2, 4) true, [((mkRat (-190431) 500000), []), (1, [1])]⟩,
    ⟨.endpoint 578 (0, 1, 3) false, [((mkRat (-487743) 1000000), []), (1, [0])]⟩,
    ⟨.endpoint 1 (0, 1, 7) false, [((mkRat (-347) 500), []), (1, [0, 8])]⟩,
    ⟨.endpoint 14 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 8) false, [((mkRat (-347) 500), []), (1, [0, 10])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 35 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 555 (3, 4, 7) false, [((mkRat (-1385723) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 25 (1, 3, 7) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 581 (3, 4, 8) false, [((mkRat (-1400077) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 26 (1, 3, 8) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 10]), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 23 (1, 3, 4) true, [((mkRat (721) 1000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 47 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 333 (1, 4, 7) false, [((mkRat (-109569) 1000000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 29 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 572 (0, 1, 5) false, [((mkRat (-166101) 1000000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 562 (0, 1, 5) false, [((mkRat (81539) 200000), []), (-1, [0, 4])]⟩,
    ⟨.endpoint 21 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 557 (4, 5, 8) true, [((mkRat (-45121) 125000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 118 (4, 6, 8) true, [((mkRat (-75507) 500000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 560 (0, 1, 6) false, [((mkRat (441257) 1000000), []), (-1, [0, 6])]⟩,
    ⟨.endpoint 51 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 41 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 36 (2, 3, 9) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 13]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 44 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 45 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 544 (0, 5, 7) false, [((mkRat (-58357) 500000), []), (-1, [4, 9]), (1, [5, 8])]⟩,
    ⟨.endpoint 17 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 24 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 30 (1, 6, 7) true, [((mkRat (-93) 1000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 15 (0, 4, 9) false, [((mkRat (-347) 500), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 580 (0, 6, 7) false, [((mkRat (-166513) 500000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 553 (0, 6, 8) false, [((mkRat (-151477) 500000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.endpoint 42 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 28 (1, 4, 6) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 16 (0, 5, 6) true, [((mkRat (-93) 1000), []), (1, [4, 7]), (-1, [5, 6])]⟩,
    ⟨.relation (.quad (1, 3, 9, 4) [6] false), [((mkRat (-449) 1000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.relation (.quad (1, 5, 9, 4) [6] false), [((mkRat (-449) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 13]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩],
    [⟨0, 2, true, ((mkRat (102057) 1000000))⟩,
    ⟨1, 1, true, ((mkRat (190431) 500000))⟩,
    ⟨2, 0, true, ((mkRat (487743) 1000000))⟩,
    ⟨3, 0, true, ((mkRat (347) 500))⟩,
    ⟨4, 3, false, ((mkRat (14071) 50000))⟩,
    ⟨4, 10, true, ((mkRat (94753) 125000))⟩,
    ⟨5, 0, true, ((mkRat (788029) 1000000))⟩,
    ⟨6, 3, true, ((mkRat (9653) 100000))⟩,
    ⟨7, 1, false, ((mkRat (455567) 500000))⟩,
    ⟨8, 9, true, ((mkRat (16531) 31250))⟩,
    ⟨9, 2, false, ((mkRat (93701) 500000))⟩,
    ⟨9, 8, true, ((mkRat (175117) 200000))⟩,
    ⟨9, 9, true, ((mkRat (796057) 1000000))⟩,
    ⟨10, 11, true, ((mkRat (663471) 1000000))⟩,
    ⟨11, 11, true, ((mkRat (219477) 250000))⟩,
    ⟨12, 0, false, ((mkRat (963399) 1000000))⟩,
    ⟨12, 3, true, ((mkRat (97713) 1000000))⟩,
    ⟨13, 9, false, ((mkRat (881221) 1000000))⟩,
    ⟨13, 11, true, ((mkRat (457139) 500000))⟩,
    ⟨14, 0, false, ((mkRat (28981) 31250))⟩,
    ⟨15, 0, false, ((mkRat (891919) 1000000))⟩,
    ⟨16, 4, true, ((mkRat (46557) 250000))⟩,
    ⟨17, 4, false, ((mkRat (517361) 1000000))⟩,
    ⟨18, 1, true, ((mkRat (19887) 50000))⟩,
    ⟨19, 5, false, ((mkRat (269487) 500000))⟩,
    ⟨20, 7, false, ((mkRat (403563) 500000))⟩,
    ⟨21, 6, false, ((mkRat (559951) 1000000))⟩,
    ⟨22, 8, true, ((mkRat (55459) 62500))⟩,
    ⟨22, 13, false, ((mkRat (642669) 1000000))⟩,
    ⟨23, 13, true, ((mkRat (165907) 500000))⟩,
    ⟨24, 1, false, ((mkRat (454259) 500000))⟩,
    ⟨25, 12, false, ((mkRat (865899) 1000000))⟩,
    ⟨26, 6, true, ((mkRat (242637) 1000000))⟩,
    ⟨27, 5, true, ((mkRat (132481) 500000))⟩,
    ⟨28, 4, false, ((mkRat (417447) 1000000))⟩,
    ⟨28, 5, true, ((mkRat (298933) 1000000))⟩,
    ⟨29, 7, true, ((mkRat (248459) 500000))⟩,
    ⟨30, 7, false, ((mkRat (199081) 250000))⟩,
    ⟨31, 12, true, ((mkRat (363211) 500000))⟩,
    ⟨32, 7, true, ((mkRat (263089) 500000))⟩,
    ⟨33, 6, false, ((mkRat (435701) 1000000))⟩,
    ⟨33, 7, true, ((mkRat (119179) 200000))⟩,
    ⟨34, 1, false, ((mkRat (891919) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (496259) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (104269) 1000000))⟩,
    ⟨4, 3, false, ((mkRat (204181) 1000000))⟩,
    ⟨4, 10, true, ((mkRat (97917) 125000))⟩,
    ⟨6, 3, true, ((mkRat (104269) 1000000))⟩,
    ⟨35, 8, true, ((mkRat (906991) 1000000))⟩,
    ⟨35, 10, false, ((mkRat (440151) 500000))⟩,
    ⟨9, 2, false, ((mkRat (187221) 1000000))⟩,
    ⟨9, 9, true, ((mkRat (798269) 1000000))⟩,
    ⟨12, 0, false, ((mkRat (879233) 1000000))⟩,
    ⟨13, 9, false, ((mkRat (5501) 6250))⟩,
    ⟨13, 11, true, ((mkRat (920831) 1000000))⟩,
    ⟨16, 4, true, ((mkRat (37783) 200000))⟩,
    ⟨19, 5, false, ((mkRat (106971) 200000))⟩,
    ⟨36, 6, true, ((mkRat (126833) 500000))⟩,
    ⟨36, 7, false, ((mkRat (6279) 8000))⟩,
    ⟨22, 13, false, ((mkRat (155939) 250000))⟩,
    ⟨23, 13, true, ((mkRat (68439) 200000))⟩,
    ⟨25, 12, false, ((mkRat (43219) 50000))⟩,
    ⟨37, 4, true, ((mkRat (215103) 1000000))⟩,
    ⟨26, 6, true, ((mkRat (270933) 1000000))⟩,
    ⟨28, 4, false, ((mkRat (410319) 1000000))⟩,
    ⟨28, 5, true, ((mkRat (330651) 1000000))⟩,
    ⟨31, 12, true, ((mkRat (9121) 12500))⟩,
    ⟨33, 6, false, ((mkRat (42133) 100000))⟩,
    ⟨33, 7, true, ((mkRat (313777) 500000))⟩,
    ⟨34, 1, false, ((mkRat (879233) 1000000))⟩,
    ⟨38, 13, true, ((mkRat (5927) 15625))⟩,
    ⟨39, 5, false, ((mkRat (478477) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (496739) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (52887) 500000))⟩,
    ⟨4, 3, false, ((mkRat (2529) 12500))⟩,
    ⟨4, 10, true, ((mkRat (395007) 500000))⟩,
    ⟨5, 0, true, ((mkRat (157673) 200000))⟩,
    ⟨6, 3, true, ((mkRat (52887) 500000))⟩,
    ⟨35, 8, true, ((mkRat (457297) 500000))⟩,
    ⟨35, 10, false, ((mkRat (175981) 200000))⟩,
    ⟨9, 2, false, ((mkRat (2327) 12500))⟩,
    ⟨9, 9, true, ((mkRat (399887) 500000))⟩,
    ⟨12, 0, false, ((mkRat (219261) 250000))⟩,
    ⟨13, 9, false, ((mkRat (439933) 500000))⟩,
    ⟨13, 11, true, ((mkRat (923343) 1000000))⟩,
    ⟨18, 1, true, ((mkRat (12887) 25000))⟩,
    ⟨36, 6, true, ((mkRat (142851) 500000))⟩,
    ⟨36, 7, false, ((mkRat (384713) 500000))⟩,
    ⟨22, 8, true, ((mkRat (230097) 250000))⟩,
    ⟨22, 13, false, ((mkRat (153661) 250000))⟩,
    ⟨25, 12, false, ((mkRat (429631) 500000))⟩,
    ⟨37, 4, true, ((mkRat (121823) 500000))⟩,
    ⟨26, 6, true, ((mkRat (18263) 62500))⟩,
    ⟨28, 4, false, ((mkRat (355247) 1000000))⟩,
    ⟨28, 5, true, ((mkRat (361367) 1000000))⟩,
    ⟨31, 12, true, ((mkRat (734123) 1000000))⟩,
    ⟨33, 6, false, ((mkRat (101281) 250000))⟩,
    ⟨33, 7, true, ((mkRat (81367) 125000))⟩,
    ⟨34, 1, false, ((mkRat (219261) 250000))⟩,
    ⟨38, 13, true, ((mkRat (77597) 200000))⟩,
    ⟨39, 5, false, ((mkRat (29319) 62500))⟩],
    [((mkRat (157673) 200000), (mkRat (219261) 250000)), ((mkRat (12887) 25000), (mkRat (219261) 250000)), ((mkRat (52887) 500000), (mkRat (2327) 12500)), ((mkRat (52887) 500000), (mkRat (2529) 12500)), ((mkRat (121823) 500000), (mkRat (355247) 1000000)), ((mkRat (361367) 1000000), (mkRat (29319) 62500)), ((mkRat (18263) 62500), (mkRat (101281) 250000)), ((mkRat (81367) 125000), (mkRat (384713) 500000)), ((mkRat (230097) 250000), 1), ((mkRat (399887) 500000), (mkRat (439933) 500000)), ((mkRat (395007) 500000), (mkRat (175981) 200000)), ((mkRat (923343) 1000000), 1), ((mkRat (734123) 1000000), (mkRat (429631) 500000)), ((mkRat (77597) 200000), (mkRat (153661) 250000))]⟩⟩

def bittt_node_rpmpmmpmmmppEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-1798494113) 3125000000)),
    .box (0, 3, 9) true ((mkRat (-1425154913) 6250000000)),
    .box (0, 4, 5) false ((mkRat (-232401373) 1562500000)),
    .box (0, 4, 6) false ((mkRat (-853360823) 6250000000)),
    .box (0, 4, 9) false ((mkRat (-952762853) 1562500000)),
    .box (0, 5, 9) false ((mkRat (-46937389073) 1000000000000)),
    .box (0, 6, 7) false ((mkRat (-30332356223) 125000000000)),
    .box (0, 6, 8) false ((mkRat (-6820284569) 62500000000)),
    .box (0, 6, 9) false ((mkRat (-28607506659) 125000000000)),
    .box (0, 8, 9) false ((mkRat (-137019004369) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-6716622213) 31250000000)),
    .box (1, 3, 5) false ((mkRat (-76772595023) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-4533708683) 250000000000)),
    .box (1, 5, 6) true ((mkRat (-9719785711) 250000000000)),
    .box (1, 5, 7) true ((mkRat (-148311875241) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-142553754721) 500000000000)),
    .box (1, 5, 9) true ((mkRat (-92143049243) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-5440372657) 100000000000)),
    .box (1, 7, 9) false ((mkRat (-33653266611) 200000000000)),
    .box (1, 8, 9) false ((mkRat (-59083119097) 250000000000)),
    .box (2, 4, 5) true ((mkRat (998803857) 31250000000)),
    .box (2, 4, 9) false ((mkRat (-5943089557) 50000000000)),
    .box (2, 5, 6) false ((mkRat (2181801) 5000000000)),
    .box (2, 5, 7) false ((mkRat (-137235288289) 500000000000)),
    .box (2, 5, 8) false ((mkRat (-247157546897) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-135404596261) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (-43978631679) 125000000000)),
    .box (2, 6, 8) false ((mkRat (-70150125983) 250000000000)),
    .box (2, 6, 9) false ((mkRat (-36565373927) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-125827881799) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-83177334403) 200000000000)),
    .box (3, 5, 9) false ((mkRat (-54898972337) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-2469177969) 7812500000)),
    .box (3, 6, 9) false ((mkRat (17508082791) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-175299733713) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-180906752609) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-7810073583) 62500000000)),
    .box (4, 6, 9) true ((mkRat (9581436981) 250000000000)),
    .box (5, 6, 7) false ((mkRat (-14181081277) 250000000000)),
    .box (5, 7, 9) false ((mkRat (-2800784951) 1000000000000)),
    .box (5, 8, 9) false ((mkRat (-8003541471) 100000000000)),
    .box (6, 7, 9) false ((mkRat (-270670057) 4000000000)),
    .box (6, 8, 9) false ((mkRat (-103590058473) 1000000000000)),
    .capacity ⟨(1, 4, 9), [], 6, ((1, 6, 9), true)⟩ false ((mkRat (26285479497) 100000000000))],
    ⟨[(.floor (0, 1, 6) false, ((mkRat (2879581999) 12500000000))),
    (.cost (0, 1, 9) false [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 6) true, ((mkRat (1798494113) 3125000000))),
    (.cost (0, 6, 8) false [5], ((mkRat (279) 1000))),
    (.floor (0, 8, 9) false, ((mkRat (137019004369) 1000000000000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 6) false .box, ((mkRat (22206973341) 62500000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (38585770041) 50000000000))),
    (.cap (1, 3, 9) true .box, ((mkRat (206401753921) 500000000000)))], #[⟨.relation (.fan (1, 3, 9) 6), [9, 5, 6], ⟨areaIndex (3, 6, 9), false, ((mkRat (56701) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 6, 8, 9⟩), [1, 3, 0, 4, 8], ⟨areaIndex (0, 6, 9), true, ((mkRat (58361) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 9⟩), [5, 11, 6, 2, 7], ⟨areaIndex (3, 6, 9), true, ((mkRat (113507) 500000))⟩⟩]⟩, .interval 12 10⟩

def bittt_node_rpmpmmpmmmppStage0Input : Box := [((mkRat (13317) 31250), (mkRat (96343) 100000)), ((mkRat (91773) 250000), (mkRat (911247) 1000000)), ((mkRat (102031) 1000000), (mkRat (80019) 200000)), ((mkRat (96517) 1000000), (mkRat (281437) 1000000)), ((mkRat (89541) 500000), (mkRat (463) 800)), ((mkRat (30061) 125000), (mkRat (599683) 1000000)), ((mkRat (118339) 500000), (mkRat (22447) 40000)), ((mkRat (15471) 31250), (mkRat (10461) 12500)), ((mkRat (43723) 50000), 1), ((mkRat (528877) 1000000), (mkRat (440701) 500000)), ((mkRat (189497) 250000), (mkRat (440339) 500000)), ((mkRat (132669) 200000), 1), ((mkRat (22687) 31250), (mkRat (872701) 1000000)), ((mkRat (41423) 125000), (mkRat (1741) 2500))]

def bittt_node_rpmpmmpmmmppStage0Facts0 : List SFact := (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))

def bittt_node_rpmpmmpmmmppStage0SignData1 : List SignStep := (bittt_node_rpmpmmpmmmppStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpmmmppStage0Facts1 : List SFact := bittt_node_rpmpmmpmmmppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmppStage0Facts0
theorem bittt_node_rpmpmmpmmmppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts0 bittt_node_rpmpmmpmmmppStage0SignData1 = some bittt_node_rpmpmmpmmmppStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppStage0SignData2 : List SignStep := (bittt_node_rpmpmmpmmmppStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpmmmppStage0Facts2 : List SFact := bittt_node_rpmpmmpmmmppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmppStage0Facts1
theorem bittt_node_rpmpmmpmmmppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts1 bittt_node_rpmpmmpmmmppStage0SignData2 = some bittt_node_rpmpmmpmmmppStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppStage0SignData3 : List SignStep := (bittt_node_rpmpmmpmmmppStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpmmmppStage0Facts3 : List SFact := bittt_node_rpmpmmpmmmppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmppStage0Facts2
theorem bittt_node_rpmpmmpmmmppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts2 bittt_node_rpmpmmpmmmppStage0SignData3 = some bittt_node_rpmpmmpmmmppStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppStage0SignData4 : List SignStep := (bittt_node_rpmpmmpmmmppStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpmmmppStage0Facts4 : List SFact := bittt_node_rpmpmmpmmmppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmppStage0Facts3
theorem bittt_node_rpmpmmpmmmppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts3 bittt_node_rpmpmmpmmmppStage0SignData4 = some bittt_node_rpmpmmpmmmppStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppStage0SignData5 : List SignStep := (bittt_node_rpmpmmpmmmppStage0.signs.drop 32).take 8
def bittt_node_rpmpmmpmmmppStage0Facts5 : List SFact := bittt_node_rpmpmmpmmmppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmppStage0Facts4
theorem bittt_node_rpmpmmpmmmppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts4 bittt_node_rpmpmmpmmmppStage0SignData5 = some bittt_node_rpmpmmpmmmppStage0Facts5 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppStage0SignData6 : List SignStep := (bittt_node_rpmpmmpmmmppStage0.signs.drop 40).take 3
def bittt_node_rpmpmmpmmmppStage0Facts6 : List SFact := bittt_node_rpmpmmpmmmppStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmppStage0Facts5
theorem bittt_node_rpmpmmpmmmppStage0Signs6_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts5 bittt_node_rpmpmmpmmmppStage0SignData6 = some bittt_node_rpmpmmpmmmppStage0Facts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts0 bittt_node_rpmpmmpmmmppStage0.signs = some bittt_node_rpmpmmpmmmppStage0Facts6 := by
  let chunks := bittt_node_rpmpmmpmmmppStage0SignData1 ++ (bittt_node_rpmpmmpmmmppStage0SignData2 ++ (bittt_node_rpmpmmpmmmppStage0SignData3 ++ (bittt_node_rpmpmmpmmmppStage0SignData4 ++ (bittt_node_rpmpmmpmmmppStage0SignData5 ++ (bittt_node_rpmpmmpmmmppStage0SignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpmmmppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts0 steps = some bittt_node_rpmpmmpmmmppStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmmmppStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpmmmppStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpmmmppStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpmmmppStage0Signs4_checked (replaySigns_compose bittt_node_rpmpmmpmmmppStage0Signs5_checked (bittt_node_rpmpmmpmmmppStage0Signs6_checked))))))

theorem bittt_node_rpmpmmpmmmppStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpmmmppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpmmmppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpmmmppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpmmmppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpmmmppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpmmmppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmpmmmppStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Seeds7_checked :
    (listSlice bittt_node_rpmpmmpmmmppStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Seeds8_checked :
    (listSlice bittt_node_rpmpmmpmmmppStage0.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Seeds_checked : bittt_node_rpmpmmpmmmppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmmppStage0Seeds0_checked, bittt_node_rpmpmmpmmmppStage0Seeds1_checked, bittt_node_rpmpmmpmmmppStage0Seeds2_checked, bittt_node_rpmpmmpmmmppStage0Seeds3_checked, bittt_node_rpmpmmpmmmppStage0Seeds4_checked, bittt_node_rpmpmmpmmmppStage0Seeds5_checked, bittt_node_rpmpmmpmmmppStage0Seeds6_checked, bittt_node_rpmpmmpmmmppStage0Seeds7_checked, bittt_node_rpmpmmpmmmppStage0Seeds8_checked]

def bittt_node_rpmpmmpmmmppStage0Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (91773) 250000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (279) 1000))⟩,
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
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (102589586169) 250000000000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (15301314411) 100000000000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨568, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (87792269721) 100000000000))⟩,
    ⟨13, false, ((mkRat (96343) 100000))⟩,
    ⟨14, false, ((mkRat (27114484891) 100000000000))⟩,
    ⟨17, false, ((mkRat (96343) 100000))⟩,
    ⟨18, false, ((mkRat (42423580277) 50000000000))⟩,
    ⟨24, false, ((mkRat (911247) 1000000))⟩,
    ⟨34, false, ((mkRat (990152273973) 1000000000000))⟩,
    ⟨37, false, ((mkRat (39608998587) 50000000000))⟩,
    ⟨38, false, ((mkRat (230665431593) 250000000000))⟩,
    ⟨47, false, ((mkRat (948954378591) 1000000000000))⟩,
    ⟨48, false, ((mkRat (163330786127) 200000000000))⟩,
    ⟨68, false, ((mkRat (58002263673) 100000000000))⟩,
    ⟨128, false, ((mkRat (28069381377) 31250000000))⟩,
    ⟨137, false, ((mkRat (779371) 1000000))⟩,
    ⟨138, false, ((mkRat (429647594307) 500000000000))⟩,
    ⟨237, false, ((mkRat (15814972269) 31250000000))⟩,
    ⟨345, false, ((mkRat (637668838251) 1000000000000))⟩,
    ⟨347, false, ((mkRat (704148449193) 1000000000000))⟩,
    ⟨348, false, ((mkRat (704152269009) 1000000000000))⟩,
    ⟨458, false, ((mkRat (74447461179) 125000000000))⟩,
    ⟨36, false, ((mkRat (804153) 1000000))⟩,
    ⟨367, false, ((mkRat (593371) 1000000))⟩,
    ⟨489, false, ((mkRat (518153) 1000000))⟩,
    ⟨13, true, ((mkRat (447777) 1000000))⟩,
    ⟨16, true, ((mkRat (27701) 250000))⟩,
    ⟨15, true, ((mkRat (129041) 1000000))⟩,
    ⟨45, true, ((mkRat (56691) 500000))⟩,
    ⟨35, true, ((mkRat (144233) 1000000))⟩,
    ⟨36, true, ((mkRat (42323) 125000))⟩,
    ⟨45, true, ((mkRat (63093) 500000))⟩,
    ⟨57, true, ((mkRat (46701) 500000))⟩,
    ⟨89, true, ((mkRat (136027) 1000000))⟩,
    ⟨147, true, ((mkRat (52653) 500000))⟩,
    ⟨168, true, ((mkRat (9391) 100000))⟩,
    ⟨123, true, ((mkRat (134041) 1000000))⟩,
    ⟨39, true, ((mkRat (6331) 40000))⟩,
    ⟨238, true, ((mkRat (98807) 1000000))⟩,
    ⟨46, true, ((mkRat (9239) 62500))⟩,
    ⟨348, true, ((mkRat (4547) 15625))⟩,
    ⟨489, true, ((mkRat (136027) 1000000))⟩,
    ⟨178, true, ((mkRat (105567) 1000000))⟩,
    ⟨468, true, ((mkRat (107393) 1000000))⟩,
    ⟨78, true, ((mkRat (9311) 62500))⟩,
    ⟨16, true, ((mkRat (73079) 500000))⟩,
    ⟨135, true, ((mkRat (59309) 500000))⟩,
    ⟨15, true, ((mkRat (4563) 31250))⟩,
    ⟨57, true, ((mkRat (13579) 125000))⟩,
    ⟨568, true, ((mkRat (110319) 1000000))⟩,
    ⟨135, true, ((mkRat (4983) 40000))⟩,
    ⟨168, true, ((mkRat (96937) 1000000))⟩,
    ⟨468, true, ((mkRat (22737) 200000))⟩,
    ⟨89, true, ((mkRat (175313) 1000000))⟩,
    ⟨16, true, ((mkRat (21559) 125000))⟩,
    ⟨156, true, ((mkRat (51093) 500000))⟩,
    ⟨356, true, ((mkRat (99559) 1000000))⟩,
    ⟨567, true, ((mkRat (28097) 250000))⟩,
    ⟨479, true, ((mkRat (188729) 1000000))⟩,
    ⟨36, false, ((mkRat (749329) 1000000))⟩,
    ⟨37, true, ((mkRat (13771) 40000))⟩,
    ⟨38, true, ((mkRat (106647) 250000))⟩,
    ⟨67, true, ((mkRat (15701) 50000))⟩,
    ⟨68, true, ((mkRat (296319) 1000000))⟩,
    ⟨158, true, ((mkRat (154721) 500000))⟩,
    ⟨348, true, ((mkRat (322027) 1000000))⟩,
    ⟨458, true, ((mkRat (79251) 250000))⟩,
    ⟨356, true, ((mkRat (23803) 200000))⟩,
    ⟨468, true, ((mkRat (75507) 500000))⟩,
    ⟨257, true, ((mkRat (164673) 1000000))⟩,
    ⟨367, true, ((mkRat (829) 2500))⟩,
    ⟨45, true, ((mkRat (138589) 1000000))⟩,
    ⟨145, true, ((mkRat (29021) 250000))⟩,
    ⟨489, true, ((mkRat (190443) 1000000))⟩,
    ⟨35, true, ((mkRat (173449) 1000000))⟩,
    ⟨59, true, ((mkRat (108783) 1000000))⟩,
    ⟨235, true, ((mkRat (100819) 1000000))⟩,
    ⟨458, false, ((mkRat (117013) 200000))⟩,
    ⟨46, false, ((mkRat (369321) 1000000))⟩,
    ⟨68, false, ((mkRat (64727) 125000))⟩,
    ⟨236, true, ((mkRat (57913) 500000))⟩,
    ⟨15, true, ((mkRat (77809) 500000))⟩,
    ⟨25, true, ((mkRat (46921) 500000))⟩,
    ⟨45, true, ((mkRat (151191) 1000000))⟩,
    ⟨256, true, ((mkRat (20497) 200000))⟩,
    ⟨46, true, ((mkRat (151471) 1000000))⟩,
    ⟨39, true, ((mkRat (173543) 1000000))⟩,
    ⟨49, false, ((mkRat (167293) 200000))⟩,
    ⟨16, true, ((mkRat (40939) 200000))⟩,
    ⟨127, true, ((mkRat (567307) 1000000))⟩,
    ⟨13, true, ((mkRat (226821) 500000))⟩,
    ⟨26, true, ((mkRat (289327) 1000000))⟩,
    ⟨37, true, ((mkRat (359543) 1000000))⟩,
    ⟨38, true, ((mkRat (6904) 15625))⟩,
    ⟨458, false, ((mkRat (572463) 1000000))⟩,
    ⟨68, false, ((mkRat (514169) 1000000))⟩,
    ⟨69, true, ((mkRat (294783) 1000000))⟩,
    ⟨348, true, ((mkRat (376443) 1000000))⟩,
    ⟨15, true, ((mkRat (3251) 20000))⟩,
    ⟨27, true, ((mkRat (198481) 1000000))⟩,
    ⟨25, true, ((mkRat (12047) 125000))⟩,
    ⟨35, true, ((mkRat (182859) 1000000))⟩,
    ⟨36, true, ((mkRat (201971) 500000))⟩,
    ⟨45, true, ((mkRat (38231) 250000))⟩,
    ⟨89, true, ((mkRat (44241) 250000))⟩,
    ⟨147, true, ((mkRat (54693) 500000))⟩,
    ⟨123, true, ((mkRat (13473) 100000))⟩,
    ⟨39, true, ((mkRat (175559) 1000000))⟩,
    ⟨238, true, ((mkRat (98889) 1000000))⟩,
    ⟨46, true, ((mkRat (30617) 200000))⟩,
    ⟨489, true, ((mkRat (206037) 1000000))⟩,
    ⟨356, true, ((mkRat (7821) 62500))⟩,
    ⟨569, true, ((mkRat (6103) 62500))⟩,
    ⟨178, true, ((mkRat (53053) 500000))⟩,
    ⟨78, true, ((mkRat (156323) 1000000))⟩,
    ⟨57, true, ((mkRat (57641) 500000))⟩,
    ⟨568, true, ((mkRat (28571) 250000))⟩,
    ⟨135, true, ((mkRat (32427) 250000))⟩,
    ⟨168, true, ((mkRat (51697) 500000))⟩,
    ⟨245, true, ((mkRat (61651) 500000))⟩,
    ⟨89, true, ((mkRat (187567) 1000000))⟩,
    ⟨156, true, ((mkRat (102637) 1000000))⟩,
    ⟨567, true, ((mkRat (5943) 50000))⟩,
    ⟨479, true, ((mkRat (197341) 1000000))⟩,
    ⟨26, true, ((mkRat (291861) 1000000))⟩,
    ⟨36, false, ((mkRat (186017) 250000))⟩,
    ⟨37, true, ((mkRat (361559) 1000000))⟩,
    ⟨38, true, ((mkRat (228063) 500000))⟩,
    ⟨458, false, ((mkRat (57073) 100000))⟩,
    ⟨68, false, ((mkRat (102511) 200000))⟩,
    ⟨67, true, ((mkRat (163571) 500000))⟩,
    ⟨68, true, ((mkRat (75071) 250000))⟩,
    ⟨158, true, ((mkRat (64063) 200000))⟩,
    ⟨348, true, ((mkRat (392037) 1000000))⟩,
    ⟨458, true, ((mkRat (179149) 500000))⟩,
    ⟨459, true, ((mkRat (4432) 15625))⟩,
    ⟨356, true, ((mkRat (32541) 250000))⟩,
    ⟨257, true, ((mkRat (184809) 1000000))⟩,
    ⟨367, true, ((mkRat (338427) 1000000))⟩,
    ⟨145, true, ((mkRat (116247) 1000000))⟩,
    ⟨35, true, ((mkRat (186469) 1000000))⟩,
    ⟨45, false, ((mkRat (91339) 250000))⟩,
    ⟨59, true, ((mkRat (22831) 200000))⟩,
    ⟨345, false, ((mkRat (618571) 1000000))⟩,
    ⟨236, true, ((mkRat (11617) 100000))⟩,
    ⟨235, true, ((mkRat (10119) 100000))⟩,
    ⟨15, true, ((mkRat (81531) 500000))⟩,
    ⟨25, true, ((mkRat (97139) 1000000))⟩,
    ⟨45, true, ((mkRat (76849) 500000))⟩,
    ⟨256, true, ((mkRat (26233) 250000))⟩,
    ⟨46, true, ((mkRat (6261) 40000))⟩,
    ⟨39, true, ((mkRat (44361) 250000))⟩,
    ⟨16, true, ((mkRat (20947) 100000))⟩,
    ⟨13, true, ((mkRat (479239) 1000000))⟩,
    ⟨24, true, ((mkRat (374139) 1000000))⟩,
    ⟨26, true, ((mkRat (295071) 1000000))⟩,
    ⟨37, true, ((mkRat (90861) 250000))⟩,
    ⟨38, true, ((mkRat (458011) 1000000))⟩,
    ⟨68, false, ((mkRat (101823) 200000))⟩,
    ⟨15, true, ((mkRat (41259) 250000))⟩,
    ⟨27, true, ((mkRat (101257) 500000))⟩,
    ⟨25, true, ((mkRat (49191) 500000))⟩,
    ⟨35, true, ((mkRat (23407) 125000))⟩,
    ⟨36, true, ((mkRat (207041) 500000))⟩,
    ⟨45, true, ((mkRat (31073) 200000))⟩,
    ⟨59, true, ((mkRat (28679) 250000))⟩,
    ⟨147, true, ((mkRat (109561) 1000000))⟩,
    ⟨123, true, ((mkRat (27547) 200000))⟩,
    ⟨39, true, ((mkRat (177693) 1000000))⟩,
    ⟨238, true, ((mkRat (6203) 62500))⟩,
    ⟨46, true, ((mkRat (6271) 40000))⟩,
    ⟨489, true, ((mkRat (42467) 200000))⟩,
    ⟨569, true, ((mkRat (50701) 500000))⟩,
    ⟨178, true, ((mkRat (106129) 1000000))⟩,
    ⟨78, true, ((mkRat (79113) 500000))⟩,
    ⟨57, true, ((mkRat (116099) 1000000))⟩,
    ⟨567, true, ((mkRat (61121) 500000))⟩,
    ⟨568, true, ((mkRat (29099) 250000))⟩,
    ⟨135, true, ((mkRat (65071) 500000))⟩,
    ⟨168, true, ((mkRat (6503) 62500))⟩,
    ⟨245, true, ((mkRat (123919) 1000000))⟩,
    ⟨89, true, ((mkRat (94939) 500000))⟩,
    ⟨156, true, ((mkRat (51439) 500000))⟩,
    ⟨479, true, ((mkRat (198913) 1000000))⟩,
    ⟨26, true, ((mkRat (148157) 500000))⟩,
    ⟨36, false, ((mkRat (370189) 500000))⟩,
    ⟨38, true, ((mkRat (462781) 1000000))⟩,
    ⟨37, true, ((mkRat (363693) 1000000))⟩,
    ⟨458, false, ((mkRat (568289) 1000000))⟩,
    ⟨68, false, ((mkRat (101773) 200000))⟩,
    ⟨67, true, ((mkRat (331341) 1000000))⟩,
    ⟨68, true, ((mkRat (75599) 250000))⟩,
    ⟨158, true, ((mkRat (161661) 500000))⟩,
    ⟨348, true, ((mkRat (79667) 200000))⟩,
    ⟨458, true, ((mkRat (36041) 100000))⟩,
    ⟨459, true, ((mkRat (143701) 500000))⟩,
    ⟨356, true, ((mkRat (16421) 125000))⟩,
    ⟨257, true, ((mkRat (1167) 6250))⟩,
    ⟨367, true, ((mkRat (340391) 1000000))⟩,
    ⟨145, true, ((mkRat (116363) 1000000))⟩,
    ⟨35, true, ((mkRat (94549) 500000))⟩,
    ⟨45, false, ((mkRat (90811) 250000))⟩,
    ⟨59, true, ((mkRat (23031) 200000))⟩,
    ⟨345, false, ((mkRat (613241) 1000000))⟩,
    ⟨236, true, ((mkRat (116421) 1000000))⟩,
    ⟨235, true, ((mkRat (101261) 1000000))⟩,
    ⟨15, true, ((mkRat (165117) 1000000))⟩,
    ⟨25, true, ((mkRat (98657) 1000000))⟩,
    ⟨45, true, ((mkRat (155487) 1000000))⟩,
    ⟨256, true, ((mkRat (105169) 1000000))⟩,
    ⟨46, true, ((mkRat (39539) 250000))⟩,
    ⟨39, true, ((mkRat (178323) 1000000))⟩,
    ⟨16, true, ((mkRat (210517) 1000000))⟩,
    ⟨13, true, ((mkRat (484357) 1000000))⟩,
    ⟨24, true, ((mkRat (378063) 1000000))⟩,
    ⟨26, true, ((mkRat (148413) 500000))⟩,
    ⟨37, true, ((mkRat (364323) 1000000))⟩,
    ⟨68, false, ((mkRat (126871) 250000))⟩,
    ⟨15, true, ((mkRat (165759) 1000000))⟩,
    ⟨27, true, ((mkRat (20429) 100000))⟩,
    ⟨25, true, ((mkRat (4951) 50000))⟩,
    ⟨35, true, ((mkRat (189167) 1000000))⟩,
    ⟨36, true, ((mkRat (83643) 200000))⟩,
    ⟨45, true, ((mkRat (156163) 1000000))⟩,
    ⟨59, true, ((mkRat (115341) 1000000))⟩,
    ⟨147, true, ((mkRat (1712) 15625))⟩,
    ⟨123, true, ((mkRat (4323) 31250))⟩,
    ⟨238, true, ((mkRat (2483) 25000))⟩,
    ⟨46, true, ((mkRat (158259) 1000000))⟩,
    ⟨489, true, ((mkRat (42697) 200000))⟩,
    ⟨569, true, ((mkRat (12889) 125000))⟩,
    ⟨178, true, ((mkRat (10613) 100000))⟩,
    ⟨78, true, ((mkRat (158641) 1000000))⟩,
    ⟨57, true, ((mkRat (116413) 1000000))⟩,
    ⟨567, true, ((mkRat (122987) 1000000))⟩,
    ⟨568, true, ((mkRat (116817) 1000000))⟩,
    ⟨135, true, ((mkRat (5211) 40000))⟩,
    ⟨168, true, ((mkRat (1628) 15625))⟩,
    ⟨245, true, ((mkRat (12411) 100000))⟩,
    ⟨89, true, ((mkRat (47691) 250000))⟩,
    ⟨156, true, ((mkRat (51463) 500000))⟩,
    ⟨479, true, ((mkRat (199547) 1000000))⟩,
    ⟨26, true, ((mkRat (297189) 1000000))⟩,
    ⟨36, false, ((mkRat (369447) 500000))⟩,
    ⟨38, true, ((mkRat (469079) 1000000))⟩,
    ⟨458, false, ((mkRat (567491) 1000000))⟩,
    ⟨68, false, ((mkRat (507381) 1000000))⟩,
    ⟨67, true, ((mkRat (831) 2500))⟩,
    ⟨68, true, ((mkRat (302817) 1000000))⟩,
    ⟨158, true, ((mkRat (64787) 200000))⟩,
    ⟨348, true, ((mkRat (79897) 200000))⟩,
    ⟨458, true, ((mkRat (360831) 1000000))⟩,
    ⟨459, true, ((mkRat (36139) 125000))⟩,
    ⟨356, true, ((mkRat (4121) 31250))⟩,
    ⟨257, true, ((mkRat (187477) 1000000))⟩,
    ⟨367, true, ((mkRat (340813) 1000000))⟩,
    ⟨145, true, ((mkRat (11641) 100000))⟩,
    ⟨35, true, ((mkRat (38151) 200000))⟩,
    ⟨45, false, ((mkRat (362823) 1000000))⟩,
    ⟨59, true, ((mkRat (11551) 100000))⟩,
    ⟨345, false, ((mkRat (38229) 62500))⟩,
    ⟨236, true, ((mkRat (116477) 1000000))⟩,
    ⟨235, true, ((mkRat (101287) 1000000))⟩,
    ⟨15, true, ((mkRat (5181) 31250))⟩,
    ⟨25, true, ((mkRat (49553) 500000))⟩,
    ⟨45, true, ((mkRat (78107) 500000))⟩,
    ⟨256, true, ((mkRat (52631) 500000))⟩,
    ⟨46, true, ((mkRat (6347) 40000))⟩,
    ⟨39, true, ((mkRat (35831) 200000))⟩,
    ⟨16, true, ((mkRat (210861) 1000000))⟩,
    ⟨13, true, ((mkRat (243411) 500000))⟩,
    ⟨24, true, ((mkRat (37943) 100000))⟩,
    ⟨26, true, ((mkRat (37171) 125000))⟩,
    ⟨37, true, ((mkRat (73031) 200000))⟩,
    ⟨68, false, ((mkRat (101393) 200000))⟩,
    ⟨15, true, ((mkRat (165991) 1000000))⟩,
    ⟨27, true, ((mkRat (25639) 125000))⟩,
    ⟨28, true, ((mkRat (30617) 125000))⟩,
    ⟨25, true, ((mkRat (49741) 500000))⟩,
    ⟨35, true, ((mkRat (2981) 15625))⟩,
    ⟨36, true, ((mkRat (42019) 100000))⟩,
    ⟨45, true, ((mkRat (78209) 500000))⟩,
    ⟨59, true, ((mkRat (11557) 100000))⟩,
    ⟨147, true, ((mkRat (109569) 1000000))⟩,
    ⟨123, true, ((mkRat (1109) 8000))⟩,
    ⟨238, true, ((mkRat (49677) 500000))⟩,
    ⟨46, true, ((mkRat (79353) 500000))⟩,
    ⟨489, true, ((mkRat (53487) 250000))⟩,
    ⟨569, true, ((mkRat (103729) 1000000))⟩,
    ⟨78, true, ((mkRat (397) 2500))⟩,
    ⟨57, true, ((mkRat (58319) 500000))⟩,
    ⟨567, true, ((mkRat (61599) 500000))⟩,
    ⟨568, true, ((mkRat (29229) 250000))⟩,
    ⟨135, true, ((mkRat (130319) 1000000))⟩,
    ⟨168, true, ((mkRat (104241) 1000000))⟩,
    ⟨245, true, ((mkRat (62123) 500000))⟩,
    ⟨89, true, ((mkRat (190937) 1000000))⟩,
    ⟨156, true, ((mkRat (102937) 1000000))⟩,
    ⟨479, true, ((mkRat (199663) 1000000))⟩,
    ⟨26, true, ((mkRat (18609) 62500))⟩,
    ⟨36, false, ((mkRat (738447) 1000000))⟩,
    ⟨38, true, ((mkRat (470229) 1000000))⟩,
    ⟨458, false, ((mkRat (141809) 250000))⟩,
    ⟨68, false, ((mkRat (253467) 500000))⟩,
    ⟨67, true, ((mkRat (83209) 250000))⟩,
    ⟨68, true, ((mkRat (75729) 250000))⟩,
    ⟨158, true, ((mkRat (162047) 500000))⟩,
    ⟨348, true, ((mkRat (99987) 250000))⟩,
    ⟨458, true, ((mkRat (36093) 100000))⟩,
    ⟨459, true, ((mkRat (289729) 1000000))⟩,
    ⟨356, true, ((mkRat (66049) 500000))⟩,
    ⟨257, true, ((mkRat (46953) 250000))⟩,
    ⟨367, true, ((mkRat (341001) 1000000))⟩,
    ⟨145, true, ((mkRat (14553) 125000))⟩,
    ⟨35, true, ((mkRat (191121) 1000000))⟩,
    ⟨45, false, ((mkRat (90681) 250000))⟩,
    ⟨59, true, ((mkRat (115603) 1000000))⟩,
    ⟨345, false, ((mkRat (305571) 500000))⟩,
    ⟨236, true, ((mkRat (23299) 200000))⟩,
    ⟨235, true, ((mkRat (50647) 500000))⟩,
    ⟨15, true, ((mkRat (83001) 500000))⟩,
    ⟨25, true, ((mkRat (99557) 1000000))⟩,
    ⟨45, true, ((mkRat (156433) 1000000))⟩,
    ⟨256, true, ((mkRat (105303) 1000000))⟩,
    ⟨46, true, ((mkRat (39711) 250000))⟩,
    ⟨39, true, ((mkRat (89653) 500000))⟩,
    ⟨16, true, ((mkRat (21097) 100000))⟩,
    ⟨13, true, ((mkRat (243721) 500000))⟩,
    ⟨24, true, ((mkRat (95059) 250000))⟩,
    ⟨26, true, ((mkRat (14893) 50000))⟩,
    ⟨37, true, ((mkRat (182653) 500000))⟩,
    ⟨68, false, ((mkRat (126699) 250000))⟩,
    ⟨15, true, ((mkRat (166067) 1000000))⟩,
    ⟨27, true, ((mkRat (205467) 1000000))⟩,
    ⟨28, true, ((mkRat (768) 3125))⟩,
    ⟨25, true, ((mkRat (99757) 1000000))⟩,
    ⟨35, true, ((mkRat (19113) 100000))⟩,
    ⟨36, true, ((mkRat (420619) 1000000))⟩,
    ⟨45, true, ((mkRat (156501) 1000000))⟩,
    ⟨59, true, ((mkRat (57811) 500000))⟩,
    ⟨123, true, ((mkRat (69349) 500000))⟩,
    ⟨238, true, ((mkRat (99363) 1000000))⟩,
    ⟨46, true, ((mkRat (79427) 500000))⟩,
    ⟨489, true, ((mkRat (214033) 1000000))⟩,
    ⟨569, true, ((mkRat (103929) 1000000))⟩,
    ⟨78, true, ((mkRat (158831) 1000000))⟩,
    ⟨57, true, ((mkRat (116689) 1000000))⟩,
    ⟨567, true, ((mkRat (123277) 1000000))⟩,
    ⟨568, true, ((mkRat (116943) 1000000))⟩,
    ⟨135, true, ((mkRat (130333) 1000000))⟩,
    ⟨168, true, ((mkRat (20851) 200000))⟩,
    ⟨245, true, ((mkRat (124327) 1000000))⟩,
    ⟨89, true, ((mkRat (191003) 1000000))⟩,
    ⟨156, true, ((mkRat (5147) 50000))⟩,
    ⟨479, true, ((mkRat (19971) 100000))⟩,
    ⟨26, true, ((mkRat (14903) 50000))⟩,
    ⟨36, false, ((mkRat (738299) 1000000))⟩,
    ⟨38, true, ((mkRat (117673) 250000))⟩,
    ⟨458, false, ((mkRat (567153) 1000000))⟩,
    ⟨68, false, ((mkRat (253393) 500000))⟩,
    ⟨67, true, ((mkRat (166483) 500000))⟩,
    ⟨68, true, ((mkRat (302943) 1000000))⟩,
    ⟨158, true, ((mkRat (162069) 500000))⟩,
    ⟨348, true, ((mkRat (400033) 1000000))⟩,
    ⟨458, true, ((mkRat (360957) 1000000))⟩,
    ⟨459, true, ((mkRat (289929) 1000000))⟩,
    ⟨356, true, ((mkRat (132149) 1000000))⟩,
    ⟨257, true, ((mkRat (187953) 1000000))⟩,
    ⟨367, true, ((mkRat (341043) 1000000))⟩,
    ⟨145, true, ((mkRat (116429) 1000000))⟩,
    ⟨35, true, ((mkRat (95629) 500000))⟩,
    ⟨45, false, ((mkRat (362697) 1000000))⟩,
    ⟨59, true, ((mkRat (23127) 200000))⟩,
    ⟨345, false, ((mkRat (76373) 125000))⟩,
    ⟨236, true, ((mkRat (116499) 1000000))⟩,
    ⟨235, true, ((mkRat (6331) 62500))⟩,
    ⟨15, true, ((mkRat (16607) 100000))⟩,
    ⟨25, true, ((mkRat (24949) 250000))⟩,
    ⟨45, true, ((mkRat (78253) 500000))⟩,
    ⟨256, true, ((mkRat (2633) 25000))⟩,
    ⟨46, true, ((mkRat (9931) 62500))⟩,
    ⟨39, true, ((mkRat (22421) 125000))⟩,
    ⟨16, true, ((mkRat (105503) 500000))⟩,
    ⟨13, true, ((mkRat (487661) 1000000))⟩,
    ⟨24, true, ((mkRat (380629) 1000000))⟩,
    ⟨26, true, ((mkRat (74529) 250000))⟩,
    ⟨37, true, ((mkRat (45671) 125000))⟩,
    ⟨68, false, ((mkRat (63343) 125000))⟩,
    ⟨15, true, ((mkRat (16609) 100000))⟩,
    ⟨27, true, ((mkRat (51409) 250000))⟩,
    ⟨28, true, ((mkRat (61531) 250000))⟩,
    ⟨25, true, ((mkRat (99881) 1000000))⟩,
    ⟨35, true, ((mkRat (191261) 1000000))⟩,
    ⟨36, true, ((mkRat (13149) 31250))⟩,
    ⟨45, true, ((mkRat (156527) 1000000))⟩,
    ⟨59, true, ((mkRat (115641) 1000000))⟩,
    ⟨123, true, ((mkRat (34681) 250000))⟩,
    ⟨238, true, ((mkRat (49683) 500000))⟩,
    ⟨46, true, ((mkRat (158899) 1000000))⟩,
    ⟨489, true, ((mkRat (214067) 1000000))⟩,
    ⟨569, true, ((mkRat (103993) 1000000))⟩,
    ⟨78, true, ((mkRat (158843) 1000000))⟩,
    ⟨57, true, ((mkRat (29177) 250000))⟩,
    ⟨567, true, ((mkRat (123301) 1000000))⟩,
    ⟨568, true, ((mkRat (116951) 1000000))⟩,
    ⟨135, true, ((mkRat (130337) 1000000))⟩,
    ⟨168, true, ((mkRat (104259) 1000000))⟩,
    ⟨245, true, ((mkRat (124363) 1000000))⟩,
    ⟨89, true, ((mkRat (38203) 200000))⟩,
    ⟨156, true, ((mkRat (102941) 1000000))⟩,
    ⟨479, true, ((mkRat (199719) 1000000))⟩,
    ⟨26, true, ((mkRat (298201) 1000000))⟩,
    ⟨36, false, ((mkRat (369127) 500000))⟩,
    ⟨38, true, ((mkRat (470777) 1000000))⟩,
    ⟨458, false, ((mkRat (567127) 1000000))⟩,
    ⟨68, false, ((mkRat (506741) 1000000))⟩,
    ⟨67, true, ((mkRat (333009) 1000000))⟩,
    ⟨68, true, ((mkRat (302951) 1000000))⟩,
    ⟨158, true, ((mkRat (324151) 1000000))⟩,
    ⟨348, true, ((mkRat (400067) 1000000))⟩,
    ⟨458, true, ((mkRat (72193) 200000))⟩,
    ⟨459, true, ((mkRat (289993) 1000000))⟩,
    ⟨356, true, ((mkRat (66083) 500000))⟩,
    ⟨257, true, ((mkRat (188019) 1000000))⟩,
    ⟨367, true, ((mkRat (170529) 500000))⟩,
    ⟨145, true, ((mkRat (11643) 100000))⟩,
    ⟨45, false, ((mkRat (362689) 1000000))⟩,
    ⟨345, false, ((mkRat (610933) 1000000))⟩,
    ⟨236, true, ((mkRat (116501) 1000000))⟩,
    ⟨15, true, ((mkRat (166091) 1000000))⟩,
    ⟨25, true, ((mkRat (99897) 1000000))⟩,
    ⟨45, true, ((mkRat (9783) 62500))⟩,
    ⟨256, true, ((mkRat (6583) 62500))⟩,
    ⟨46, true, ((mkRat (2483) 15625))⟩,
    ⟨39, true, ((mkRat (179379) 1000000))⟩,
    ⟨16, true, ((mkRat (211017) 1000000))⟩,
    ⟨24, true, ((mkRat (95197) 250000))⟩,
    ⟨26, true, ((mkRat (11929) 40000))⟩,
    ⟨37, true, ((mkRat (365379) 1000000))⟩,
    ⟨68, false, ((mkRat (63341) 125000))⟩,
    ⟨15, true, ((mkRat (83049) 500000))⟩,
    ⟨27, true, ((mkRat (205699) 1000000))⟩,
    ⟨28, true, ((mkRat (246233) 1000000))⟩,
    ⟨25, true, ((mkRat (24981) 250000))⟩,
    ⟨35, true, ((mkRat (19129) 100000))⟩,
    ⟨36, true, ((mkRat (210401) 500000))⟩,
    ⟨45, true, ((mkRat (31307) 200000))⟩,
    ⟨59, true, ((mkRat (23129) 200000))⟩,
    ⟨46, true, ((mkRat (79457) 500000))⟩,
    ⟨489, true, ((mkRat (107037) 500000))⟩,
    ⟨569, true, ((mkRat (26003) 250000))⟩,
    ⟨78, true, ((mkRat (31769) 200000))⟩,
    ⟨57, true, ((mkRat (14589) 125000))⟩,
    ⟨567, true, ((mkRat (123309) 1000000))⟩,
    ⟨568, true, ((mkRat (116953) 1000000))⟩,
    ⟨135, true, ((mkRat (130339) 1000000))⟩,
    ⟨168, true, ((mkRat (104261) 1000000))⟩,
    ⟨245, true, ((mkRat (199) 1600))⟩,
    ⟨89, true, ((mkRat (9551) 50000))⟩,
    ⟨479, true, ((mkRat (99861) 500000))⟩,
    ⟨26, true, ((mkRat (74563) 250000))⟩,
    ⟨38, true, ((mkRat (470811) 1000000))⟩,
    ⟨458, false, ((mkRat (567119) 1000000))⟩,
    ⟨68, false, ((mkRat (253363) 500000))⟩,
    ⟨67, true, ((mkRat (333021) 1000000))⟩,
    ⟨68, true, ((mkRat (302953) 1000000))⟩,
    ⟨158, true, ((mkRat (64831) 200000))⟩,
    ⟨348, true, ((mkRat (200037) 500000))⟩,
    ⟨458, true, ((mkRat (360967) 1000000))⟩,
    ⟨459, true, ((mkRat (72503) 250000))⟩,
    ⟨356, true, ((mkRat (13217) 100000))⟩,
    ⟨257, true, ((mkRat (47011) 250000))⟩,
    ⟨367, true, ((mkRat (341061) 1000000))⟩,
    ⟨59, true, ((mkRat (57823) 500000))⟩,
    ⟨345, false, ((mkRat (305459) 500000))⟩,
    ⟨235, true, ((mkRat (101297) 1000000))⟩,
    ⟨25, true, ((mkRat (99929) 1000000))⟩,
    ⟨45, true, ((mkRat (19567) 125000))⟩,
    ⟨256, true, ((mkRat (105331) 1000000))⟩,
    ⟨46, true, ((mkRat (79459) 500000))⟩,
    ⟨39, true, ((mkRat (179383) 1000000))⟩,
    ⟨16, true, ((mkRat (10551) 50000))⟩,
    ⟨24, true, ((mkRat (9521) 25000))⟩,
    ⟨26, true, ((mkRat (14913) 50000))⟩,
    ⟨37, true, ((mkRat (365383) 1000000))⟩,
    ⟨68, false, ((mkRat (253361) 500000))⟩,
    ⟨15, true, ((mkRat (1661) 10000))⟩,
    ⟨27, true, ((mkRat (5143) 25000))⟩,
    ⟨28, true, ((mkRat (24627) 100000))⟩,
    ⟨25, true, ((mkRat (99939) 1000000))⟩,
    ⟨35, true, ((mkRat (191301) 1000000))⟩,
    ⟨36, true, ((mkRat (84163) 200000))⟩,
    ⟨45, true, ((mkRat (78269) 500000))⟩,
    ⟨489, true, ((mkRat (53519) 250000))⟩,
    ⟨57, true, ((mkRat (58357) 500000))⟩,
    ⟨567, true, ((mkRat (123311) 1000000))⟩,
    ⟨568, true, ((mkRat (58477) 500000))⟩,
    ⟨245, true, ((mkRat (6219) 50000))⟩,
    ⟨479, true, ((mkRat (199723) 1000000))⟩,
    ⟨26, true, ((mkRat (29827) 100000))⟩,
    ⟨38, true, ((mkRat (235409) 500000))⟩,
    ⟨458, false, ((mkRat (141779) 250000))⟩,
    ⟨67, true, ((mkRat (13321) 40000))⟩,
    ⟨68, true, ((mkRat (151477) 500000))⟩,
    ⟨158, true, ((mkRat (81039) 250000))⟩,
    ⟨347, true, ((mkRat (385723) 1000000))⟩,
    ⟨348, true, ((mkRat (100019) 250000))⟩,
    ⟨458, true, ((mkRat (45121) 125000))⟩,
    ⟨356, true, ((mkRat (33043) 250000))⟩,
    ⟨257, true, ((mkRat (47013) 250000))⟩,
    ⟨16, false, ((mkRat (441257) 1000000))⟩,
    ⟨367, true, ((mkRat (170531) 500000))⟩,
    ⟨15, false, ((mkRat (81539) 200000))⟩,
    ⟨35, true, ((mkRat (191303) 1000000))⟩,
    ⟨345, false, ((mkRat (610913) 1000000))⟩,
    ⟨25, true, ((mkRat (4997) 50000))⟩,
    ⟨256, true, ((mkRat (26333) 250000))⟩,
    ⟨46, true, ((mkRat (158919) 1000000))⟩,
    ⟨16, true, ((mkRat (211021) 1000000))⟩,
    ⟨24, true, ((mkRat (190429) 500000))⟩,
    ⟨26, true, ((mkRat (9321) 31250))⟩,
    ⟨68, false, ((mkRat (506721) 1000000))⟩,
    ⟨15, true, ((mkRat (166101) 1000000))⟩,
    ⟨28, true, ((mkRat (123141) 500000))⟩,
    ⟨25, true, ((mkRat (99943) 1000000))⟩,
    ⟨489, true, ((mkRat (214077) 1000000))⟩,
    ⟨567, true, ((mkRat (7707) 62500))⟩,
    ⟨245, true, ((mkRat (124381) 1000000))⟩,
    ⟨13, true, ((mkRat (487743) 1000000))⟩,
    ⟨24, true, ((mkRat (190431) 500000))⟩,
    ⟨67, true, ((mkRat (166513) 500000))⟩,
    ⟨348, true, ((mkRat (400077) 1000000))⟩]
theorem bittt_node_rpmpmmpmmmppStage0Records_eq : bittt_node_rpmpmmpmmmppStage0Records = bittt_node_rpmpmmpmmmppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmmmppStage0Area0_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area1_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area2_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area3_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area4_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area5_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area6_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area7_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area8_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area9_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area10_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area11_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area12_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area13_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area14_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area15_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area16_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area17_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area18_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area19_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area20_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area21_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area22_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area23_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area24_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area25_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area26_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area27_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area28_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area29_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area30_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area31_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area32_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area33_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area34_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area35_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area36_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area37_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area38_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area39_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area40_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area41_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area42_checked :
    bittt_node_rpmpmmpmmmppStage0.area.checkSlice .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records (504,6) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Area_checked :
    bittt_node_rpmpmmpmmmppStage0.area.check .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmmmppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 6)] bittt_node_rpmpmmpmmmppStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpmmmppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmmppStage0Area0_checked, bittt_node_rpmpmmpmmmppStage0Area1_checked, bittt_node_rpmpmmpmmmppStage0Area2_checked, bittt_node_rpmpmmpmmmppStage0Area3_checked, bittt_node_rpmpmmpmmmppStage0Area4_checked, bittt_node_rpmpmmpmmmppStage0Area5_checked, bittt_node_rpmpmmpmmmppStage0Area6_checked, bittt_node_rpmpmmpmmmppStage0Area7_checked, bittt_node_rpmpmmpmmmppStage0Area8_checked, bittt_node_rpmpmmpmmmppStage0Area9_checked, bittt_node_rpmpmmpmmmppStage0Area10_checked, bittt_node_rpmpmmpmmmppStage0Area11_checked, bittt_node_rpmpmmpmmmppStage0Area12_checked, bittt_node_rpmpmmpmmmppStage0Area13_checked, bittt_node_rpmpmmpmmmppStage0Area14_checked, bittt_node_rpmpmmpmmmppStage0Area15_checked, bittt_node_rpmpmmpmmmppStage0Area16_checked, bittt_node_rpmpmmpmmmppStage0Area17_checked, bittt_node_rpmpmmpmmmppStage0Area18_checked, bittt_node_rpmpmmpmmmppStage0Area19_checked, bittt_node_rpmpmmpmmmppStage0Area20_checked, bittt_node_rpmpmmpmmmppStage0Area21_checked, bittt_node_rpmpmmpmmmppStage0Area22_checked, bittt_node_rpmpmmpmmmppStage0Area23_checked, bittt_node_rpmpmmpmmmppStage0Area24_checked, bittt_node_rpmpmmpmmmppStage0Area25_checked, bittt_node_rpmpmmpmmmppStage0Area26_checked, bittt_node_rpmpmmpmmmppStage0Area27_checked, bittt_node_rpmpmmpmmmppStage0Area28_checked, bittt_node_rpmpmmpmmmppStage0Area29_checked, bittt_node_rpmpmmpmmmppStage0Area30_checked, bittt_node_rpmpmmpmmmppStage0Area31_checked, bittt_node_rpmpmmpmmmppStage0Area32_checked, bittt_node_rpmpmmpmmmppStage0Area33_checked, bittt_node_rpmpmmpmmmppStage0Area34_checked, bittt_node_rpmpmmpmmmppStage0Area35_checked, bittt_node_rpmpmmpmmmppStage0Area36_checked, bittt_node_rpmpmmpmmmppStage0Area37_checked, bittt_node_rpmpmmpmmmppStage0Area38_checked, bittt_node_rpmpmmpmmmppStage0Area39_checked, bittt_node_rpmpmmpmmmppStage0Area40_checked, bittt_node_rpmpmmpmmmppStage0Area41_checked, bittt_node_rpmpmmpmmmppStage0Area42_checked]

theorem bittt_node_rpmpmmpmmmppStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpmmmppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpmmmppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmpmmmppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Factors3_checked :
    (listSlice bittt_node_rpmpmmpmmmppStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Factors4_checked :
    (listSlice bittt_node_rpmpmmpmmmppStage0.coordinate.factors (32,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Factors_checked : bittt_node_rpmpmmpmmmppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmmppStage0Factors0_checked, bittt_node_rpmpmmpmmmppStage0Factors1_checked, bittt_node_rpmpmmpmmmppStage0Factors2_checked, bittt_node_rpmpmmpmmmppStage0Factors3_checked, bittt_node_rpmpmmpmmmppStage0Factors4_checked]

def bittt_node_rpmpmmpmmmppStage0CutData1 : List Cut := (bittt_node_rpmpmmpmmmppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpmmmppStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (96343) 100000)), ((mkRat (190431) 500000), (mkRat (911247) 1000000)), ((mkRat (102057) 1000000), (mkRat (80019) 200000)), ((mkRat (96517) 1000000), (mkRat (14071) 50000)), ((mkRat (89541) 500000), (mkRat (463) 800)), ((mkRat (30061) 125000), (mkRat (599683) 1000000)), ((mkRat (118339) 500000), (mkRat (22447) 40000)), ((mkRat (15471) 31250), (mkRat (10461) 12500)), ((mkRat (43723) 50000), 1), ((mkRat (528877) 1000000), (mkRat (440701) 500000)), ((mkRat (189497) 250000), (mkRat (440339) 500000)), ((mkRat (132669) 200000), 1), ((mkRat (22687) 31250), (mkRat (872701) 1000000)), ((mkRat (41423) 125000), (mkRat (1741) 2500))]
theorem bittt_node_rpmpmmpmmmppStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0CutData1 = some bittt_node_rpmpmmpmmmppStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppStage0CutData2 : List Cut := (bittt_node_rpmpmmpmmmppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpmmmppStage0CutBox2 : Box := [((mkRat (788029) 1000000), (mkRat (96343) 100000)), ((mkRat (190431) 500000), (mkRat (455567) 500000)), ((mkRat (102057) 1000000), (mkRat (80019) 200000)), ((mkRat (9653) 100000), (mkRat (14071) 50000)), ((mkRat (89541) 500000), (mkRat (463) 800)), ((mkRat (30061) 125000), (mkRat (599683) 1000000)), ((mkRat (118339) 500000), (mkRat (22447) 40000)), ((mkRat (15471) 31250), (mkRat (10461) 12500)), ((mkRat (43723) 50000), 1), ((mkRat (16531) 31250), (mkRat (440701) 500000)), ((mkRat (94753) 125000), (mkRat (440339) 500000)), ((mkRat (132669) 200000), 1), ((mkRat (22687) 31250), (mkRat (872701) 1000000)), ((mkRat (41423) 125000), (mkRat (1741) 2500))]
theorem bittt_node_rpmpmmpmmmppStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmppStage0CutBox1 bittt_node_rpmpmmpmmmppStage0CutData2 = some bittt_node_rpmpmmpmmmppStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppStage0CutData3 : List Cut := (bittt_node_rpmpmmpmmmppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpmmmppStage0CutBox3 : Box := [((mkRat (788029) 1000000), (mkRat (96343) 100000)), ((mkRat (190431) 500000), (mkRat (455567) 500000)), ((mkRat (102057) 1000000), (mkRat (93701) 500000)), ((mkRat (9653) 100000), (mkRat (14071) 50000)), ((mkRat (89541) 500000), (mkRat (463) 800)), ((mkRat (30061) 125000), (mkRat (599683) 1000000)), ((mkRat (118339) 500000), (mkRat (22447) 40000)), ((mkRat (15471) 31250), (mkRat (10461) 12500)), ((mkRat (175117) 200000), 1), ((mkRat (796057) 1000000), (mkRat (440701) 500000)), ((mkRat (94753) 125000), (mkRat (440339) 500000)), ((mkRat (219477) 250000), 1), ((mkRat (22687) 31250), (mkRat (872701) 1000000)), ((mkRat (41423) 125000), (mkRat (1741) 2500))]
theorem bittt_node_rpmpmmpmmmppStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmppStage0CutBox2 bittt_node_rpmpmmpmmmppStage0CutData3 = some bittt_node_rpmpmmpmmmppStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppStage0CutData4 : List Cut := (bittt_node_rpmpmmpmmmppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpmmmppStage0CutBox4 : Box := [((mkRat (788029) 1000000), (mkRat (28981) 31250)), ((mkRat (190431) 500000), (mkRat (455567) 500000)), ((mkRat (102057) 1000000), (mkRat (93701) 500000)), ((mkRat (97713) 1000000), (mkRat (14071) 50000)), ((mkRat (89541) 500000), (mkRat (463) 800)), ((mkRat (30061) 125000), (mkRat (599683) 1000000)), ((mkRat (118339) 500000), (mkRat (22447) 40000)), ((mkRat (15471) 31250), (mkRat (10461) 12500)), ((mkRat (175117) 200000), 1), ((mkRat (796057) 1000000), (mkRat (881221) 1000000)), ((mkRat (94753) 125000), (mkRat (440339) 500000)), ((mkRat (457139) 500000), 1), ((mkRat (22687) 31250), (mkRat (872701) 1000000)), ((mkRat (41423) 125000), (mkRat (1741) 2500))]
theorem bittt_node_rpmpmmpmmmppStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmppStage0CutBox3 bittt_node_rpmpmmpmmmppStage0CutData4 = some bittt_node_rpmpmmpmmmppStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppStage0CutData5 : List Cut := (bittt_node_rpmpmmpmmmppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpmmmppStage0CutBox5 : Box := [((mkRat (788029) 1000000), (mkRat (891919) 1000000)), ((mkRat (19887) 50000), (mkRat (455567) 500000)), ((mkRat (102057) 1000000), (mkRat (93701) 500000)), ((mkRat (97713) 1000000), (mkRat (14071) 50000)), ((mkRat (46557) 250000), (mkRat (517361) 1000000)), ((mkRat (30061) 125000), (mkRat (269487) 500000)), ((mkRat (118339) 500000), (mkRat (22447) 40000)), ((mkRat (15471) 31250), (mkRat (10461) 12500)), ((mkRat (175117) 200000), 1), ((mkRat (796057) 1000000), (mkRat (881221) 1000000)), ((mkRat (94753) 125000), (mkRat (440339) 500000)), ((mkRat (457139) 500000), 1), ((mkRat (22687) 31250), (mkRat (872701) 1000000)), ((mkRat (41423) 125000), (mkRat (1741) 2500))]
theorem bittt_node_rpmpmmpmmmppStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmppStage0CutBox4 bittt_node_rpmpmmpmmmppStage0CutData5 = some bittt_node_rpmpmmpmmmppStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppStage0CutData6 : List Cut := (bittt_node_rpmpmmpmmmppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpmmmppStage0CutBox6 : Box := [((mkRat (788029) 1000000), (mkRat (891919) 1000000)), ((mkRat (19887) 50000), (mkRat (455567) 500000)), ((mkRat (102057) 1000000), (mkRat (93701) 500000)), ((mkRat (97713) 1000000), (mkRat (14071) 50000)), ((mkRat (46557) 250000), (mkRat (517361) 1000000)), ((mkRat (30061) 125000), (mkRat (269487) 500000)), ((mkRat (118339) 500000), (mkRat (559951) 1000000)), ((mkRat (15471) 31250), (mkRat (403563) 500000)), ((mkRat (55459) 62500), 1), ((mkRat (796057) 1000000), (mkRat (881221) 1000000)), ((mkRat (94753) 125000), (mkRat (440339) 500000)), ((mkRat (457139) 500000), 1), ((mkRat (22687) 31250), (mkRat (872701) 1000000)), ((mkRat (165907) 500000), (mkRat (642669) 1000000))]
theorem bittt_node_rpmpmmpmmmppStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmppStage0CutBox5 bittt_node_rpmpmmpmmmppStage0CutData6 = some bittt_node_rpmpmmpmmmppStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppStage0CutData7 : List Cut := (bittt_node_rpmpmmpmmmppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpmmmppStage0CutBox7 : Box := [((mkRat (788029) 1000000), (mkRat (891919) 1000000)), ((mkRat (19887) 50000), (mkRat (454259) 500000)), ((mkRat (102057) 1000000), (mkRat (93701) 500000)), ((mkRat (97713) 1000000), (mkRat (14071) 50000)), ((mkRat (46557) 250000), (mkRat (417447) 1000000)), ((mkRat (132481) 500000), (mkRat (269487) 500000)), ((mkRat (242637) 1000000), (mkRat (559951) 1000000)), ((mkRat (15471) 31250), (mkRat (403563) 500000)), ((mkRat (55459) 62500), 1), ((mkRat (796057) 1000000), (mkRat (881221) 1000000)), ((mkRat (94753) 125000), (mkRat (440339) 500000)), ((mkRat (457139) 500000), 1), ((mkRat (22687) 31250), (mkRat (865899) 1000000)), ((mkRat (165907) 500000), (mkRat (642669) 1000000))]
theorem bittt_node_rpmpmmpmmmppStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmppStage0CutBox6 bittt_node_rpmpmmpmmmppStage0CutData7 = some bittt_node_rpmpmmpmmmppStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppStage0CutData8 : List Cut := (bittt_node_rpmpmmpmmmppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpmmmppStage0CutBox8 : Box := [((mkRat (788029) 1000000), (mkRat (891919) 1000000)), ((mkRat (19887) 50000), (mkRat (454259) 500000)), ((mkRat (102057) 1000000), (mkRat (93701) 500000)), ((mkRat (97713) 1000000), (mkRat (14071) 50000)), ((mkRat (46557) 250000), (mkRat (417447) 1000000)), ((mkRat (298933) 1000000), (mkRat (269487) 500000)), ((mkRat (242637) 1000000), (mkRat (559951) 1000000)), ((mkRat (263089) 500000), (mkRat (199081) 250000)), ((mkRat (55459) 62500), 1), ((mkRat (796057) 1000000), (mkRat (881221) 1000000)), ((mkRat (94753) 125000), (mkRat (440339) 500000)), ((mkRat (457139) 500000), 1), ((mkRat (363211) 500000), (mkRat (865899) 1000000)), ((mkRat (165907) 500000), (mkRat (642669) 1000000))]
theorem bittt_node_rpmpmmpmmmppStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmppStage0CutBox7 bittt_node_rpmpmmpmmmppStage0CutData8 = some bittt_node_rpmpmmpmmmppStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppStage0CutData9 : List Cut := (bittt_node_rpmpmmpmmmppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpmmmppStage0CutBox9 : Box := [((mkRat (788029) 1000000), (mkRat (891919) 1000000)), ((mkRat (496259) 1000000), (mkRat (891919) 1000000)), ((mkRat (104269) 1000000), (mkRat (93701) 500000)), ((mkRat (97713) 1000000), (mkRat (14071) 50000)), ((mkRat (46557) 250000), (mkRat (417447) 1000000)), ((mkRat (298933) 1000000), (mkRat (269487) 500000)), ((mkRat (242637) 1000000), (mkRat (435701) 1000000)), ((mkRat (119179) 200000), (mkRat (199081) 250000)), ((mkRat (55459) 62500), 1), ((mkRat (796057) 1000000), (mkRat (881221) 1000000)), ((mkRat (94753) 125000), (mkRat (440339) 500000)), ((mkRat (457139) 500000), 1), ((mkRat (363211) 500000), (mkRat (865899) 1000000)), ((mkRat (165907) 500000), (mkRat (642669) 1000000))]
theorem bittt_node_rpmpmmpmmmppStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmppStage0CutBox8 bittt_node_rpmpmmpmmmppStage0CutData9 = some bittt_node_rpmpmmpmmmppStage0CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppStage0CutData10 : List Cut := (bittt_node_rpmpmmpmmmppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpmmmppStage0CutBox10 : Box := [((mkRat (788029) 1000000), (mkRat (891919) 1000000)), ((mkRat (496259) 1000000), (mkRat (891919) 1000000)), ((mkRat (104269) 1000000), (mkRat (93701) 500000)), ((mkRat (104269) 1000000), (mkRat (204181) 1000000)), ((mkRat (46557) 250000), (mkRat (417447) 1000000)), ((mkRat (298933) 1000000), (mkRat (269487) 500000)), ((mkRat (242637) 1000000), (mkRat (435701) 1000000)), ((mkRat (119179) 200000), (mkRat (199081) 250000)), ((mkRat (906991) 1000000), 1), ((mkRat (796057) 1000000), (mkRat (881221) 1000000)), ((mkRat (97917) 125000), (mkRat (440151) 500000)), ((mkRat (457139) 500000), 1), ((mkRat (363211) 500000), (mkRat (865899) 1000000)), ((mkRat (165907) 500000), (mkRat (642669) 1000000))]
theorem bittt_node_rpmpmmpmmmppStage0Cut10_checked : fastRefineBox (bittt_node_rpmpmmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmppStage0CutBox9 bittt_node_rpmpmmpmmmppStage0CutData10 = some bittt_node_rpmpmmpmmmppStage0CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppStage0CutData11 : List Cut := (bittt_node_rpmpmmpmmmppStage0.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpmmmppStage0CutBox11 : Box := [((mkRat (788029) 1000000), (mkRat (879233) 1000000)), ((mkRat (496259) 1000000), (mkRat (891919) 1000000)), ((mkRat (104269) 1000000), (mkRat (187221) 1000000)), ((mkRat (104269) 1000000), (mkRat (204181) 1000000)), ((mkRat (46557) 250000), (mkRat (417447) 1000000)), ((mkRat (298933) 1000000), (mkRat (269487) 500000)), ((mkRat (242637) 1000000), (mkRat (435701) 1000000)), ((mkRat (119179) 200000), (mkRat (199081) 250000)), ((mkRat (906991) 1000000), 1), ((mkRat (798269) 1000000), (mkRat (5501) 6250)), ((mkRat (97917) 125000), (mkRat (440151) 500000)), ((mkRat (920831) 1000000), 1), ((mkRat (363211) 500000), (mkRat (865899) 1000000)), ((mkRat (165907) 500000), (mkRat (642669) 1000000))]
theorem bittt_node_rpmpmmpmmmppStage0Cut11_checked : fastRefineBox (bittt_node_rpmpmmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmppStage0CutBox10 bittt_node_rpmpmmpmmmppStage0CutData11 = some bittt_node_rpmpmmpmmmppStage0CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppStage0CutData12 : List Cut := (bittt_node_rpmpmmpmmmppStage0.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpmmmppStage0CutBox12 : Box := [((mkRat (788029) 1000000), (mkRat (879233) 1000000)), ((mkRat (496259) 1000000), (mkRat (891919) 1000000)), ((mkRat (104269) 1000000), (mkRat (187221) 1000000)), ((mkRat (104269) 1000000), (mkRat (204181) 1000000)), ((mkRat (37783) 200000), (mkRat (417447) 1000000)), ((mkRat (298933) 1000000), (mkRat (106971) 200000)), ((mkRat (126833) 500000), (mkRat (435701) 1000000)), ((mkRat (119179) 200000), (mkRat (6279) 8000)), ((mkRat (906991) 1000000), 1), ((mkRat (798269) 1000000), (mkRat (5501) 6250)), ((mkRat (97917) 125000), (mkRat (440151) 500000)), ((mkRat (920831) 1000000), 1), ((mkRat (363211) 500000), (mkRat (865899) 1000000)), ((mkRat (165907) 500000), (mkRat (155939) 250000))]
theorem bittt_node_rpmpmmpmmmppStage0Cut12_checked : fastRefineBox (bittt_node_rpmpmmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmppStage0CutBox11 bittt_node_rpmpmmpmmmppStage0CutData12 = some bittt_node_rpmpmmpmmmppStage0CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppStage0CutData13 : List Cut := (bittt_node_rpmpmmpmmmppStage0.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmpmmmppStage0CutBox13 : Box := [((mkRat (788029) 1000000), (mkRat (879233) 1000000)), ((mkRat (496259) 1000000), (mkRat (891919) 1000000)), ((mkRat (104269) 1000000), (mkRat (187221) 1000000)), ((mkRat (104269) 1000000), (mkRat (204181) 1000000)), ((mkRat (215103) 1000000), (mkRat (410319) 1000000)), ((mkRat (298933) 1000000), (mkRat (106971) 200000)), ((mkRat (270933) 1000000), (mkRat (435701) 1000000)), ((mkRat (119179) 200000), (mkRat (6279) 8000)), ((mkRat (906991) 1000000), 1), ((mkRat (798269) 1000000), (mkRat (5501) 6250)), ((mkRat (97917) 125000), (mkRat (440151) 500000)), ((mkRat (920831) 1000000), 1), ((mkRat (363211) 500000), (mkRat (43219) 50000)), ((mkRat (68439) 200000), (mkRat (155939) 250000))]
theorem bittt_node_rpmpmmpmmmppStage0Cut13_checked : fastRefineBox (bittt_node_rpmpmmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmppStage0CutBox12 bittt_node_rpmpmmpmmmppStage0CutData13 = some bittt_node_rpmpmmpmmmppStage0CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppStage0CutData14 : List Cut := (bittt_node_rpmpmmpmmmppStage0.coordinate.updates.drop 65).take 5
def bittt_node_rpmpmmpmmmppStage0CutBox14 : Box := [((mkRat (788029) 1000000), (mkRat (879233) 1000000)), ((mkRat (496259) 1000000), (mkRat (879233) 1000000)), ((mkRat (104269) 1000000), (mkRat (187221) 1000000)), ((mkRat (104269) 1000000), (mkRat (204181) 1000000)), ((mkRat (215103) 1000000), (mkRat (410319) 1000000)), ((mkRat (330651) 1000000), (mkRat (106971) 200000)), ((mkRat (270933) 1000000), (mkRat (42133) 100000)), ((mkRat (313777) 500000), (mkRat (6279) 8000)), ((mkRat (906991) 1000000), 1), ((mkRat (798269) 1000000), (mkRat (5501) 6250)), ((mkRat (97917) 125000), (mkRat (440151) 500000)), ((mkRat (920831) 1000000), 1), ((mkRat (9121) 12500), (mkRat (43219) 50000)), ((mkRat (68439) 200000), (mkRat (155939) 250000))]
theorem bittt_node_rpmpmmpmmmppStage0Cut14_checked : fastRefineBox (bittt_node_rpmpmmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmppStage0CutBox13 bittt_node_rpmpmmpmmmppStage0CutData14 = some bittt_node_rpmpmmpmmmppStage0CutBox14 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppStage0CutData15 : List Cut := (bittt_node_rpmpmmpmmmppStage0.coordinate.updates.drop 70).take 5
def bittt_node_rpmpmmpmmmppStage0CutBox15 : Box := [((mkRat (788029) 1000000), (mkRat (879233) 1000000)), ((mkRat (496739) 1000000), (mkRat (879233) 1000000)), ((mkRat (52887) 500000), (mkRat (187221) 1000000)), ((mkRat (104269) 1000000), (mkRat (2529) 12500)), ((mkRat (215103) 1000000), (mkRat (410319) 1000000)), ((mkRat (330651) 1000000), (mkRat (478477) 1000000)), ((mkRat (270933) 1000000), (mkRat (42133) 100000)), ((mkRat (313777) 500000), (mkRat (6279) 8000)), ((mkRat (906991) 1000000), 1), ((mkRat (798269) 1000000), (mkRat (5501) 6250)), ((mkRat (97917) 125000), (mkRat (440151) 500000)), ((mkRat (920831) 1000000), 1), ((mkRat (9121) 12500), (mkRat (43219) 50000)), ((mkRat (5927) 15625), (mkRat (155939) 250000))]
theorem bittt_node_rpmpmmpmmmppStage0Cut15_checked : fastRefineBox (bittt_node_rpmpmmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmppStage0CutBox14 bittt_node_rpmpmmpmmmppStage0CutData15 = some bittt_node_rpmpmmpmmmppStage0CutBox15 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppStage0CutData16 : List Cut := (bittt_node_rpmpmmpmmmppStage0.coordinate.updates.drop 75).take 5
def bittt_node_rpmpmmpmmmppStage0CutBox16 : Box := [((mkRat (157673) 200000), (mkRat (879233) 1000000)), ((mkRat (496739) 1000000), (mkRat (879233) 1000000)), ((mkRat (52887) 500000), (mkRat (187221) 1000000)), ((mkRat (52887) 500000), (mkRat (2529) 12500)), ((mkRat (215103) 1000000), (mkRat (410319) 1000000)), ((mkRat (330651) 1000000), (mkRat (478477) 1000000)), ((mkRat (270933) 1000000), (mkRat (42133) 100000)), ((mkRat (313777) 500000), (mkRat (6279) 8000)), ((mkRat (457297) 500000), 1), ((mkRat (798269) 1000000), (mkRat (5501) 6250)), ((mkRat (395007) 500000), (mkRat (175981) 200000)), ((mkRat (920831) 1000000), 1), ((mkRat (9121) 12500), (mkRat (43219) 50000)), ((mkRat (5927) 15625), (mkRat (155939) 250000))]
theorem bittt_node_rpmpmmpmmmppStage0Cut16_checked : fastRefineBox (bittt_node_rpmpmmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmppStage0CutBox15 bittt_node_rpmpmmpmmmppStage0CutData16 = some bittt_node_rpmpmmpmmmppStage0CutBox16 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppStage0CutData17 : List Cut := (bittt_node_rpmpmmpmmmppStage0.coordinate.updates.drop 80).take 5
def bittt_node_rpmpmmpmmmppStage0CutBox17 : Box := [((mkRat (157673) 200000), (mkRat (219261) 250000)), ((mkRat (496739) 1000000), (mkRat (879233) 1000000)), ((mkRat (52887) 500000), (mkRat (2327) 12500)), ((mkRat (52887) 500000), (mkRat (2529) 12500)), ((mkRat (215103) 1000000), (mkRat (410319) 1000000)), ((mkRat (330651) 1000000), (mkRat (478477) 1000000)), ((mkRat (270933) 1000000), (mkRat (42133) 100000)), ((mkRat (313777) 500000), (mkRat (6279) 8000)), ((mkRat (457297) 500000), 1), ((mkRat (399887) 500000), (mkRat (439933) 500000)), ((mkRat (395007) 500000), (mkRat (175981) 200000)), ((mkRat (923343) 1000000), 1), ((mkRat (9121) 12500), (mkRat (43219) 50000)), ((mkRat (5927) 15625), (mkRat (155939) 250000))]
theorem bittt_node_rpmpmmpmmmppStage0Cut17_checked : fastRefineBox (bittt_node_rpmpmmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmppStage0CutBox16 bittt_node_rpmpmmpmmmppStage0CutData17 = some bittt_node_rpmpmmpmmmppStage0CutBox17 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppStage0CutData18 : List Cut := (bittt_node_rpmpmmpmmmppStage0.coordinate.updates.drop 85).take 5
def bittt_node_rpmpmmpmmmppStage0CutBox18 : Box := [((mkRat (157673) 200000), (mkRat (219261) 250000)), ((mkRat (12887) 25000), (mkRat (879233) 1000000)), ((mkRat (52887) 500000), (mkRat (2327) 12500)), ((mkRat (52887) 500000), (mkRat (2529) 12500)), ((mkRat (215103) 1000000), (mkRat (410319) 1000000)), ((mkRat (330651) 1000000), (mkRat (478477) 1000000)), ((mkRat (142851) 500000), (mkRat (42133) 100000)), ((mkRat (313777) 500000), (mkRat (384713) 500000)), ((mkRat (230097) 250000), 1), ((mkRat (399887) 500000), (mkRat (439933) 500000)), ((mkRat (395007) 500000), (mkRat (175981) 200000)), ((mkRat (923343) 1000000), 1), ((mkRat (9121) 12500), (mkRat (43219) 50000)), ((mkRat (5927) 15625), (mkRat (153661) 250000))]
theorem bittt_node_rpmpmmpmmmppStage0Cut18_checked : fastRefineBox (bittt_node_rpmpmmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmppStage0CutBox17 bittt_node_rpmpmmpmmmppStage0CutData18 = some bittt_node_rpmpmmpmmmppStage0CutBox18 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppStage0CutData19 : List Cut := (bittt_node_rpmpmmpmmmppStage0.coordinate.updates.drop 90).take 5
def bittt_node_rpmpmmpmmmppStage0CutBox19 : Box := [((mkRat (157673) 200000), (mkRat (219261) 250000)), ((mkRat (12887) 25000), (mkRat (879233) 1000000)), ((mkRat (52887) 500000), (mkRat (2327) 12500)), ((mkRat (52887) 500000), (mkRat (2529) 12500)), ((mkRat (121823) 500000), (mkRat (355247) 1000000)), ((mkRat (361367) 1000000), (mkRat (478477) 1000000)), ((mkRat (18263) 62500), (mkRat (42133) 100000)), ((mkRat (313777) 500000), (mkRat (384713) 500000)), ((mkRat (230097) 250000), 1), ((mkRat (399887) 500000), (mkRat (439933) 500000)), ((mkRat (395007) 500000), (mkRat (175981) 200000)), ((mkRat (923343) 1000000), 1), ((mkRat (9121) 12500), (mkRat (429631) 500000)), ((mkRat (5927) 15625), (mkRat (153661) 250000))]
theorem bittt_node_rpmpmmpmmmppStage0Cut19_checked : fastRefineBox (bittt_node_rpmpmmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmppStage0CutBox18 bittt_node_rpmpmmpmmmppStage0CutData19 = some bittt_node_rpmpmmpmmmppStage0CutBox19 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppStage0CutData20 : List Cut := (bittt_node_rpmpmmpmmmppStage0.coordinate.updates.drop 95).take 5
def bittt_node_rpmpmmpmmmppStage0CutBox20 : Box := [((mkRat (157673) 200000), (mkRat (219261) 250000)), ((mkRat (12887) 25000), (mkRat (219261) 250000)), ((mkRat (52887) 500000), (mkRat (2327) 12500)), ((mkRat (52887) 500000), (mkRat (2529) 12500)), ((mkRat (121823) 500000), (mkRat (355247) 1000000)), ((mkRat (361367) 1000000), (mkRat (478477) 1000000)), ((mkRat (18263) 62500), (mkRat (101281) 250000)), ((mkRat (81367) 125000), (mkRat (384713) 500000)), ((mkRat (230097) 250000), 1), ((mkRat (399887) 500000), (mkRat (439933) 500000)), ((mkRat (395007) 500000), (mkRat (175981) 200000)), ((mkRat (923343) 1000000), 1), ((mkRat (734123) 1000000), (mkRat (429631) 500000)), ((mkRat (77597) 200000), (mkRat (153661) 250000))]
theorem bittt_node_rpmpmmpmmmppStage0Cut20_checked : fastRefineBox (bittt_node_rpmpmmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmppStage0CutBox19 bittt_node_rpmpmmpmmmppStage0CutData20 = some bittt_node_rpmpmmpmmmppStage0CutBox20 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppStage0CutData21 : List Cut := (bittt_node_rpmpmmpmmmppStage0.coordinate.updates.drop 100).take 1
def bittt_node_rpmpmmpmmmppStage0CutBox21 : Box := [((mkRat (157673) 200000), (mkRat (219261) 250000)), ((mkRat (12887) 25000), (mkRat (219261) 250000)), ((mkRat (52887) 500000), (mkRat (2327) 12500)), ((mkRat (52887) 500000), (mkRat (2529) 12500)), ((mkRat (121823) 500000), (mkRat (355247) 1000000)), ((mkRat (361367) 1000000), (mkRat (29319) 62500)), ((mkRat (18263) 62500), (mkRat (101281) 250000)), ((mkRat (81367) 125000), (mkRat (384713) 500000)), ((mkRat (230097) 250000), 1), ((mkRat (399887) 500000), (mkRat (439933) 500000)), ((mkRat (395007) 500000), (mkRat (175981) 200000)), ((mkRat (923343) 1000000), 1), ((mkRat (734123) 1000000), (mkRat (429631) 500000)), ((mkRat (77597) 200000), (mkRat (153661) 250000))]
theorem bittt_node_rpmpmmpmmmppStage0Cut21_checked : fastRefineBox (bittt_node_rpmpmmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmppStage0CutBox20 bittt_node_rpmpmmpmmmppStage0CutData21 = some bittt_node_rpmpmmpmmmppStage0CutBox21 := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0.coordinate.updates = some bittt_node_rpmpmmpmmmppStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpmmmppStage0CutData1 ++ (bittt_node_rpmpmmpmmmppStage0CutData2 ++ (bittt_node_rpmpmmpmmmppStage0CutData3 ++ (bittt_node_rpmpmmpmmmppStage0CutData4 ++ (bittt_node_rpmpmmpmmmppStage0CutData5 ++ (bittt_node_rpmpmmpmmmppStage0CutData6 ++ (bittt_node_rpmpmmpmmmppStage0CutData7 ++ (bittt_node_rpmpmmpmmmppStage0CutData8 ++ (bittt_node_rpmpmmpmmmppStage0CutData9 ++ (bittt_node_rpmpmmpmmmppStage0CutData10 ++ (bittt_node_rpmpmmpmmmppStage0CutData11 ++ (bittt_node_rpmpmmpmmmppStage0CutData12 ++ (bittt_node_rpmpmmpmmmppStage0CutData13 ++ (bittt_node_rpmpmmpmmmppStage0CutData14 ++ (bittt_node_rpmpmmpmmmppStage0CutData15 ++ (bittt_node_rpmpmmpmmmppStage0CutData16 ++ (bittt_node_rpmpmmpmmmppStage0CutData17 ++ (bittt_node_rpmpmmpmmmppStage0CutData18 ++ (bittt_node_rpmpmmpmmmppStage0CutData19 ++ (bittt_node_rpmpmmpmmmppStage0CutData20 ++ (bittt_node_rpmpmmpmmmppStage0CutData21))))))))))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpmmmppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpmmmppStage0CutBox21 = bittt_node_rpmpmmpmmmppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmppStage0Input updates = some bittt_node_rpmpmmpmmmppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpmmmppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpmmmppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpmmmppStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmppStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmppStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmppStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmppStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmppStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmppStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmppStage0Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmppStage0Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmppStage0Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmppStage0Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmppStage0Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmppStage0Cut13_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmppStage0Cut14_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmppStage0Cut15_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmppStage0Cut16_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmppStage0Cut17_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmppStage0Cut18_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmppStage0Cut19_checked (fastRefineBox_compose bittt_node_rpmpmmpmmmppStage0Cut20_checked (bittt_node_rpmpmmpmmmppStage0Cut21_checked))))))))))))))))))))))

theorem bittt_node_rpmpmmpmmmppStage0Coordinate_checked :
    bittt_node_rpmpmmpmmmppStage0.coordinate.check .bittt bittt_node_rpmpmmpmmmppStage0Input bittt_node_rpmpmmpmmmppStage0Facts6 bittt_node_rpmpmmpmmmppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpmmmppStage0Factors_checked bittt_node_rpmpmmpmmmppStage0Cuts_checked

theorem bittt_node_rpmpmmpmmmppStage0_checked : bittt_node_rpmpmmpmmmppStage0.check .bittt bittt_node_rpmpmmpmmmppStage0Input (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpmmmppStage0Signs_checked bittt_node_rpmpmmpmmmppStage0Area_checked (bittt_node_rpmpmmpmmmppStage0Records_eq ▸ bittt_node_rpmpmmpmmmppStage0Coordinate_checked)

def bittt_node_rpmpmmpmmmppEndInput : Box := [((mkRat (157673) 200000), (mkRat (219261) 250000)), ((mkRat (12887) 25000), (mkRat (219261) 250000)), ((mkRat (52887) 500000), (mkRat (2327) 12500)), ((mkRat (52887) 500000), (mkRat (2529) 12500)), ((mkRat (121823) 500000), (mkRat (355247) 1000000)), ((mkRat (361367) 1000000), (mkRat (29319) 62500)), ((mkRat (18263) 62500), (mkRat (101281) 250000)), ((mkRat (81367) 125000), (mkRat (384713) 500000)), ((mkRat (230097) 250000), 1), ((mkRat (399887) 500000), (mkRat (439933) 500000)), ((mkRat (395007) 500000), (mkRat (175981) 200000)), ((mkRat (923343) 1000000), 1), ((mkRat (734123) 1000000), (mkRat (429631) 500000)), ((mkRat (77597) 200000), (mkRat (153661) 250000))]

def bittt_node_rpmpmmpmmmppEndFacts0 : List SFact := (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))

def bittt_node_rpmpmmpmmmppEndSignData1 : List SignStep := (bittt_node_rpmpmmpmmmppEnd.signs.drop 0).take 8
def bittt_node_rpmpmmpmmmppEndFacts1 : List SFact := bittt_node_rpmpmmpmmmppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmppEndFacts0
theorem bittt_node_rpmpmmpmmmppEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmppEndInput bittt_node_rpmpmmpmmmppEndFacts0 bittt_node_rpmpmmpmmmppEndSignData1 = some bittt_node_rpmpmmpmmmppEndFacts1 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppEndSignData2 : List SignStep := (bittt_node_rpmpmmpmmmppEnd.signs.drop 8).take 8
def bittt_node_rpmpmmpmmmppEndFacts2 : List SFact := bittt_node_rpmpmmpmmmppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmppEndFacts1
theorem bittt_node_rpmpmmpmmmppEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmppEndInput bittt_node_rpmpmmpmmmppEndFacts1 bittt_node_rpmpmmpmmmppEndSignData2 = some bittt_node_rpmpmmpmmmppEndFacts2 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppEndSignData3 : List SignStep := (bittt_node_rpmpmmpmmmppEnd.signs.drop 16).take 8
def bittt_node_rpmpmmpmmmppEndFacts3 : List SFact := bittt_node_rpmpmmpmmmppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmppEndFacts2
theorem bittt_node_rpmpmmpmmmppEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmppEndInput bittt_node_rpmpmmpmmmppEndFacts2 bittt_node_rpmpmmpmmmppEndSignData3 = some bittt_node_rpmpmmpmmmppEndFacts3 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppEndSignData4 : List SignStep := (bittt_node_rpmpmmpmmmppEnd.signs.drop 24).take 8
def bittt_node_rpmpmmpmmmppEndFacts4 : List SFact := bittt_node_rpmpmmpmmmppEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmppEndFacts3
theorem bittt_node_rpmpmmpmmmppEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmppEndInput bittt_node_rpmpmmpmmmppEndFacts3 bittt_node_rpmpmmpmmmppEndSignData4 = some bittt_node_rpmpmmpmmmppEndFacts4 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppEndSignData5 : List SignStep := (bittt_node_rpmpmmpmmmppEnd.signs.drop 32).take 8
def bittt_node_rpmpmmpmmmppEndFacts5 : List SFact := bittt_node_rpmpmmpmmmppEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmppEndFacts4
theorem bittt_node_rpmpmmpmmmppEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmppEndInput bittt_node_rpmpmmpmmmppEndFacts4 bittt_node_rpmpmmpmmmppEndSignData5 = some bittt_node_rpmpmmpmmmppEndFacts5 := by
  decide +kernel

def bittt_node_rpmpmmpmmmppEndSignData6 : List SignStep := (bittt_node_rpmpmmpmmmppEnd.signs.drop 40).take 4
def bittt_node_rpmpmmpmmmppEndFacts6 : List SFact := bittt_node_rpmpmmpmmmppEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpmmmppEndFacts5
theorem bittt_node_rpmpmmpmmmppEndSigns6_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmppEndInput bittt_node_rpmpmmpmmmppEndFacts5 bittt_node_rpmpmmpmmmppEndSignData6 = some bittt_node_rpmpmmpmmmppEndFacts6 := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpmmpmmmppEndInput bittt_node_rpmpmmpmmmppEndFacts0 bittt_node_rpmpmmpmmmppEnd.signs = some bittt_node_rpmpmmpmmmppEndFacts6 := by
  let chunks := bittt_node_rpmpmmpmmmppEndSignData1 ++ (bittt_node_rpmpmmpmmmppEndSignData2 ++ (bittt_node_rpmpmmpmmmppEndSignData3 ++ (bittt_node_rpmpmmpmmmppEndSignData4 ++ (bittt_node_rpmpmmpmmmppEndSignData5 ++ (bittt_node_rpmpmmpmmmppEndSignData6)))))
  have hSteps : chunks = bittt_node_rpmpmmpmmmppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpmmmppEndInput bittt_node_rpmpmmpmmmppEndFacts0 steps = some bittt_node_rpmpmmpmmmppEndFacts6)
    hSteps (replaySigns_compose bittt_node_rpmpmmpmmmppEndSigns1_checked (replaySigns_compose bittt_node_rpmpmmpmmmppEndSigns2_checked (replaySigns_compose bittt_node_rpmpmmpmmmppEndSigns3_checked (replaySigns_compose bittt_node_rpmpmmpmmmppEndSigns4_checked (replaySigns_compose bittt_node_rpmpmmpmmmppEndSigns5_checked (bittt_node_rpmpmmpmmmppEndSigns6_checked))))))

theorem bittt_node_rpmpmmpmmmppEndSeeds0_checked :
    (listSlice bittt_node_rpmpmmpmmmppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmppEndInput bittt_node_rpmpmmpmmmppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppEndSeeds1_checked :
    (listSlice bittt_node_rpmpmmpmmmppEnd.area.seeds (8,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmppEndInput bittt_node_rpmpmmpmmmppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppEndSeeds_checked : bittt_node_rpmpmmpmmmppEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpmmmppEndInput bittt_node_rpmpmmpmmmppEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmmppEndSeeds0_checked, bittt_node_rpmpmmpmmmppEndSeeds1_checked]

def bittt_node_rpmpmmpmmmppEndRecords : Array Endpoint := #[⟨16, true, ((mkRat (2879581999) 12500000000))⟩,
    ⟨19, true, ((mkRat (347) 500))⟩,
    ⟨36, true, ((mkRat (1798494113) 3125000000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (137019004369) 1000000000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨16, false, ((mkRat (22206973341) 62500000000))⟩,
    ⟨18, false, ((mkRat (38585770041) 50000000000))⟩,
    ⟨139, false, ((mkRat (206401753921) 500000000000))⟩,
    ⟨369, false, ((mkRat (56701) 250000))⟩,
    ⟨69, true, ((mkRat (58361) 200000))⟩,
    ⟨369, true, ((mkRat (113507) 500000))⟩]
theorem bittt_node_rpmpmmpmmmppEndRecords_eq : bittt_node_rpmpmmpmmmppEndRecords = bittt_node_rpmpmmpmmmppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpmmmppEndArea0_checked :
    bittt_node_rpmpmmpmmmppEnd.area.checkSlice .bittt bittt_node_rpmpmmpmmmppEndInput bittt_node_rpmpmmpmmmppEndFacts6 bittt_node_rpmpmmpmmmppEndRecords (0,3) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpmmmppEndArea_checked :
    bittt_node_rpmpmmpmmmppEnd.area.check .bittt bittt_node_rpmpmmpmmmppEndInput bittt_node_rpmpmmpmmmppEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpmmmppEndRecords [(0, 3)] bittt_node_rpmpmmpmmmppEndRecords_eq (by decide +kernel) bittt_node_rpmpmmpmmmppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpmmmppEndArea0_checked]

theorem bittt_node_rpmpmmpmmmppEnd_checked : bittt_node_rpmpmmpmmmppEnd.check .bittt bittt_node_rpmpmmpmmmppEndInput (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rpmpmmpmmmppEndSigns_checked bittt_node_rpmpmmpmmmppEndArea_checked
  rw [← bittt_node_rpmpmmpmmmppEndRecords_eq]
  decide +kernel

def bittt_node_rpmpmmpmmmpp : Branch :=
  .refine bittt_node_rpmpmmpmmmppStage0 (.area bittt_node_rpmpmmpmmmppEnd)

theorem bittt_node_rpmpmmpmmmpp_checked : bittt_node_rpmpmmpmmmpp.check .bittt [((mkRat (13317) 31250), (mkRat (96343) 100000)), ((mkRat (91773) 250000), (mkRat (911247) 1000000)), ((mkRat (102031) 1000000), (mkRat (80019) 200000)), ((mkRat (96517) 1000000), (mkRat (281437) 1000000)), ((mkRat (89541) 500000), (mkRat (463) 800)), ((mkRat (30061) 125000), (mkRat (599683) 1000000)), ((mkRat (118339) 500000), (mkRat (22447) 40000)), ((mkRat (15471) 31250), (mkRat (10461) 12500)), ((mkRat (43723) 50000), 1), ((mkRat (528877) 1000000), (mkRat (440701) 500000)), ((mkRat (189497) 250000), (mkRat (440339) 500000)), ((mkRat (132669) 200000), 1), ((mkRat (22687) 31250), (mkRat (872701) 1000000)), ((mkRat (41423) 125000), (mkRat (1741) 2500))] (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) = true := by
  change bittt_node_rpmpmmpmmmppStage0.check .bittt bittt_node_rpmpmmpmmmppStage0Input (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))) && (bittt_node_rpmpmmpmmmppEnd.check .bittt bittt_node_rpmpmmpmmmppEndInput (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))) = true
  rw [bittt_node_rpmpmmpmmmppStage0_checked, bittt_node_rpmpmmpmmmppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
