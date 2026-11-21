module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmpppmmmmpppp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmppppStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (-238577361) 5668750000)),
    .box (0, 4, 9) false ((mkRat (4047950347) 226750000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (302727) 1000000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (387929837) 500000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (101769149) 125000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (826043101) 1000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [37, 6, 9], ⟨areaIndex (3, 4, 5), false, ((mkRat (619351) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [41, 33, 15], ⟨areaIndex (0, 4, 9), false, ((mkRat (160011) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [3, 9, 4, 6, 37], ⟨areaIndex (0, 2, 5), true, ((mkRat (46961) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [19, 6, 20, 5, 35], ⟨areaIndex (3, 4, 5), true, ((mkRat (51943) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [28, 0, 20, 7, 38], ⟨areaIndex (1, 3, 6), true, ((mkRat (18867) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [45, 7, 28, 5, 38], ⟨areaIndex (3, 4, 6), true, ((mkRat (112907) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 1, 21, 5, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (33821) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [31, 11, 32, 10, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (9399) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [16, 9, 23, 1, 17, 5, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (129833) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [48, 44, 5, 17, 1, 23, 35], ⟨areaIndex (2, 4, 5), true, ((mkRat (7287) 62500))⟩⟩,
    ⟨.relation (.six 3 7 0 4 8 9), [49, 8, 15, 26, 11, 30, 41], ⟨areaIndex (3, 7, 9), true, ((mkRat (94567) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [46, 7, 35], ⟨areaIndex (0, 1, 6), false, ((mkRat (162533) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [49, 41, 15], ⟨areaIndex (0, 4, 9), false, ((mkRat (319527) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [27, 52, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (280567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [35, 50, 6, 2, 11, 21, 27], ⟨areaIndex (4, 5, 9), true, ((mkRat (29287) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [53, 22, 12, 2, 5, 48, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (49613) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [37, 57, 9, 6, 37], ⟨areaIndex (0, 3, 5), false, ((mkRat (699899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [58, 28, 12, 7, 0, 50], ⟨areaIndex (1, 3, 6), true, ((mkRat (109467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [58, 28, 12, 7, 5, 57], ⟨areaIndex (3, 4, 6), true, ((mkRat (137727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [58, 28, 12, 7, 11, 27, 56], ⟨areaIndex (4, 6, 9), true, ((mkRat (120923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [41, 49, 15, 11, 8, 55, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (1691) 12500))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [35, 59, 7], ⟨areaIndex (0, 1, 6), false, ((mkRat (797533) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [56, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (75787) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 18, 59], ⟨areaIndex (1, 2, 3), true, ((mkRat (295467) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [27, 62, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (1004) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 1, 21, 5, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (67747) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [31, 64, 32, 10, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (96323) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [23, 9, 51, 6, 42], ⟨areaIndex (0, 2, 5), true, ((mkRat (18883) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [65, 9, 23, 1, 17, 5, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (32841) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [67, 69, 5, 17, 1, 23, 35], ⟨areaIndex (2, 4, 5), true, ((mkRat (58339) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [68, 41, 15], ⟨areaIndex (0, 4, 9), false, ((mkRat (636721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [63, 22, 12, 2, 5, 67, 60], ⟨areaIndex (3, 4, 5), true, ((mkRat (217679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [63, 22, 12, 2, 64, 21, 61], ⟨areaIndex (4, 5, 9), true, ((mkRat (120761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [37, 73, 9, 6, 37], ⟨areaIndex (0, 3, 5), false, ((mkRat (21271) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [75, 28, 12, 7, 0, 70], ⟨areaIndex (1, 3, 6), true, ((mkRat (112769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [75, 28, 12, 7, 5, 73], ⟨areaIndex (3, 4, 6), true, ((mkRat (36061) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [75, 28, 12, 7, 64, 27, 74], ⟨areaIndex (4, 6, 9), true, ((mkRat (25101) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [41, 68, 15, 64, 8, 66, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (140389) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [35, 76, 7], ⟨areaIndex (0, 1, 6), false, ((mkRat (794231) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [74, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (306761) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 18, 76], ⟨areaIndex (1, 2, 3), true, ((mkRat (298769) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [27, 79, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (326389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 1, 21, 5, 72], ⟨areaIndex (1, 3, 4), true, ((mkRat (13599) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [31, 81, 32, 10, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (3021) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [23, 9, 71, 6, 42], ⟨areaIndex (0, 2, 5), true, ((mkRat (94453) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [82, 9, 23, 1, 17, 5, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (131671) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [84, 86, 5, 17, 1, 23, 35], ⟨areaIndex (2, 4, 5), true, ((mkRat (11673) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [85, 41, 15], ⟨areaIndex (0, 4, 9), false, ((mkRat (159093) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [80, 22, 12, 2, 5, 84, 77], ⟨areaIndex (3, 4, 5), true, ((mkRat (54791) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [80, 22, 12, 2, 81, 21, 78], ⟨areaIndex (4, 5, 9), true, ((mkRat (30459) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [37, 90, 9, 6, 37], ⟨areaIndex (0, 3, 5), false, ((mkRat (679187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [92, 28, 12, 7, 0, 87], ⟨areaIndex (1, 3, 6), true, ((mkRat (113057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [92, 28, 12, 7, 5, 90], ⟨areaIndex (3, 4, 6), true, ((mkRat (144763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [92, 28, 12, 7, 81, 27, 91], ⟨areaIndex (4, 6, 9), true, ((mkRat (63109) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [41, 85, 15, 81, 8, 83, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (141043) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [35, 93, 7], ⟨areaIndex (0, 1, 6), false, ((mkRat (793943) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [91, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (76959) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 18, 93], ⟨areaIndex (1, 2, 3), true, ((mkRat (299057) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [27, 96, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (327043) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 1, 21, 5, 89], ⟨areaIndex (1, 3, 4), true, ((mkRat (27213) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [31, 98, 32, 10, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (12097) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [23, 9, 88, 6, 42], ⟨areaIndex (0, 2, 5), true, ((mkRat (94477) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [99, 9, 23, 1, 17, 5, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (65849) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [101, 103, 5, 17, 1, 23, 35], ⟨areaIndex (2, 4, 5), true, ((mkRat (116741) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [102, 41, 15], ⟨areaIndex (0, 4, 9), false, ((mkRat (159067) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [97, 22, 12, 2, 5, 101, 94], ⟨areaIndex (3, 4, 5), true, ((mkRat (219313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [97, 22, 12, 2, 98, 21, 95], ⟨areaIndex (4, 5, 9), true, ((mkRat (15257) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [37, 107, 9, 6, 37], ⟨areaIndex (0, 3, 5), false, ((mkRat (339519) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [109, 28, 12, 7, 0, 104], ⟨areaIndex (1, 3, 6), true, ((mkRat (56543) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [109, 28, 12, 7, 5, 107], ⟨areaIndex (3, 4, 6), true, ((mkRat (28963) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [109, 28, 12, 7, 98, 27, 108], ⟨areaIndex (4, 6, 9), true, ((mkRat (126403) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [41, 102, 15, 98, 8, 100, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (7057) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [35, 110, 7], ⟨areaIndex (0, 1, 6), false, ((mkRat (396957) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [108, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (38507) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [24, 18, 110], ⟨areaIndex (1, 2, 3), true, ((mkRat (149543) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [27, 113, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (16357) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 1, 21, 5, 106], ⟨areaIndex (1, 3, 4), true, ((mkRat (136087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [31, 115, 32, 10, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (96797) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [23, 9, 105, 6, 42], ⟨areaIndex (0, 2, 5), true, ((mkRat (47241) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [116, 9, 23, 1, 17, 5, 36], ⟨areaIndex (1, 3, 5), true, ((mkRat (131701) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [118, 120, 5, 17, 1, 23, 35], ⟨areaIndex (2, 4, 5), true, ((mkRat (14593) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [118, 12, 5, 22, 1, 28, 35], ⟨areaIndex (4, 5, 6), true, ((mkRat (24811) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 34, 117, 15, 8, 119, 40], ⟨areaIndex (3, 8, 9), true, ((mkRat (2197) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [123, 9, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (71311) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [119, 41, 15], ⟨areaIndex (0, 4, 9), false, ((mkRat (636247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [114, 22, 12, 2, 5, 118, 111], ⟨areaIndex (3, 4, 5), true, ((mkRat (219339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [114, 22, 12, 2, 115, 21, 112], ⟨areaIndex (4, 5, 9), true, ((mkRat (15263) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [37, 127, 9, 6, 37], ⟨areaIndex (0, 3, 5), false, ((mkRat (169753) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [129, 28, 12, 7, 0, 121], ⟨areaIndex (1, 3, 6), true, ((mkRat (113091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [129, 28, 12, 7, 5, 127], ⟨areaIndex (3, 4, 6), true, ((mkRat (18103) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [129, 28, 12, 7, 115, 27, 128], ⟨areaIndex (4, 6, 9), true, ((mkRat (126441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [39, 29, 14, 7, 15, 124, 34], ⟨areaIndex (6, 8, 9), true, ((mkRat (49219) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [41, 119, 15, 115, 8, 117, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (35289) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [35, 130, 7], ⟨areaIndex (0, 1, 6), false, ((mkRat (793909) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [128, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (38513) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [27, 134, 32], ⟨areaIndex (3, 4, 7), true, ((mkRat (81789) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 1, 21, 5, 126], ⟨areaIndex (1, 3, 4), true, ((mkRat (34023) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [31, 136, 32, 10, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (48401) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [23, 9, 122, 6, 42], ⟨areaIndex (0, 2, 5), true, ((mkRat (94483) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 34, 137, 15, 8, 139, 40], ⟨areaIndex (3, 8, 9), true, ((mkRat (140611) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [122, 140, 9], ⟨areaIndex (0, 2, 4), true, ((mkRat (304227) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [139, 41, 15], ⟨areaIndex (0, 4, 9), false, ((mkRat (318121) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [135, 22, 12, 2, 5, 138, 131], ⟨areaIndex (3, 4, 5), true, ((mkRat (13709) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [135, 22, 12, 2, 136, 21, 132], ⟨areaIndex (4, 5, 9), true, ((mkRat (24423) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [37, 144, 9, 6, 37], ⟨areaIndex (0, 3, 5), false, ((mkRat (679007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [146, 28, 12, 7, 5, 144], ⟨areaIndex (3, 4, 6), true, ((mkRat (72413) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [146, 28, 12, 7, 136, 27, 145], ⟨areaIndex (4, 6, 9), true, ((mkRat (126449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [41, 139, 15, 136, 8, 137, 30], ⟨areaIndex (3, 7, 9), true, ((mkRat (141159) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [145, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (61623) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 1, 21, 5, 143], ⟨areaIndex (1, 3, 4), true, ((mkRat (136093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [31, 150, 32, 10, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (96803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [135, 22, 12, 2, 5, 151, 147], ⟨areaIndex (3, 4, 5), true, ((mkRat (43869) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [135, 22, 12, 2, 150, 21, 148], ⟨areaIndex (4, 5, 9), true, ((mkRat (122117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [37, 153, 9, 6, 37], ⟨areaIndex (0, 3, 5), false, ((mkRat (339503) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [155, 28, 12, 7, 150, 27, 154], ⟨areaIndex (4, 6, 9), true, ((mkRat (126451) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [154, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (308117) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [152, 156, 133], ⟨areaIndex (4, 6, 8), true, ((mkRat (80423) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 142 (0, 2, 4) true, [((mkRat (-304227) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 10 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 30 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 158 (4, 6, 8) true, [((mkRat (-80423) 250000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 149 (3, 7, 9) true, [((mkRat (-141159) 1000000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 152 (4, 8, 9) false, [((mkRat (-96803) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 27 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 32 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 141 (3, 8, 9) true, [((mkRat (-140611) 1000000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 125 (0, 4, 6) false, [((mkRat (-71311) 250000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 157 (0, 4, 9) false, [((mkRat (-308117) 1000000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 25 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 17 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 7 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 31 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 6 (0, 3, 5) true, [((mkRat (-279) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 9 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩],
    [⟨0, 1, true, ((mkRat (304227) 1000000))⟩,
    ⟨1, 3, false, ((mkRat (311853) 1000000))⟩,
    ⟨1, 10, true, ((mkRat (75011) 100000))⟩,
    ⟨2, 8, true, ((mkRat (795817) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (465163) 1000000))⟩,
    ⟨3, 7, false, ((mkRat (592359) 1000000))⟩,
    ⟨4, 12, false, ((mkRat (102641) 125000))⟩,
    ⟨5, 13, false, ((mkRat (438667) 500000))⟩,
    ⟨6, 13, true, ((mkRat (374407) 1000000))⟩,
    ⟨7, 13, false, ((mkRat (173149) 200000))⟩,
    ⟨8, 12, false, ((mkRat (808409) 1000000))⟩,
    ⟨9, 6, true, ((mkRat (4632) 15625))⟩,
    ⟨10, 12, true, ((mkRat (42867) 125000))⟩,
    ⟨11, 1, false, ((mkRat (977421) 1000000))⟩,
    ⟨12, 4, false, ((mkRat (120163) 200000))⟩,
    ⟨12, 5, false, ((mkRat (391049) 500000))⟩,
    ⟨6, 13, true, ((mkRat (193563) 500000))⟩,
    ⟨7, 13, false, ((mkRat (27031) 31250))⟩,
    ⟨8, 12, false, ((mkRat (201689) 250000))⟩,
    ⟨13, 7, true, ((mkRat (120569) 1000000))⟩,
    ⟨10, 12, true, ((mkRat (344119) 1000000))⟩,
    ⟨14, 2, true, ((mkRat (23787) 250000))⟩,
    ⟨2, 8, true, ((mkRat (79601) 100000))⟩,
    ⟨2, 9, true, ((mkRat (467311) 1000000))⟩,
    ⟨2, 10, false, ((mkRat (110229) 125000))⟩,
    ⟨15, 9, false, ((mkRat (176421) 200000))⟩,
    ⟨3, 7, false, ((mkRat (592193) 1000000))⟩,
    ⟨6, 13, true, ((mkRat (39047) 100000))⟩,
    ⟨7, 13, false, ((mkRat (864823) 1000000))⟩,
    ⟨8, 12, false, ((mkRat (806037) 1000000))⟩,
    ⟨16, 5, true, ((mkRat (18151) 62500))⟩,
    ⟨13, 7, true, ((mkRat (60603) 500000))⟩,
    ⟨17, 4, true, ((mkRat (15001) 125000))⟩,
    ⟨9, 6, true, ((mkRat (74129) 250000))⟩,
    ⟨10, 12, true, ((mkRat (34443) 100000))⟩,
    ⟨18, 11, true, ((mkRat (302773) 500000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (304227) 1000000), (mkRat (977421) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (15001) 125000), (mkRat (120163) 200000)), ((mkRat (18151) 62500), (mkRat (391049) 500000)), ((mkRat (74129) 250000), (mkRat (907) 1000)), ((mkRat (60603) 500000), (mkRat (592193) 1000000)), ((mkRat (79601) 100000), 1), ((mkRat (467311) 1000000), (mkRat (176421) 200000)), ((mkRat (75011) 100000), (mkRat (110229) 125000)), ((mkRat (302773) 500000), 1), ((mkRat (34443) 100000), (mkRat (806037) 1000000)), ((mkRat (39047) 100000), (mkRat (864823) 1000000))]⟩⟩

def bittt_node_rmpppmmmmppppStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-14989002287) 226750000000)),
    .box (0, 4, 6) false ((mkRat (-111838836371) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-74732352981) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (5186966923) 100000000000)),
    .box (3, 5, 8) false ((mkRat (1251030323347) 90700000000000)),
    .box (3, 6, 8) false ((mkRat (1534791221) 20000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 8), [], 1, ((1, 5, 8), true)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true),
    .plucker ⟨8, 0, 3, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (304227) 1000000))),
    (.floor (0, 3, 4) true, ((mkRat (198293725603) 226750000000))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (977421) 1000000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (311853) 1000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (977421) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (247787809) 250000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (24083733713) 31250000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (20159156013) 25000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (956540077) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (412758111) 500000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (64439601) 125000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [38, 6, 9], ⟨areaIndex (3, 4, 5), false, ((mkRat (38697) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [42, 32, 15], ⟨areaIndex (0, 4, 9), false, ((mkRat (639517) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [3, 9, 4, 6, 38], ⟨areaIndex (0, 2, 5), true, ((mkRat (94363) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [27, 0, 19, 7, 39], ⟨areaIndex (1, 3, 6), true, ((mkRat (94969) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [26, 1, 20, 5, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (17587) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [30, 11, 31, 10, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (473) 5000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [16, 9, 22, 1, 17, 5, 37], ⟨areaIndex (1, 3, 5), true, ((mkRat (1363) 10000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [48, 46, 5, 17, 1, 22, 35], ⟨areaIndex (2, 4, 5), true, ((mkRat (15069) 125000))⟩⟩,
    ⟨.relation (.six 3 7 0 4 8 9), [49, 8, 15, 25, 11, 29, 42], ⟨areaIndex (3, 7, 9), true, ((mkRat (47417) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [49, 42, 15], ⟨areaIndex (0, 4, 9), false, ((mkRat (637917) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [23, 18, 47], ⟨areaIndex (1, 2, 3), true, ((mkRat (280969) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [26, 52, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (140417) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 4, 1) true)) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (1023) 1000)⟩, [54, 43], ⟨areaIndex (2, 3, 4), true, ((mkRat (139381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [34, 17, 46, 2, 5, 48, 56], ⟨areaIndex (3, 4, 5), true, ((mkRat (209453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [35, 50, 6, 2, 11, 20, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (118351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [38, 57, 9, 6, 38], ⟨areaIndex (0, 3, 5), false, ((mkRat (688699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [59, 27, 12, 7, 0, 50], ⟨areaIndex (1, 3, 6), true, ((mkRat (112121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [59, 27, 12, 7, 5, 57], ⟨areaIndex (3, 4, 6), true, ((mkRat (73187) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [42, 49, 15, 11, 8, 55, 29], ⟨areaIndex (3, 7, 9), true, ((mkRat (5419) 40000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [35, 60, 7], ⟨areaIndex (0, 1, 6), false, ((mkRat (794879) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [58, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (304351) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [23, 18, 60], ⟨areaIndex (1, 2, 3), true, ((mkRat (298121) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [26, 62, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (12859) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [26, 1, 20, 5, 53], ⟨areaIndex (1, 3, 4), true, ((mkRat (141049) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [30, 64, 31, 10, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (19413) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [22, 9, 51, 6, 44], ⟨areaIndex (0, 2, 5), true, ((mkRat (9623) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [65, 9, 22, 1, 17, 5, 37], ⟨areaIndex (1, 3, 5), true, ((mkRat (138119) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [67, 69, 5, 17, 1, 22, 35], ⟨areaIndex (2, 4, 5), true, ((mkRat (7553) 62500))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [67, 12, 5, 21, 1, 27, 35], ⟨areaIndex (4, 5, 6), true, ((mkRat (20619) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [72, 9, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (57819) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [68, 42, 15], ⟨areaIndex (0, 4, 9), false, ((mkRat (158863) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [35, 70, 6, 2, 64, 20, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (122191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [63, 21, 12, 2, 5, 67, 61], ⟨areaIndex (3, 4, 5), true, ((mkRat (45497) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [38, 76, 9, 6, 38], ⟨areaIndex (0, 3, 5), false, ((mkRat (670667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [38, 61, 73, 7, 35, 36], ⟨areaIndex (0, 1, 6), false, ((mkRat (787751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [77, 27, 12, 7, 0, 70], ⟨areaIndex (1, 3, 6), true, ((mkRat (28847) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [77, 27, 12, 7, 5, 76], ⟨areaIndex (3, 4, 6), true, ((mkRat (15281) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [42, 68, 15, 64, 8, 66, 29], ⟨areaIndex (3, 7, 9), true, ((mkRat (140609) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [75, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (308191) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [23, 18, 79], ⟨areaIndex (1, 2, 3), true, ((mkRat (75347) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [26, 81, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (326609) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [26, 1, 20, 5, 74], ⟨areaIndex (1, 3, 4), true, ((mkRat (35399) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [30, 82, 31, 10, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (48719) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [22, 9, 71, 6, 44], ⟨areaIndex (0, 2, 5), true, ((mkRat (96363) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [83, 9, 22, 1, 17, 5, 37], ⟨areaIndex (1, 3, 5), true, ((mkRat (13843) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [85, 87, 5, 17, 1, 22, 35], ⟨areaIndex (2, 4, 5), true, ((mkRat (3023) 25000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [85, 12, 5, 21, 1, 27, 35], ⟨areaIndex (4, 5, 6), true, ((mkRat (51573) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [90, 9, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (144573) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [86, 42, 15], ⟨areaIndex (0, 4, 9), false, ((mkRat (635079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [35, 88, 6, 2, 82, 20, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (30697) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [78, 21, 12, 2, 5, 85, 80], ⟨areaIndex (3, 4, 5), true, ((mkRat (45889) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [38, 94, 9, 6, 38], ⟨areaIndex (0, 3, 5), false, ((mkRat (668707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [38, 80, 91, 7, 35, 36], ⟨areaIndex (0, 1, 6), false, ((mkRat (781257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [95, 27, 12, 7, 0, 88], ⟨areaIndex (1, 3, 6), true, ((mkRat (115769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [95, 27, 12, 7, 5, 94], ⟨areaIndex (3, 4, 6), true, ((mkRat (15353) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [42, 86, 15, 82, 8, 84, 29], ⟨areaIndex (3, 7, 9), true, ((mkRat (141271) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [93, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (77197) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [23, 18, 97], ⟨areaIndex (1, 2, 3), true, ((mkRat (301769) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [26, 99, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (327271) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [26, 1, 20, 5, 92], ⟨areaIndex (1, 3, 4), true, ((mkRat (141679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [30, 100, 31, 10, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (12187) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [22, 9, 89, 6, 44], ⟨areaIndex (0, 2, 5), true, ((mkRat (19279) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [101, 9, 22, 1, 17, 5, 37], ⟨areaIndex (1, 3, 5), true, ((mkRat (69233) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [103, 105, 5, 17, 1, 22, 35], ⟨areaIndex (2, 4, 5), true, ((mkRat (30233) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [103, 12, 5, 21, 1, 27, 35], ⟨areaIndex (4, 5, 6), true, ((mkRat (103153) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [108, 9, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (289153) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [104, 42, 15], ⟨areaIndex (0, 4, 9), false, ((mkRat (635021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [35, 106, 6, 2, 100, 20, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (122879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [96, 21, 12, 2, 5, 103, 98], ⟨areaIndex (3, 4, 5), true, ((mkRat (57581) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [38, 112, 9, 6, 38], ⟨areaIndex (0, 3, 5), false, ((mkRat (166957) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [38, 98, 109, 7, 35, 36], ⟨areaIndex (0, 1, 6), false, ((mkRat (780531) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [113, 27, 12, 7, 0, 106], ⟨areaIndex (1, 3, 6), true, ((mkRat (115927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [113, 27, 12, 7, 5, 112], ⟨areaIndex (3, 4, 6), true, ((mkRat (30771) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [42, 104, 15, 100, 8, 102, 29], ⟨areaIndex (3, 7, 9), true, ((mkRat (141359) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [111, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (308879) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [23, 18, 115], ⟨areaIndex (1, 2, 3), true, ((mkRat (301927) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [26, 117, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (327359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [26, 1, 20, 5, 110], ⟨areaIndex (1, 3, 4), true, ((mkRat (35423) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [30, 118, 31, 10, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (19501) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [22, 9, 107, 6, 44], ⟨areaIndex (0, 2, 5), true, ((mkRat (96401) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [119, 9, 22, 1, 17, 5, 37], ⟨areaIndex (1, 3, 5), true, ((mkRat (138481) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [121, 123, 5, 17, 1, 22, 35], ⟨areaIndex (2, 4, 5), true, ((mkRat (24187) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [121, 12, 5, 21, 1, 27, 35], ⟨areaIndex (4, 5, 6), true, ((mkRat (20631) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [126, 9, 12], ⟨areaIndex (0, 4, 6), true, ((mkRat (57831) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [122, 42, 15], ⟨areaIndex (0, 4, 9), false, ((mkRat (158753) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [35, 124, 6, 2, 118, 20, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (24579) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [114, 21, 12, 2, 5, 121, 116], ⟨areaIndex (3, 4, 5), true, ((mkRat (46091) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [38, 130, 9, 6, 38], ⟨areaIndex (0, 3, 5), false, ((mkRat (667697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [38, 116, 127, 7, 35, 36], ⟨areaIndex (0, 1, 6), false, ((mkRat (780203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [131, 27, 12, 7, 0, 124], ⟨areaIndex (1, 3, 6), true, ((mkRat (115951) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [131, 27, 12, 7, 5, 130], ⟨areaIndex (3, 4, 6), true, ((mkRat (153903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [42, 122, 15, 118, 8, 120, 29], ⟨areaIndex (3, 7, 9), true, ((mkRat (141371) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [129, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (61779) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [23, 18, 133], ⟨areaIndex (1, 2, 3), true, ((mkRat (301951) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [26, 135, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (327371) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [26, 1, 20, 5, 128], ⟨areaIndex (1, 3, 4), true, ((mkRat (70847) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [30, 136, 31, 10, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (48753) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [22, 9, 125, 6, 44], ⟨areaIndex (0, 2, 5), true, ((mkRat (48201) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [137, 9, 22, 1, 17, 5, 37], ⟨areaIndex (1, 3, 5), true, ((mkRat (34621) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [125, 141, 9], ⟨areaIndex (0, 2, 4), true, ((mkRat (310337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [35, 142, 6, 2, 136, 20, 26], ⟨areaIndex (4, 5, 9), true, ((mkRat (61449) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [132, 21, 12, 2, 5, 139, 134], ⟨areaIndex (3, 4, 5), true, ((mkRat (461) 2000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [38, 145, 9, 6, 38], ⟨areaIndex (0, 3, 5), false, ((mkRat (166913) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 1, false⟩, [38, 134, 127, 7, 35, 36], ⟨areaIndex (0, 1, 6), false, ((mkRat (390077) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [146, 27, 12, 7, 5, 145], ⟨areaIndex (3, 4, 6), true, ((mkRat (481) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [42, 140, 15, 136, 8, 138, 29], ⟨areaIndex (3, 7, 9), true, ((mkRat (35343) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [144, 9, 13], ⟨areaIndex (0, 4, 9), true, ((mkRat (154449) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [26, 149, 31], ⟨areaIndex (3, 4, 7), true, ((mkRat (81843) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 7, 8, 9⟩), [30, 150, 31, 10, 41], ⟨areaIndex (4, 8, 9), true, ((mkRat (97507) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [5, 33, 151, 15, 8, 152, 41], ⟨areaIndex (3, 8, 9), true, ((mkRat (145293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [147, 21, 12, 2, 5, 139, 148], ⟨areaIndex (3, 4, 5), true, ((mkRat (230507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [38, 154, 9, 6, 38], ⟨areaIndex (0, 3, 5), false, ((mkRat (133529) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [155, 27, 12, 7, 150, 26, 144], ⟨areaIndex (4, 6, 9), true, ((mkRat (63619) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [40, 28, 14, 7, 15, 153, 33], ⟨areaIndex (6, 8, 9), true, ((mkRat (99031) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [152, 156, 157], ⟨areaIndex (4, 6, 8), true, ((mkRat (5059) 15625))⟩⟩]⟩,
   ⟨[⟨.endpoint 143 (0, 2, 4) true, [((mkRat (-310337) 1000000), []), (1, [1])]⟩,
    ⟨.endpoint 10 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 24 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 29 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 17 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 158 (4, 6, 8) true, [((mkRat (-5059) 15625), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 26 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 31 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 153 (3, 8, 9) true, [((mkRat (-145293) 1000000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 127 (0, 4, 6) false, [((mkRat (-57831) 200000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 150 (0, 4, 9) false, [((mkRat (-154449) 500000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 7 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 6 (0, 3, 5) true, [((mkRat (-279) 1000), []), (-1, [2, 4]), (1, [5])]⟩],
    [⟨0, 1, true, ((mkRat (310337) 1000000))⟩,
    ⟨1, 3, false, ((mkRat (310187) 1000000))⟩,
    ⟨1, 10, true, ((mkRat (150063) 200000))⟩,
    ⟨2, 1, false, ((mkRat (122157) 125000))⟩,
    ⟨3, 8, true, ((mkRat (398617) 500000))⟩,
    ⟨3, 9, true, ((mkRat (467617) 1000000))⟩,
    ⟨4, 4, false, ((mkRat (300223) 500000))⟩,
    ⟨4, 5, false, ((mkRat (156407) 200000))⟩,
    ⟨5, 7, false, ((mkRat (589551) 1000000))⟩,
    ⟨6, 13, true, ((mkRat (391187) 1000000))⟩,
    ⟨7, 13, false, ((mkRat (864783) 1000000))⟩,
    ⟨8, 12, false, ((mkRat (800769) 1000000))⟩,
    ⟨9, 6, true, ((mkRat (300427) 1000000))⟩,
    ⟨10, 12, true, ((mkRat (172639) 500000))⟩,
    ⟨11, 2, true, ((mkRat (23791) 250000))⟩,
    ⟨2, 1, false, ((mkRat (976229) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (467633) 1000000))⟩,
    ⟨3, 10, false, ((mkRat (881821) 1000000))⟩,
    ⟨4, 4, false, ((mkRat (599717) 1000000))⟩,
    ⟨4, 5, false, ((mkRat (390903) 500000))⟩,
    ⟨6, 13, true, ((mkRat (79291) 200000))⟩,
    ⟨7, 13, false, ((mkRat (864673) 1000000))⟩,
    ⟨8, 12, false, ((mkRat (200019) 250000))⟩,
    ⟨12, 7, true, ((mkRat (121589) 1000000))⟩,
    ⟨9, 6, true, ((mkRat (150231) 500000))⟩,
    ⟨10, 12, true, ((mkRat (43221) 125000))⟩,
    ⟨13, 11, true, ((mkRat (605563) 1000000))⟩,
    ⟨11, 2, true, ((mkRat (2977) 31250))⟩,
    ⟨1, 3, false, ((mkRat (3877) 12500))⟩,
    ⟨3, 8, true, ((mkRat (797251) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (467733) 1000000))⟩,
    ⟨3, 10, false, ((mkRat (440903) 500000))⟩,
    ⟨5, 7, false, ((mkRat (589537) 1000000))⟩,
    ⟨6, 13, true, ((mkRat (49653) 125000))⟩,
    ⟨7, 13, false, ((mkRat (864609) 1000000))⟩,
    ⟨8, 12, false, ((mkRat (799961) 1000000))⟩,
    ⟨14, 5, true, ((mkRat (4538) 15625))⟩,
    ⟨12, 7, true, ((mkRat (121623) 1000000))⟩,
    ⟨10, 12, true, ((mkRat (345839) 1000000))⟩,
    ⟨13, 11, true, ((mkRat (121133) 200000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (310337) 1000000), (mkRat (976229) 1000000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (3877) 12500)), ((mkRat (15001) 125000), (mkRat (599717) 1000000)), ((mkRat (4538) 15625), (mkRat (390903) 500000)), ((mkRat (150231) 500000), (mkRat (907) 1000)), ((mkRat (121623) 1000000), (mkRat (589537) 1000000)), ((mkRat (797251) 1000000), 1), ((mkRat (467733) 1000000), (mkRat (176421) 200000)), ((mkRat (150063) 200000), (mkRat (440903) 500000)), ((mkRat (121133) 200000), 1), ((mkRat (345839) 1000000), (mkRat (799961) 1000000)), ((mkRat (49653) 125000), (mkRat (864609) 1000000))]⟩⟩

def bittt_node_rmpppmmmmppppStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (302727) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (62969) 100000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (67429) 200000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmpppmmmmppppStage0Facts0 : List SFact := (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmpppmmmmppppStage0SignData1 : List SignStep := (bittt_node_rmpppmmmmppppStage0.signs.drop 0).take 8
def bittt_node_rmpppmmmmppppStage0Facts1 : List SFact := bittt_node_rmpppmmmmppppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppppStage0Facts0
theorem bittt_node_rmpppmmmmppppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts0 bittt_node_rmpppmmmmppppStage0SignData1 = some bittt_node_rmpppmmmmppppStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmppppStage0SignData2 : List SignStep := (bittt_node_rmpppmmmmppppStage0.signs.drop 8).take 8
def bittt_node_rmpppmmmmppppStage0Facts2 : List SFact := bittt_node_rmpppmmmmppppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppppStage0Facts1
theorem bittt_node_rmpppmmmmppppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts1 bittt_node_rmpppmmmmppppStage0SignData2 = some bittt_node_rmpppmmmmppppStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmppppStage0SignData3 : List SignStep := (bittt_node_rmpppmmmmppppStage0.signs.drop 16).take 8
def bittt_node_rmpppmmmmppppStage0Facts3 : List SFact := bittt_node_rmpppmmmmppppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppppStage0Facts2
theorem bittt_node_rmpppmmmmppppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts2 bittt_node_rmpppmmmmppppStage0SignData3 = some bittt_node_rmpppmmmmppppStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmppppStage0SignData4 : List SignStep := (bittt_node_rmpppmmmmppppStage0.signs.drop 24).take 8
def bittt_node_rmpppmmmmppppStage0Facts4 : List SFact := bittt_node_rmpppmmmmppppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppppStage0Facts3
theorem bittt_node_rmpppmmmmppppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts3 bittt_node_rmpppmmmmppppStage0SignData4 = some bittt_node_rmpppmmmmppppStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmppppStage0SignData5 : List SignStep := (bittt_node_rmpppmmmmppppStage0.signs.drop 32).take 6
def bittt_node_rmpppmmmmppppStage0Facts5 : List SFact := bittt_node_rmpppmmmmppppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppppStage0Facts4
theorem bittt_node_rmpppmmmmppppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts4 bittt_node_rmpppmmmmppppStage0SignData5 = some bittt_node_rmpppmmmmppppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts0 bittt_node_rmpppmmmmppppStage0.signs = some bittt_node_rmpppmmmmppppStage0Facts5 := by
  let chunks := bittt_node_rmpppmmmmppppStage0SignData1 ++ (bittt_node_rmpppmmmmppppStage0SignData2 ++ (bittt_node_rmpppmmmmppppStage0SignData3 ++ (bittt_node_rmpppmmmmppppStage0SignData4 ++ (bittt_node_rmpppmmmmppppStage0SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmppppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts0 steps = some bittt_node_rmpppmmmmppppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmppppStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmppppStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmppppStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmppppStage0Signs4_checked (bittt_node_rmpppmmmmppppStage0Signs5_checked)))))

theorem bittt_node_rmpppmmmmppppStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmppppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmppppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmppppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmppppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmppppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmppppStage0.area.seeds (40,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage0Seeds_checked : bittt_node_rmpppmmmmppppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppppStage0Seeds0_checked, bittt_node_rmpppmmmmppppStage0Seeds1_checked, bittt_node_rmpppmmmmppppStage0Seeds2_checked, bittt_node_rmpppmmmmppppStage0Seeds3_checked, bittt_node_rmpppmmmmppppStage0Seeds4_checked, bittt_node_rmpppmmmmppppStage0Seeds5_checked]

def bittt_node_rmpppmmmmppppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (302727) 1000000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, (1)⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨35, false, ((mkRat (387929837) 500000000))⟩,
    ⟨37, false, ((mkRat (101769149) 125000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (826043101) 1000000000))⟩,
    ⟨345, false, ((mkRat (619351) 1000000))⟩,
    ⟨49, false, ((mkRat (160011) 250000))⟩,
    ⟨25, true, ((mkRat (46961) 500000))⟩,
    ⟨345, true, ((mkRat (51943) 500000))⟩,
    ⟨136, true, ((mkRat (18867) 200000))⟩,
    ⟨346, true, ((mkRat (112907) 1000000))⟩,
    ⟨134, true, ((mkRat (33821) 250000))⟩,
    ⟨489, true, ((mkRat (9399) 100000))⟩,
    ⟨135, true, ((mkRat (129833) 1000000))⟩,
    ⟨245, true, ((mkRat (7287) 62500))⟩,
    ⟨379, true, ((mkRat (94567) 1000000))⟩,
    ⟨16, false, ((mkRat (162533) 200000))⟩,
    ⟨49, false, ((mkRat (319527) 500000))⟩,
    ⟨347, true, ((mkRat (280567) 1000000))⟩,
    ⟨459, true, ((mkRat (29287) 250000))⟩,
    ⟨345, true, ((mkRat (49613) 250000))⟩,
    ⟨35, false, ((mkRat (699899) 1000000))⟩,
    ⟨136, true, ((mkRat (109467) 1000000))⟩,
    ⟨346, true, ((mkRat (137727) 1000000))⟩,
    ⟨469, true, ((mkRat (120923) 1000000))⟩,
    ⟨379, true, ((mkRat (1691) 12500))⟩,
    ⟨16, false, ((mkRat (797533) 1000000))⟩,
    ⟨49, true, ((mkRat (75787) 250000))⟩,
    ⟨123, true, ((mkRat (295467) 1000000))⟩,
    ⟨347, true, ((mkRat (1004) 3125))⟩,
    ⟨134, true, ((mkRat (67747) 500000))⟩,
    ⟨489, true, ((mkRat (96323) 1000000))⟩,
    ⟨25, true, ((mkRat (18883) 200000))⟩,
    ⟨135, true, ((mkRat (32841) 250000))⟩,
    ⟨245, true, ((mkRat (58339) 500000))⟩,
    ⟨49, false, ((mkRat (636721) 1000000))⟩,
    ⟨345, true, ((mkRat (217679) 1000000))⟩,
    ⟨459, true, ((mkRat (120761) 1000000))⟩,
    ⟨35, false, ((mkRat (21271) 31250))⟩,
    ⟨136, true, ((mkRat (112769) 1000000))⟩,
    ⟨346, true, ((mkRat (36061) 250000))⟩,
    ⟨469, true, ((mkRat (25101) 200000))⟩,
    ⟨379, true, ((mkRat (140389) 1000000))⟩,
    ⟨16, false, ((mkRat (794231) 1000000))⟩,
    ⟨49, true, ((mkRat (306761) 1000000))⟩,
    ⟨123, true, ((mkRat (298769) 1000000))⟩,
    ⟨347, true, ((mkRat (326389) 1000000))⟩,
    ⟨134, true, ((mkRat (13599) 100000))⟩,
    ⟨489, true, ((mkRat (3021) 31250))⟩,
    ⟨25, true, ((mkRat (94453) 1000000))⟩,
    ⟨135, true, ((mkRat (131671) 1000000))⟩,
    ⟨245, true, ((mkRat (11673) 100000))⟩,
    ⟨49, false, ((mkRat (159093) 250000))⟩,
    ⟨345, true, ((mkRat (54791) 250000))⟩,
    ⟨459, true, ((mkRat (30459) 250000))⟩,
    ⟨35, false, ((mkRat (679187) 1000000))⟩,
    ⟨136, true, ((mkRat (113057) 1000000))⟩,
    ⟨346, true, ((mkRat (144763) 1000000))⟩,
    ⟨469, true, ((mkRat (63109) 500000))⟩,
    ⟨379, true, ((mkRat (141043) 1000000))⟩,
    ⟨16, false, ((mkRat (793943) 1000000))⟩,
    ⟨49, true, ((mkRat (76959) 250000))⟩,
    ⟨123, true, ((mkRat (299057) 1000000))⟩,
    ⟨347, true, ((mkRat (327043) 1000000))⟩,
    ⟨134, true, ((mkRat (27213) 200000))⟩,
    ⟨489, true, ((mkRat (12097) 125000))⟩,
    ⟨25, true, ((mkRat (94477) 1000000))⟩,
    ⟨135, true, ((mkRat (65849) 500000))⟩,
    ⟨245, true, ((mkRat (116741) 1000000))⟩,
    ⟨49, false, ((mkRat (159067) 250000))⟩,
    ⟨345, true, ((mkRat (219313) 1000000))⟩,
    ⟨459, true, ((mkRat (15257) 125000))⟩,
    ⟨35, false, ((mkRat (339519) 500000))⟩,
    ⟨136, true, ((mkRat (56543) 500000))⟩,
    ⟨346, true, ((mkRat (28963) 200000))⟩,
    ⟨469, true, ((mkRat (126403) 1000000))⟩,
    ⟨379, true, ((mkRat (7057) 50000))⟩,
    ⟨16, false, ((mkRat (396957) 500000))⟩,
    ⟨49, true, ((mkRat (38507) 125000))⟩,
    ⟨123, true, ((mkRat (149543) 500000))⟩,
    ⟨347, true, ((mkRat (16357) 50000))⟩,
    ⟨134, true, ((mkRat (136087) 1000000))⟩,
    ⟨489, true, ((mkRat (96797) 1000000))⟩,
    ⟨25, true, ((mkRat (47241) 500000))⟩,
    ⟨135, true, ((mkRat (131701) 1000000))⟩,
    ⟨245, true, ((mkRat (14593) 125000))⟩,
    ⟨456, true, ((mkRat (24811) 250000))⟩,
    ⟨389, true, ((mkRat (2197) 15625))⟩,
    ⟨46, true, ((mkRat (71311) 250000))⟩,
    ⟨49, false, ((mkRat (636247) 1000000))⟩,
    ⟨345, true, ((mkRat (219339) 1000000))⟩,
    ⟨459, true, ((mkRat (15263) 125000))⟩,
    ⟨35, false, ((mkRat (169753) 250000))⟩,
    ⟨136, true, ((mkRat (113091) 1000000))⟩,
    ⟨346, true, ((mkRat (18103) 125000))⟩,
    ⟨469, true, ((mkRat (126441) 1000000))⟩,
    ⟨689, true, ((mkRat (49219) 500000))⟩,
    ⟨379, true, ((mkRat (35289) 250000))⟩,
    ⟨16, false, ((mkRat (793909) 1000000))⟩,
    ⟨49, true, ((mkRat (38513) 125000))⟩,
    ⟨347, true, ((mkRat (81789) 250000))⟩,
    ⟨134, true, ((mkRat (34023) 250000))⟩,
    ⟨489, true, ((mkRat (48401) 500000))⟩,
    ⟨25, true, ((mkRat (94483) 1000000))⟩,
    ⟨389, true, ((mkRat (140611) 1000000))⟩,
    ⟨24, true, ((mkRat (304227) 1000000))⟩,
    ⟨49, false, ((mkRat (318121) 500000))⟩,
    ⟨345, true, ((mkRat (13709) 62500))⟩,
    ⟨459, true, ((mkRat (24423) 200000))⟩,
    ⟨35, false, ((mkRat (679007) 1000000))⟩,
    ⟨346, true, ((mkRat (72413) 500000))⟩,
    ⟨469, true, ((mkRat (126449) 1000000))⟩,
    ⟨379, true, ((mkRat (141159) 1000000))⟩,
    ⟨49, true, ((mkRat (61623) 200000))⟩,
    ⟨134, true, ((mkRat (136093) 1000000))⟩,
    ⟨489, true, ((mkRat (96803) 1000000))⟩,
    ⟨345, true, ((mkRat (43869) 200000))⟩,
    ⟨459, true, ((mkRat (122117) 1000000))⟩,
    ⟨35, false, ((mkRat (339503) 500000))⟩,
    ⟨469, true, ((mkRat (126451) 1000000))⟩,
    ⟨49, true, ((mkRat (308117) 1000000))⟩,
    ⟨468, true, ((mkRat (80423) 250000))⟩]
theorem bittt_node_rmpppmmmmppppStage0Records_eq : bittt_node_rmpppmmmmppppStage0Records = bittt_node_rmpppmmmmppppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmppppStage0Area0_checked :
    bittt_node_rmpppmmmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts5 bittt_node_rmpppmmmmppppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage0Area1_checked :
    bittt_node_rmpppmmmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts5 bittt_node_rmpppmmmmppppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage0Area2_checked :
    bittt_node_rmpppmmmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts5 bittt_node_rmpppmmmmppppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage0Area3_checked :
    bittt_node_rmpppmmmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts5 bittt_node_rmpppmmmmppppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage0Area4_checked :
    bittt_node_rmpppmmmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts5 bittt_node_rmpppmmmmppppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage0Area5_checked :
    bittt_node_rmpppmmmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts5 bittt_node_rmpppmmmmppppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage0Area6_checked :
    bittt_node_rmpppmmmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts5 bittt_node_rmpppmmmmppppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage0Area7_checked :
    bittt_node_rmpppmmmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts5 bittt_node_rmpppmmmmppppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage0Area8_checked :
    bittt_node_rmpppmmmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts5 bittt_node_rmpppmmmmppppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage0Area9_checked :
    bittt_node_rmpppmmmmppppStage0.area.checkSlice .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts5 bittt_node_rmpppmmmmppppStage0Records (108,9) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage0Area_checked :
    bittt_node_rmpppmmmmppppStage0.area.check .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmppppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 9)] bittt_node_rmpppmmmmppppStage0Records_eq (by decide +kernel) bittt_node_rmpppmmmmppppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppppStage0Area0_checked, bittt_node_rmpppmmmmppppStage0Area1_checked, bittt_node_rmpppmmmmppppStage0Area2_checked, bittt_node_rmpppmmmmppppStage0Area3_checked, bittt_node_rmpppmmmmppppStage0Area4_checked, bittt_node_rmpppmmmmppppStage0Area5_checked, bittt_node_rmpppmmmmppppStage0Area6_checked, bittt_node_rmpppmmmmppppStage0Area7_checked, bittt_node_rmpppmmmmppppStage0Area8_checked, bittt_node_rmpppmmmmppppStage0Area9_checked]

theorem bittt_node_rmpppmmmmppppStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmmmppppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts5 bittt_node_rmpppmmmmppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage0Factors1_checked :
    (listSlice bittt_node_rmpppmmmmppppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts5 bittt_node_rmpppmmmmppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage0Factors2_checked :
    (listSlice bittt_node_rmpppmmmmppppStage0.coordinate.factors (16,3)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts5 bittt_node_rmpppmmmmppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage0Factors_checked : bittt_node_rmpppmmmmppppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts5 bittt_node_rmpppmmmmppppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppppStage0Factors0_checked, bittt_node_rmpppmmmmppppStage0Factors1_checked, bittt_node_rmpppmmmmppppStage0Factors2_checked]

def bittt_node_rmpppmmmmppppStage0CutData1 : List Cut := (bittt_node_rmpppmmmmppppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmppppStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (304227) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (62969) 100000)), ((mkRat (795817) 1000000), 1), ((mkRat (465163) 1000000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (67429) 200000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]
theorem bittt_node_rmpppmmmmppppStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0CutData1 = some bittt_node_rmpppmmmmppppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmppppStage0CutData2 : List Cut := (bittt_node_rmpppmmmmppppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmppppStage0CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (304227) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295487) 1000000), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (592359) 1000000)), ((mkRat (795817) 1000000), 1), ((mkRat (465163) 1000000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (67429) 200000), (mkRat (102641) 125000)), ((mkRat (374407) 1000000), (mkRat (173149) 200000))]
theorem bittt_node_rmpppmmmmppppStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppStage0CutBox1 bittt_node_rmpppmmmmppppStage0CutData2 = some bittt_node_rmpppmmmmppppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmppppStage0CutData3 : List Cut := (bittt_node_rmpppmmmmppppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmppppStage0CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (304227) 1000000), (mkRat (977421) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (59991) 500000), (mkRat (120163) 200000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (4632) 15625), (mkRat (907) 1000)), ((mkRat (753) 6250), (mkRat (592359) 1000000)), ((mkRat (795817) 1000000), 1), ((mkRat (465163) 1000000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (42867) 125000), (mkRat (808409) 1000000)), ((mkRat (374407) 1000000), (mkRat (173149) 200000))]
theorem bittt_node_rmpppmmmmppppStage0Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppStage0CutBox2 bittt_node_rmpppmmmmppppStage0CutData3 = some bittt_node_rmpppmmmmppppStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmppppStage0CutData4 : List Cut := (bittt_node_rmpppmmmmppppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmppppStage0CutBox4 : Box := [((mkRat (347) 500), 1), ((mkRat (304227) 1000000), (mkRat (977421) 1000000)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (59991) 500000), (mkRat (120163) 200000)), ((mkRat (145079) 500000), (mkRat (391049) 500000)), ((mkRat (4632) 15625), (mkRat (907) 1000)), ((mkRat (120569) 1000000), (mkRat (592359) 1000000)), ((mkRat (795817) 1000000), 1), ((mkRat (465163) 1000000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (441077) 500000)), ((mkRat (603343) 1000000), 1), ((mkRat (42867) 125000), (mkRat (201689) 250000)), ((mkRat (193563) 500000), (mkRat (27031) 31250))]
theorem bittt_node_rmpppmmmmppppStage0Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppStage0CutBox3 bittt_node_rmpppmmmmppppStage0CutData4 = some bittt_node_rmpppmmmmppppStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmppppStage0CutData5 : List Cut := (bittt_node_rmpppmmmmppppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmppppStage0CutBox5 : Box := [((mkRat (347) 500), 1), ((mkRat (304227) 1000000), (mkRat (977421) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (59991) 500000), (mkRat (120163) 200000)), ((mkRat (145079) 500000), (mkRat (391049) 500000)), ((mkRat (4632) 15625), (mkRat (907) 1000)), ((mkRat (120569) 1000000), (mkRat (592359) 1000000)), ((mkRat (79601) 100000), 1), ((mkRat (467311) 1000000), (mkRat (11027) 12500)), ((mkRat (75011) 100000), (mkRat (110229) 125000)), ((mkRat (603343) 1000000), 1), ((mkRat (344119) 1000000), (mkRat (201689) 250000)), ((mkRat (193563) 500000), (mkRat (27031) 31250))]
theorem bittt_node_rmpppmmmmppppStage0Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppStage0CutBox4 bittt_node_rmpppmmmmppppStage0CutData5 = some bittt_node_rmpppmmmmppppStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmppppStage0CutData6 : List Cut := (bittt_node_rmpppmmmmppppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmppppStage0CutBox6 : Box := [((mkRat (347) 500), 1), ((mkRat (304227) 1000000), (mkRat (977421) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (59991) 500000), (mkRat (120163) 200000)), ((mkRat (145079) 500000), (mkRat (391049) 500000)), ((mkRat (4632) 15625), (mkRat (907) 1000)), ((mkRat (120569) 1000000), (mkRat (592193) 1000000)), ((mkRat (79601) 100000), 1), ((mkRat (467311) 1000000), (mkRat (176421) 200000)), ((mkRat (75011) 100000), (mkRat (110229) 125000)), ((mkRat (603343) 1000000), 1), ((mkRat (344119) 1000000), (mkRat (806037) 1000000)), ((mkRat (39047) 100000), (mkRat (864823) 1000000))]
theorem bittt_node_rmpppmmmmppppStage0Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppStage0CutBox5 bittt_node_rmpppmmmmppppStage0CutData6 = some bittt_node_rmpppmmmmppppStage0CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmppppStage0CutData7 : List Cut := (bittt_node_rmpppmmmmppppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmppppStage0CutBox7 : Box := [((mkRat (347) 500), 1), ((mkRat (304227) 1000000), (mkRat (977421) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (15001) 125000), (mkRat (120163) 200000)), ((mkRat (18151) 62500), (mkRat (391049) 500000)), ((mkRat (74129) 250000), (mkRat (907) 1000)), ((mkRat (60603) 500000), (mkRat (592193) 1000000)), ((mkRat (79601) 100000), 1), ((mkRat (467311) 1000000), (mkRat (176421) 200000)), ((mkRat (75011) 100000), (mkRat (110229) 125000)), ((mkRat (603343) 1000000), 1), ((mkRat (34443) 100000), (mkRat (806037) 1000000)), ((mkRat (39047) 100000), (mkRat (864823) 1000000))]
theorem bittt_node_rmpppmmmmppppStage0Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppStage0CutBox6 bittt_node_rmpppmmmmppppStage0CutData7 = some bittt_node_rmpppmmmmppppStage0CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmppppStage0CutData8 : List Cut := (bittt_node_rmpppmmmmppppStage0.coordinate.updates.drop 35).take 1
def bittt_node_rmpppmmmmppppStage0CutBox8 : Box := [((mkRat (347) 500), 1), ((mkRat (304227) 1000000), (mkRat (977421) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (15001) 125000), (mkRat (120163) 200000)), ((mkRat (18151) 62500), (mkRat (391049) 500000)), ((mkRat (74129) 250000), (mkRat (907) 1000)), ((mkRat (60603) 500000), (mkRat (592193) 1000000)), ((mkRat (79601) 100000), 1), ((mkRat (467311) 1000000), (mkRat (176421) 200000)), ((mkRat (75011) 100000), (mkRat (110229) 125000)), ((mkRat (302773) 500000), 1), ((mkRat (34443) 100000), (mkRat (806037) 1000000)), ((mkRat (39047) 100000), (mkRat (864823) 1000000))]
theorem bittt_node_rmpppmmmmppppStage0Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppStage0CutBox7 bittt_node_rmpppmmmmppppStage0CutData8 = some bittt_node_rmpppmmmmppppStage0CutBox8 := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0.coordinate.updates = some bittt_node_rmpppmmmmppppStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmppppStage0CutData1 ++ (bittt_node_rmpppmmmmppppStage0CutData2 ++ (bittt_node_rmpppmmmmppppStage0CutData3 ++ (bittt_node_rmpppmmmmppppStage0CutData4 ++ (bittt_node_rmpppmmmmppppStage0CutData5 ++ (bittt_node_rmpppmmmmppppStage0CutData6 ++ (bittt_node_rmpppmmmmppppStage0CutData7 ++ (bittt_node_rmpppmmmmppppStage0CutData8)))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmppppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmppppStage0CutBox8 = bittt_node_rmpppmmmmppppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppStage0Input updates = some bittt_node_rmpppmmmmppppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmppppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppStage0Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppStage0Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppStage0Cut7_checked (bittt_node_rmpppmmmmppppStage0Cut8_checked)))))))))

theorem bittt_node_rmpppmmmmppppStage0Coordinate_checked :
    bittt_node_rmpppmmmmppppStage0.coordinate.check .bittt bittt_node_rmpppmmmmppppStage0Input bittt_node_rmpppmmmmppppStage0Facts5 bittt_node_rmpppmmmmppppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmppppStage0Factors_checked bittt_node_rmpppmmmmppppStage0Cuts_checked

theorem bittt_node_rmpppmmmmppppStage0_checked : bittt_node_rmpppmmmmppppStage0.check .bittt bittt_node_rmpppmmmmppppStage0Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmppppStage0Signs_checked bittt_node_rmpppmmmmppppStage0Area_checked (bittt_node_rmpppmmmmppppStage0Records_eq ▸ bittt_node_rmpppmmmmppppStage0Coordinate_checked)

def bittt_node_rmpppmmmmppppStage1Input : Box := [((mkRat (347) 500), 1), ((mkRat (304227) 1000000), (mkRat (977421) 1000000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (311853) 1000000)), ((mkRat (15001) 125000), (mkRat (120163) 200000)), ((mkRat (18151) 62500), (mkRat (391049) 500000)), ((mkRat (74129) 250000), (mkRat (907) 1000)), ((mkRat (60603) 500000), (mkRat (592193) 1000000)), ((mkRat (79601) 100000), 1), ((mkRat (467311) 1000000), (mkRat (176421) 200000)), ((mkRat (75011) 100000), (mkRat (110229) 125000)), ((mkRat (302773) 500000), 1), ((mkRat (34443) 100000), (mkRat (806037) 1000000)), ((mkRat (39047) 100000), (mkRat (864823) 1000000))]

def bittt_node_rmpppmmmmppppStage1Facts0 : List SFact := (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))

def bittt_node_rmpppmmmmppppStage1SignData1 : List SignStep := (bittt_node_rmpppmmmmppppStage1.signs.drop 0).take 8
def bittt_node_rmpppmmmmppppStage1Facts1 : List SFact := bittt_node_rmpppmmmmppppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppppStage1Facts0
theorem bittt_node_rmpppmmmmppppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1Facts0 bittt_node_rmpppmmmmppppStage1SignData1 = some bittt_node_rmpppmmmmppppStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmppppStage1SignData2 : List SignStep := (bittt_node_rmpppmmmmppppStage1.signs.drop 8).take 8
def bittt_node_rmpppmmmmppppStage1Facts2 : List SFact := bittt_node_rmpppmmmmppppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppppStage1Facts1
theorem bittt_node_rmpppmmmmppppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1Facts1 bittt_node_rmpppmmmmppppStage1SignData2 = some bittt_node_rmpppmmmmppppStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmppppStage1SignData3 : List SignStep := (bittt_node_rmpppmmmmppppStage1.signs.drop 16).take 8
def bittt_node_rmpppmmmmppppStage1Facts3 : List SFact := bittt_node_rmpppmmmmppppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppppStage1Facts2
theorem bittt_node_rmpppmmmmppppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1Facts2 bittt_node_rmpppmmmmppppStage1SignData3 = some bittt_node_rmpppmmmmppppStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmppppStage1SignData4 : List SignStep := (bittt_node_rmpppmmmmppppStage1.signs.drop 24).take 8
def bittt_node_rmpppmmmmppppStage1Facts4 : List SFact := bittt_node_rmpppmmmmppppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppppStage1Facts3
theorem bittt_node_rmpppmmmmppppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1Facts3 bittt_node_rmpppmmmmppppStage1SignData4 = some bittt_node_rmpppmmmmppppStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmppppStage1SignData5 : List SignStep := (bittt_node_rmpppmmmmppppStage1.signs.drop 32).take 6
def bittt_node_rmpppmmmmppppStage1Facts5 : List SFact := bittt_node_rmpppmmmmppppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmppppStage1Facts4
theorem bittt_node_rmpppmmmmppppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1Facts4 bittt_node_rmpppmmmmppppStage1SignData5 = some bittt_node_rmpppmmmmppppStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1Facts0 bittt_node_rmpppmmmmppppStage1.signs = some bittt_node_rmpppmmmmppppStage1Facts5 := by
  let chunks := bittt_node_rmpppmmmmppppStage1SignData1 ++ (bittt_node_rmpppmmmmppppStage1SignData2 ++ (bittt_node_rmpppmmmmppppStage1SignData3 ++ (bittt_node_rmpppmmmmppppStage1SignData4 ++ (bittt_node_rmpppmmmmppppStage1SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmppppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1Facts0 steps = some bittt_node_rmpppmmmmppppStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmppppStage1Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmppppStage1Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmppppStage1Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmppppStage1Signs4_checked (bittt_node_rmpppmmmmppppStage1Signs5_checked)))))

theorem bittt_node_rmpppmmmmppppStage1Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmppppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage1Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmppppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage1Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmppppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage1Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmppppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage1Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmppppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage1Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmppppStage1.area.seeds (40,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage1Seeds_checked : bittt_node_rmpppmmmmppppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppppStage1Seeds0_checked, bittt_node_rmpppmmmmppppStage1Seeds1_checked, bittt_node_rmpppmmmmppppStage1Seeds2_checked, bittt_node_rmpppmmmmppppStage1Seeds3_checked, bittt_node_rmpppmmmmppppStage1Seeds4_checked, bittt_node_rmpppmmmmppppStage1Seeds5_checked]

def bittt_node_rmpppmmmmppppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (304227) 1000000))⟩,
    ⟨34, true, ((mkRat (198293725603) 226750000000))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (977421) 1000000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (311853) 1000000))⟩,
    ⟨24, false, ((mkRat (977421) 1000000))⟩,
    ⟨34, false, ((mkRat (247787809) 250000000))⟩,
    ⟨35, false, ((mkRat (24083733713) 31250000000))⟩,
    ⟨37, false, ((mkRat (20159156013) 25000000000))⟩,
    ⟨47, false, ((mkRat (956540077) 1000000000))⟩,
    ⟨48, false, ((mkRat (412758111) 500000000))⟩,
    ⟨124, false, ((mkRat (64439601) 125000000))⟩,
    ⟨345, false, ((mkRat (38697) 62500))⟩,
    ⟨49, false, ((mkRat (639517) 1000000))⟩,
    ⟨25, true, ((mkRat (94363) 1000000))⟩,
    ⟨136, true, ((mkRat (94969) 1000000))⟩,
    ⟨134, true, ((mkRat (17587) 125000))⟩,
    ⟨489, true, ((mkRat (473) 5000))⟩,
    ⟨135, true, ((mkRat (1363) 10000))⟩,
    ⟨245, true, ((mkRat (15069) 125000))⟩,
    ⟨379, true, ((mkRat (47417) 500000))⟩,
    ⟨49, false, ((mkRat (637917) 1000000))⟩,
    ⟨123, true, ((mkRat (280969) 1000000))⟩,
    ⟨347, true, ((mkRat (140417) 500000))⟩,
    ⟨234, true, ((mkRat (139381) 1000000))⟩,
    ⟨345, true, ((mkRat (209453) 1000000))⟩,
    ⟨459, true, ((mkRat (118351) 1000000))⟩,
    ⟨35, false, ((mkRat (688699) 1000000))⟩,
    ⟨136, true, ((mkRat (112121) 1000000))⟩,
    ⟨346, true, ((mkRat (73187) 500000))⟩,
    ⟨379, true, ((mkRat (5419) 40000))⟩,
    ⟨16, false, ((mkRat (794879) 1000000))⟩,
    ⟨49, true, ((mkRat (304351) 1000000))⟩,
    ⟨123, true, ((mkRat (298121) 1000000))⟩,
    ⟨347, true, ((mkRat (12859) 40000))⟩,
    ⟨134, true, ((mkRat (141049) 1000000))⟩,
    ⟨489, true, ((mkRat (19413) 200000))⟩,
    ⟨25, true, ((mkRat (9623) 100000))⟩,
    ⟨135, true, ((mkRat (138119) 1000000))⟩,
    ⟨245, true, ((mkRat (7553) 62500))⟩,
    ⟨456, true, ((mkRat (20619) 200000))⟩,
    ⟨46, true, ((mkRat (57819) 200000))⟩,
    ⟨49, false, ((mkRat (158863) 250000))⟩,
    ⟨459, true, ((mkRat (122191) 1000000))⟩,
    ⟨345, true, ((mkRat (45497) 200000))⟩,
    ⟨35, false, ((mkRat (670667) 1000000))⟩,
    ⟨16, false, ((mkRat (787751) 1000000))⟩,
    ⟨136, true, ((mkRat (28847) 250000))⟩,
    ⟨346, true, ((mkRat (15281) 100000))⟩,
    ⟨379, true, ((mkRat (140609) 1000000))⟩,
    ⟨49, true, ((mkRat (308191) 1000000))⟩,
    ⟨123, true, ((mkRat (75347) 250000))⟩,
    ⟨347, true, ((mkRat (326609) 1000000))⟩,
    ⟨134, true, ((mkRat (35399) 250000))⟩,
    ⟨489, true, ((mkRat (48719) 500000))⟩,
    ⟨25, true, ((mkRat (96363) 1000000))⟩,
    ⟨135, true, ((mkRat (13843) 100000))⟩,
    ⟨245, true, ((mkRat (3023) 25000))⟩,
    ⟨456, true, ((mkRat (51573) 500000))⟩,
    ⟨46, true, ((mkRat (144573) 500000))⟩,
    ⟨49, false, ((mkRat (635079) 1000000))⟩,
    ⟨459, true, ((mkRat (30697) 250000))⟩,
    ⟨345, true, ((mkRat (45889) 200000))⟩,
    ⟨35, false, ((mkRat (668707) 1000000))⟩,
    ⟨16, false, ((mkRat (781257) 1000000))⟩,
    ⟨136, true, ((mkRat (115769) 1000000))⟩,
    ⟨346, true, ((mkRat (15353) 100000))⟩,
    ⟨379, true, ((mkRat (141271) 1000000))⟩,
    ⟨49, true, ((mkRat (77197) 250000))⟩,
    ⟨123, true, ((mkRat (301769) 1000000))⟩,
    ⟨347, true, ((mkRat (327271) 1000000))⟩,
    ⟨134, true, ((mkRat (141679) 1000000))⟩,
    ⟨489, true, ((mkRat (12187) 125000))⟩,
    ⟨25, true, ((mkRat (19279) 200000))⟩,
    ⟨135, true, ((mkRat (69233) 500000))⟩,
    ⟨245, true, ((mkRat (30233) 250000))⟩,
    ⟨456, true, ((mkRat (103153) 1000000))⟩,
    ⟨46, true, ((mkRat (289153) 1000000))⟩,
    ⟨49, false, ((mkRat (635021) 1000000))⟩,
    ⟨459, true, ((mkRat (122879) 1000000))⟩,
    ⟨345, true, ((mkRat (57581) 250000))⟩,
    ⟨35, false, ((mkRat (166957) 250000))⟩,
    ⟨16, false, ((mkRat (780531) 1000000))⟩,
    ⟨136, true, ((mkRat (115927) 1000000))⟩,
    ⟨346, true, ((mkRat (30771) 200000))⟩,
    ⟨379, true, ((mkRat (141359) 1000000))⟩,
    ⟨49, true, ((mkRat (308879) 1000000))⟩,
    ⟨123, true, ((mkRat (301927) 1000000))⟩,
    ⟨347, true, ((mkRat (327359) 1000000))⟩,
    ⟨134, true, ((mkRat (35423) 250000))⟩,
    ⟨489, true, ((mkRat (19501) 200000))⟩,
    ⟨25, true, ((mkRat (96401) 1000000))⟩,
    ⟨135, true, ((mkRat (138481) 1000000))⟩,
    ⟨245, true, ((mkRat (24187) 200000))⟩,
    ⟨456, true, ((mkRat (20631) 200000))⟩,
    ⟨46, true, ((mkRat (57831) 200000))⟩,
    ⟨49, false, ((mkRat (158753) 250000))⟩,
    ⟨459, true, ((mkRat (24579) 200000))⟩,
    ⟨345, true, ((mkRat (46091) 200000))⟩,
    ⟨35, false, ((mkRat (667697) 1000000))⟩,
    ⟨16, false, ((mkRat (780203) 1000000))⟩,
    ⟨136, true, ((mkRat (115951) 1000000))⟩,
    ⟨346, true, ((mkRat (153903) 1000000))⟩,
    ⟨379, true, ((mkRat (141371) 1000000))⟩,
    ⟨49, true, ((mkRat (61779) 200000))⟩,
    ⟨123, true, ((mkRat (301951) 1000000))⟩,
    ⟨347, true, ((mkRat (327371) 1000000))⟩,
    ⟨134, true, ((mkRat (70847) 500000))⟩,
    ⟨489, true, ((mkRat (48753) 500000))⟩,
    ⟨25, true, ((mkRat (48201) 500000))⟩,
    ⟨135, true, ((mkRat (34621) 250000))⟩,
    ⟨24, true, ((mkRat (310337) 1000000))⟩,
    ⟨459, true, ((mkRat (61449) 500000))⟩,
    ⟨345, true, ((mkRat (461) 2000))⟩,
    ⟨35, false, ((mkRat (166913) 250000))⟩,
    ⟨16, false, ((mkRat (390077) 500000))⟩,
    ⟨346, true, ((mkRat (481) 3125))⟩,
    ⟨379, true, ((mkRat (35343) 250000))⟩,
    ⟨49, true, ((mkRat (154449) 500000))⟩,
    ⟨347, true, ((mkRat (81843) 250000))⟩,
    ⟨489, true, ((mkRat (97507) 1000000))⟩,
    ⟨389, true, ((mkRat (145293) 1000000))⟩,
    ⟨345, true, ((mkRat (230507) 1000000))⟩,
    ⟨35, false, ((mkRat (133529) 200000))⟩,
    ⟨469, true, ((mkRat (63619) 500000))⟩,
    ⟨689, true, ((mkRat (99031) 1000000))⟩,
    ⟨468, true, ((mkRat (5059) 15625))⟩]
theorem bittt_node_rmpppmmmmppppStage1Records_eq : bittt_node_rmpppmmmmppppStage1Records = bittt_node_rmpppmmmmppppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmppppStage1Area0_checked :
    bittt_node_rmpppmmmmppppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1Facts5 bittt_node_rmpppmmmmppppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage1Area1_checked :
    bittt_node_rmpppmmmmppppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1Facts5 bittt_node_rmpppmmmmppppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage1Area2_checked :
    bittt_node_rmpppmmmmppppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1Facts5 bittt_node_rmpppmmmmppppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage1Area3_checked :
    bittt_node_rmpppmmmmppppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1Facts5 bittt_node_rmpppmmmmppppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage1Area4_checked :
    bittt_node_rmpppmmmmppppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1Facts5 bittt_node_rmpppmmmmppppStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage1Area5_checked :
    bittt_node_rmpppmmmmppppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1Facts5 bittt_node_rmpppmmmmppppStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage1Area6_checked :
    bittt_node_rmpppmmmmppppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1Facts5 bittt_node_rmpppmmmmppppStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage1Area7_checked :
    bittt_node_rmpppmmmmppppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1Facts5 bittt_node_rmpppmmmmppppStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage1Area8_checked :
    bittt_node_rmpppmmmmppppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1Facts5 bittt_node_rmpppmmmmppppStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage1Area9_checked :
    bittt_node_rmpppmmmmppppStage1.area.checkSlice .bittt bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1Facts5 bittt_node_rmpppmmmmppppStage1Records (108,7) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage1Area_checked :
    bittt_node_rmpppmmmmppppStage1.area.check .bittt bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmppppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 7)] bittt_node_rmpppmmmmppppStage1Records_eq (by decide +kernel) bittt_node_rmpppmmmmppppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppppStage1Area0_checked, bittt_node_rmpppmmmmppppStage1Area1_checked, bittt_node_rmpppmmmmppppStage1Area2_checked, bittt_node_rmpppmmmmppppStage1Area3_checked, bittt_node_rmpppmmmmppppStage1Area4_checked, bittt_node_rmpppmmmmppppStage1Area5_checked, bittt_node_rmpppmmmmppppStage1Area6_checked, bittt_node_rmpppmmmmppppStage1Area7_checked, bittt_node_rmpppmmmmppppStage1Area8_checked, bittt_node_rmpppmmmmppppStage1Area9_checked]

theorem bittt_node_rmpppmmmmppppStage1Factors0_checked :
    (listSlice bittt_node_rmpppmmmmppppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1Facts5 bittt_node_rmpppmmmmppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage1Factors1_checked :
    (listSlice bittt_node_rmpppmmmmppppStage1.coordinate.factors (8,7)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1Facts5 bittt_node_rmpppmmmmppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage1Factors_checked : bittt_node_rmpppmmmmppppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1Facts5 bittt_node_rmpppmmmmppppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmppppStage1Factors0_checked, bittt_node_rmpppmmmmppppStage1Factors1_checked]

def bittt_node_rmpppmmmmppppStage1CutData1 : List Cut := (bittt_node_rmpppmmmmppppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmppppStage1CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (310337) 1000000), (mkRat (122157) 125000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (310187) 1000000)), ((mkRat (15001) 125000), (mkRat (120163) 200000)), ((mkRat (18151) 62500), (mkRat (391049) 500000)), ((mkRat (74129) 250000), (mkRat (907) 1000)), ((mkRat (60603) 500000), (mkRat (592193) 1000000)), ((mkRat (398617) 500000), 1), ((mkRat (467311) 1000000), (mkRat (176421) 200000)), ((mkRat (150063) 200000), (mkRat (110229) 125000)), ((mkRat (302773) 500000), 1), ((mkRat (34443) 100000), (mkRat (806037) 1000000)), ((mkRat (39047) 100000), (mkRat (864823) 1000000))]
theorem bittt_node_rmpppmmmmppppStage1Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1CutData1 = some bittt_node_rmpppmmmmppppStage1CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmppppStage1CutData2 : List Cut := (bittt_node_rmpppmmmmppppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmpppmmmmppppStage1CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (310337) 1000000), (mkRat (122157) 125000)), ((mkRat (23787) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (310187) 1000000)), ((mkRat (15001) 125000), (mkRat (300223) 500000)), ((mkRat (18151) 62500), (mkRat (156407) 200000)), ((mkRat (74129) 250000), (mkRat (907) 1000)), ((mkRat (60603) 500000), (mkRat (589551) 1000000)), ((mkRat (398617) 500000), 1), ((mkRat (467617) 1000000), (mkRat (176421) 200000)), ((mkRat (150063) 200000), (mkRat (110229) 125000)), ((mkRat (302773) 500000), 1), ((mkRat (34443) 100000), (mkRat (806037) 1000000)), ((mkRat (391187) 1000000), (mkRat (864823) 1000000))]
theorem bittt_node_rmpppmmmmppppStage1Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppStage1CutBox1 bittt_node_rmpppmmmmppppStage1CutData2 = some bittt_node_rmpppmmmmppppStage1CutBox2 := by
  decide +kernel

def bittt_node_rmpppmmmmppppStage1CutData3 : List Cut := (bittt_node_rmpppmmmmppppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmpppmmmmppppStage1CutBox3 : Box := [((mkRat (347) 500), 1), ((mkRat (310337) 1000000), (mkRat (122157) 125000)), ((mkRat (23791) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (310187) 1000000)), ((mkRat (15001) 125000), (mkRat (300223) 500000)), ((mkRat (18151) 62500), (mkRat (156407) 200000)), ((mkRat (300427) 1000000), (mkRat (907) 1000)), ((mkRat (60603) 500000), (mkRat (589551) 1000000)), ((mkRat (398617) 500000), 1), ((mkRat (467617) 1000000), (mkRat (176421) 200000)), ((mkRat (150063) 200000), (mkRat (110229) 125000)), ((mkRat (302773) 500000), 1), ((mkRat (172639) 500000), (mkRat (800769) 1000000)), ((mkRat (391187) 1000000), (mkRat (864783) 1000000))]
theorem bittt_node_rmpppmmmmppppStage1Cut3_checked : fastRefineBox (bittt_node_rmpppmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppStage1CutBox2 bittt_node_rmpppmmmmppppStage1CutData3 = some bittt_node_rmpppmmmmppppStage1CutBox3 := by
  decide +kernel

def bittt_node_rmpppmmmmppppStage1CutData4 : List Cut := (bittt_node_rmpppmmmmppppStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmpppmmmmppppStage1CutBox4 : Box := [((mkRat (347) 500), 1), ((mkRat (310337) 1000000), (mkRat (976229) 1000000)), ((mkRat (23791) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (310187) 1000000)), ((mkRat (15001) 125000), (mkRat (599717) 1000000)), ((mkRat (18151) 62500), (mkRat (390903) 500000)), ((mkRat (300427) 1000000), (mkRat (907) 1000)), ((mkRat (60603) 500000), (mkRat (589551) 1000000)), ((mkRat (398617) 500000), 1), ((mkRat (467633) 1000000), (mkRat (176421) 200000)), ((mkRat (150063) 200000), (mkRat (881821) 1000000)), ((mkRat (302773) 500000), 1), ((mkRat (172639) 500000), (mkRat (800769) 1000000)), ((mkRat (391187) 1000000), (mkRat (864783) 1000000))]
theorem bittt_node_rmpppmmmmppppStage1Cut4_checked : fastRefineBox (bittt_node_rmpppmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppStage1CutBox3 bittt_node_rmpppmmmmppppStage1CutData4 = some bittt_node_rmpppmmmmppppStage1CutBox4 := by
  decide +kernel

def bittt_node_rmpppmmmmppppStage1CutData5 : List Cut := (bittt_node_rmpppmmmmppppStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmpppmmmmppppStage1CutBox5 : Box := [((mkRat (347) 500), 1), ((mkRat (310337) 1000000), (mkRat (976229) 1000000)), ((mkRat (23791) 250000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (310187) 1000000)), ((mkRat (15001) 125000), (mkRat (599717) 1000000)), ((mkRat (18151) 62500), (mkRat (390903) 500000)), ((mkRat (150231) 500000), (mkRat (907) 1000)), ((mkRat (121589) 1000000), (mkRat (589551) 1000000)), ((mkRat (398617) 500000), 1), ((mkRat (467633) 1000000), (mkRat (176421) 200000)), ((mkRat (150063) 200000), (mkRat (881821) 1000000)), ((mkRat (302773) 500000), 1), ((mkRat (172639) 500000), (mkRat (200019) 250000)), ((mkRat (79291) 200000), (mkRat (864673) 1000000))]
theorem bittt_node_rmpppmmmmppppStage1Cut5_checked : fastRefineBox (bittt_node_rmpppmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppStage1CutBox4 bittt_node_rmpppmmmmppppStage1CutData5 = some bittt_node_rmpppmmmmppppStage1CutBox5 := by
  decide +kernel

def bittt_node_rmpppmmmmppppStage1CutData6 : List Cut := (bittt_node_rmpppmmmmppppStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmpppmmmmppppStage1CutBox6 : Box := [((mkRat (347) 500), 1), ((mkRat (310337) 1000000), (mkRat (976229) 1000000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (3877) 12500)), ((mkRat (15001) 125000), (mkRat (599717) 1000000)), ((mkRat (18151) 62500), (mkRat (390903) 500000)), ((mkRat (150231) 500000), (mkRat (907) 1000)), ((mkRat (121589) 1000000), (mkRat (589551) 1000000)), ((mkRat (797251) 1000000), 1), ((mkRat (467633) 1000000), (mkRat (176421) 200000)), ((mkRat (150063) 200000), (mkRat (881821) 1000000)), ((mkRat (605563) 1000000), 1), ((mkRat (43221) 125000), (mkRat (200019) 250000)), ((mkRat (79291) 200000), (mkRat (864673) 1000000))]
theorem bittt_node_rmpppmmmmppppStage1Cut6_checked : fastRefineBox (bittt_node_rmpppmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppStage1CutBox5 bittt_node_rmpppmmmmppppStage1CutData6 = some bittt_node_rmpppmmmmppppStage1CutBox6 := by
  decide +kernel

def bittt_node_rmpppmmmmppppStage1CutData7 : List Cut := (bittt_node_rmpppmmmmppppStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmpppmmmmppppStage1CutBox7 : Box := [((mkRat (347) 500), 1), ((mkRat (310337) 1000000), (mkRat (976229) 1000000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (3877) 12500)), ((mkRat (15001) 125000), (mkRat (599717) 1000000)), ((mkRat (18151) 62500), (mkRat (390903) 500000)), ((mkRat (150231) 500000), (mkRat (907) 1000)), ((mkRat (121589) 1000000), (mkRat (589537) 1000000)), ((mkRat (797251) 1000000), 1), ((mkRat (467733) 1000000), (mkRat (176421) 200000)), ((mkRat (150063) 200000), (mkRat (440903) 500000)), ((mkRat (605563) 1000000), 1), ((mkRat (43221) 125000), (mkRat (200019) 250000)), ((mkRat (49653) 125000), (mkRat (864609) 1000000))]
theorem bittt_node_rmpppmmmmppppStage1Cut7_checked : fastRefineBox (bittt_node_rmpppmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppStage1CutBox6 bittt_node_rmpppmmmmppppStage1CutData7 = some bittt_node_rmpppmmmmppppStage1CutBox7 := by
  decide +kernel

def bittt_node_rmpppmmmmppppStage1CutData8 : List Cut := (bittt_node_rmpppmmmmppppStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmpppmmmmppppStage1CutBox8 : Box := [((mkRat (347) 500), 1), ((mkRat (310337) 1000000), (mkRat (976229) 1000000)), ((mkRat (2977) 31250), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (3877) 12500)), ((mkRat (15001) 125000), (mkRat (599717) 1000000)), ((mkRat (4538) 15625), (mkRat (390903) 500000)), ((mkRat (150231) 500000), (mkRat (907) 1000)), ((mkRat (121623) 1000000), (mkRat (589537) 1000000)), ((mkRat (797251) 1000000), 1), ((mkRat (467733) 1000000), (mkRat (176421) 200000)), ((mkRat (150063) 200000), (mkRat (440903) 500000)), ((mkRat (121133) 200000), 1), ((mkRat (345839) 1000000), (mkRat (799961) 1000000)), ((mkRat (49653) 125000), (mkRat (864609) 1000000))]
theorem bittt_node_rmpppmmmmppppStage1Cut8_checked : fastRefineBox (bittt_node_rmpppmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppStage1CutBox7 bittt_node_rmpppmmmmppppStage1CutData8 = some bittt_node_rmpppmmmmppppStage1CutBox8 := by
  decide +kernel

theorem bittt_node_rmpppmmmmppppStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1.coordinate.updates = some bittt_node_rmpppmmmmppppStage1.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmppppStage1CutData1 ++ (bittt_node_rmpppmmmmppppStage1CutData2 ++ (bittt_node_rmpppmmmmppppStage1CutData3 ++ (bittt_node_rmpppmmmmppppStage1CutData4 ++ (bittt_node_rmpppmmmmppppStage1CutData5 ++ (bittt_node_rmpppmmmmppppStage1CutData6 ++ (bittt_node_rmpppmmmmppppStage1CutData7 ++ (bittt_node_rmpppmmmmppppStage1CutData8)))))))
  have hUpdates : chunks = bittt_node_rmpppmmmmppppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmppppStage1CutBox8 = bittt_node_rmpppmmmmppppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppStage1Input updates = some bittt_node_rmpppmmmmppppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmppppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmppppStage1Cut1_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppStage1Cut2_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppStage1Cut3_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppStage1Cut4_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppStage1Cut5_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppStage1Cut6_checked (fastRefineBox_compose bittt_node_rmpppmmmmppppStage1Cut7_checked (bittt_node_rmpppmmmmppppStage1Cut8_checked)))))))))

theorem bittt_node_rmpppmmmmppppStage1Coordinate_checked :
    bittt_node_rmpppmmmmppppStage1.coordinate.check .bittt bittt_node_rmpppmmmmppppStage1Input bittt_node_rmpppmmmmppppStage1Facts5 bittt_node_rmpppmmmmppppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmppppStage1Factors_checked bittt_node_rmpppmmmmppppStage1Cuts_checked

theorem bittt_node_rmpppmmmmppppStage1_checked : bittt_node_rmpppmmmmppppStage1.check .bittt bittt_node_rmpppmmmmppppStage1Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmppppStage1Signs_checked bittt_node_rmpppmmmmppppStage1Area_checked (bittt_node_rmpppmmmmppppStage1Records_eq ▸ bittt_node_rmpppmmmmppppStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
