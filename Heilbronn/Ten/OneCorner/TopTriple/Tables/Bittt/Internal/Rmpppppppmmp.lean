module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmpppppppmmp in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppppppmmpStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-102312427451) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-84260193897) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-228867588703) 1000000000000)),
    .box (0, 5, 7) false ((mkRat (-100444388731) 500000000000)),
    .box (0, 5, 8) false ((mkRat (-41330329203) 500000000000)),
    .box (0, 5, 9) false ((mkRat (-3566947077) 40000000000)),
    .box (1, 2, 9) true ((mkRat (-21674488919) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (23233117659) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-27274589011) 500000000000)),
    .box (1, 8, 9) false ((mkRat (40613436811) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-18457934599) 200000000000)),
    .box (2, 5, 7) false ((mkRat (-265186571703) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-240999374259) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-17233966153) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-27766295911) 125000000000)),
    .box (3, 5, 8) false ((mkRat (-3238142439) 15625000000)),
    .box (4, 5, 6) true ((mkRat (-6921794709) 200000000000)),
    .box (4, 5, 7) true ((mkRat (-15595403609) 125000000000)),
    .box (4, 5, 9) true ((mkRat (-72561745091) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (40322642557) 500000000000)),
    .box (5, 6, 7) true ((mkRat (85155644391) 1000000000000)),
    .box (5, 6, 8) true ((mkRat (7369895723) 200000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(4, 6, 7), [], 2, ((2, 6, 7), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨5, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (705959) 1000000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 9) false, ((mkRat (384456093933) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (74921) 200000))),
    (.floor (0, 2, 5) true, ((mkRat (35260744519) 200000000000))),
    (.floor (0, 3, 4) true, ((mkRat (901885514973) 1000000000000))),
    (.floor (0, 3, 5) true, ((mkRat (52337601589) 125000000000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (468451471091) 1000000000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 2, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 4, 6) false, ((mkRat (120157209) 1000000000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (895777) 1000000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (395207) 1000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (222386493797) 1000000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (895777) 1000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (755844987499) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (37751287) 50000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (23390390293) 25000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (431535911) 500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (82841233) 125000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (143678962381) 200000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (54239510337) 100000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (188296365827) 200000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (440314265889) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (532010547773) 1000000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (739967) 1000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (141213051227) 200000000000))),
    (.cap (2, 5, 7) false .box, ((mkRat (378535072181) 500000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (590985696533) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (533516207) 1000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [17, 7, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (362303) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [55, 45, 14], ⟨areaIndex (0, 4, 9), false, ((mkRat (42317) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [33, 18, 22], ⟨areaIndex (1, 2, 4), true, ((mkRat (306157) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [58, 33, 18], ⟨areaIndex (1, 4, 6), false, ((mkRat (89099) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [69, 27, 19, 23, 60], ⟨areaIndex (1, 4, 7), true, ((mkRat (52811) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 6⟩), [33, 67, 18, 6, 58], ⟨areaIndex (0, 2, 6), true, ((mkRat (126351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [34, 18, 33, 19, 58], ⟨areaIndex (2, 6, 7), true, ((mkRat (10427) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 5⟩), [29, 8, 65, 50, 53], ⟨areaIndex (2, 3, 4), true, ((mkRat (79599) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [38, 1, 23, 8, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (48803) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [44, 3, 71, 13, 55], ⟨areaIndex (1, 7, 8), true, ((mkRat (4357) 40000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [33, 0, 18, 8, 70, 50, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (64779) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [69, 12, 33, 3, 18, 11, 52], ⟨areaIndex (1, 4, 6), true, ((mkRat (180699) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 6 9), [18, 14, 36, 3, 20, 12, 52], ⟨areaIndex (1, 6, 9), true, ((mkRat (131161) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [9, 18, 40, 67, 77, 17, 57], ⟨areaIndex (0, 5, 6), true, ((mkRat (117877) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 7), [43, 67, 12, 69, 11, 18, 59], ⟨areaIndex (0, 4, 6), true, ((mkRat (183881) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 21, 74, 2, 8, 17, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (119817) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [82, 73, 40, 19, 25, 31, 64], ⟨areaIndex (1, 3, 6), true, ((mkRat (3077) 25000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [69, 41, 71, 32, 19, 39, 63], ⟨areaIndex (1, 3, 9), true, ((mkRat (9103) 62500))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [16, 45, 31, 24, 19, 39, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (16747) 125000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 6), [69, 46, 33, 28, 18, 45, 70], ⟨areaIndex (2, 7, 9), true, ((mkRat (64213) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [25, 2, 80], ⟨areaIndex (0, 1, 6), true, ((mkRat (303877) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [33, 72, 81], ⟨areaIndex (0, 2, 4), true, ((mkRat (12601) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [39, 8, 68], ⟨areaIndex (0, 3, 9), true, ((mkRat (317813) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [30, 18, 83], ⟨areaIndex (1, 2, 3), true, ((mkRat (7727) 25000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [33, 18, 78], ⟨areaIndex (1, 2, 4), true, ((mkRat (366699) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [28, 79, 46], ⟨areaIndex (1, 6, 7), true, ((mkRat (317161) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [85, 86, 45], ⟨areaIndex (2, 4, 7), true, ((mkRat (177701) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [49, 21, 10, 2, 67, 88], ⟨areaIndex (0, 2, 5), true, ((mkRat (36029) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [53, 40, 80, 77, 4, 84, 26], ⟨areaIndex (1, 6, 9), true, ((mkRat (137119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [54, 42, 15, 89, 1, 75, 23], ⟨areaIndex (1, 4, 9), true, ((mkRat (126499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 1, false⟩, [58, 33, 78, 18, 47, 49], ⟨areaIndex (0, 1, 6), false, ((mkRat (656357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 2, false⟩, [58, 33, 78, 18, 67, 88], ⟨areaIndex (0, 2, 6), true, ((mkRat (131259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 4, false⟩, [58, 33, 78, 18, 1, 51], ⟨areaIndex (0, 4, 6), false, ((mkRat (540757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [58, 33, 78, 18, 59, 71], ⟨areaIndex (1, 6, 7), false, ((mkRat (150129) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [58, 33, 78, 18, 19, 93], ⟨areaIndex (2, 6, 7), true, ((mkRat (44983) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [62, 41, 28, 84, 23, 38, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (14547) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 0, 4, false⟩, [100, 46, 28, 95, 1, 99, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (636287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [100, 46, 28, 95, 90, 30, 31], ⟨areaIndex (2, 3, 9), true, ((mkRat (126463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 7, false⟩, [100, 46, 28, 95, 19, 101], ⟨areaIndex (2, 7, 9), true, ((mkRat (135343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [66, 45, 41, 39, 83, 78, 92], ⟨areaIndex (1, 6, 9), true, ((mkRat (33391) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (844727147) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (122051162319) 250000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [87, 49], ⟨areaIndex (0, 4, 6), true, ((mkRat (3294) 15625))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 7, 8, 4, 1), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 7) false [5, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (0, 4, 7) false .box), ((mkRat (431535911) 500000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 7) false .box), ((mkRat (379080456639) 1000000000000))⟩⟩) ⟨areaIndex (0, 1, 7), areaIndex (0, 1, 4), areaIndex (0, 4, 7), (mkRat (20164) 15625)⟩, [3, 49], ⟨areaIndex (0, 4, 7), true, ((mkRat (240733) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (129825998581) 200000000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (532010547773) 1000000000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [90, 58], ⟨areaIndex (2, 3, 4), true, ((mkRat (179173) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 94, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (73229) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [33, 98, 107], ⟨areaIndex (0, 2, 4), true, ((mkRat (17403) 40000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [28, 106, 46], ⟨areaIndex (1, 6, 7), true, ((mkRat (70591) 200000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [85, 105, 45], ⟨areaIndex (2, 4, 7), true, ((mkRat (362319) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 42, 102], ⟨areaIndex (3, 4, 8), true, ((mkRat (37797) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [111, 2, 10, 110, 49], ⟨areaIndex (0, 2, 5), true, ((mkRat (94271) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [10, 87, 107, 2, 49], ⟨areaIndex (0, 5, 6), true, ((mkRat (121117) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [91, 76, 19, 23, 60], ⟨areaIndex (1, 4, 7), true, ((mkRat (118647) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 6⟩), [33, 110, 18, 111, 58], ⟨areaIndex (0, 2, 6), true, ((mkRat (68689) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [113, 18, 33, 19, 58], ⟨areaIndex (2, 6, 7), true, ((mkRat (90559) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [114, 1, 23, 8, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (7933) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [39, 1, 96, 8, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (263217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [44, 3, 117, 13, 55], ⟨areaIndex (1, 7, 8), true, ((mkRat (7071) 62500))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [91, 12, 33, 3, 18, 108, 52], ⟨areaIndex (1, 4, 6), true, ((mkRat (189749) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 21, 109, 2, 8, 17, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (121891) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [124, 119, 40, 19, 25, 31, 64], ⟨areaIndex (1, 3, 6), true, ((mkRat (125837) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [91, 41, 117, 104, 19, 39, 63], ⟨areaIndex (1, 3, 9), true, ((mkRat (160961) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [90, 45, 31, 96, 19, 39, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (70983) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 6), [91, 46, 33, 28, 18, 45, 70], ⟨areaIndex (2, 7, 9), true, ((mkRat (4507) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 115, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (187271) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [25, 2, 116], ⟨areaIndex (0, 1, 6), true, ((mkRat (307117) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [33, 118, 107], ⟨areaIndex (0, 2, 4), true, ((mkRat (220597) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [39, 8, 103], ⟨areaIndex (0, 3, 9), true, ((mkRat (179299) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [30, 18, 125], ⟨areaIndex (1, 2, 3), true, ((mkRat (311837) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [33, 18, 123], ⟨areaIndex (1, 2, 4), true, ((mkRat (375749) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [127, 128, 45], ⟨areaIndex (2, 4, 7), true, ((mkRat (37919) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [47, 17, 115, 2, 121, 96, 127], ⟨areaIndex (4, 5, 9), true, ((mkRat (71149) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [49, 21, 10, 2, 129, 131], ⟨areaIndex (0, 2, 5), true, ((mkRat (95979) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [49, 21, 10, 2, 130, 107], ⟨areaIndex (0, 5, 6), true, ((mkRat (121879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [53, 40, 138, 77, 121, 39, 136], ⟨areaIndex (4, 6, 9), true, ((mkRat (4897) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [54, 42, 15, 132, 1, 120, 23], ⟨areaIndex (1, 4, 9), true, ((mkRat (127477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 2, false⟩, [58, 33, 123, 18, 129, 131], ⟨areaIndex (0, 2, 6), true, ((mkRat (139867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [58, 33, 123, 18, 59, 117], ⟨areaIndex (1, 6, 7), false, ((mkRat (598283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [58, 33, 123, 18, 19, 135], ⟨areaIndex (2, 6, 7), true, ((mkRat (184011) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [62, 41, 28, 126, 23, 114, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (59657) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 0, 4, false⟩, [142, 46, 28, 106, 1, 99, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (635441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [142, 46, 28, 106, 133, 30, 31], ⟨areaIndex (2, 3, 9), true, ((mkRat (127017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [66, 45, 41, 39, 125, 123, 112], ⟨areaIndex (1, 6, 9), true, ((mkRat (176567) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (844727147) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (122051162319) 250000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [130, 49], ⟨areaIndex (0, 4, 6), true, ((mkRat (26633) 125000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (129825998581) 200000000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (532010547773) 1000000000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [133, 58], ⟨areaIndex (2, 3, 4), true, ((mkRat (180771) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 137, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (188979) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [25, 2, 138], ⟨areaIndex (0, 1, 6), true, ((mkRat (307879) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [33, 141, 148], ⟨areaIndex (0, 2, 4), true, ((mkRat (445931) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [28, 147, 46], ⟨areaIndex (1, 6, 7), true, ((mkRat (362567) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 42, 144], ⟨areaIndex (3, 4, 8), true, ((mkRat (152657) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [45, 139, 46], ⟨areaIndex (4, 6, 7), true, ((mkRat (12337) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [152, 2, 10, 150, 49], ⟨areaIndex (0, 2, 5), true, ((mkRat (193877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [10, 151, 148, 2, 49], ⟨areaIndex (0, 5, 6), true, ((mkRat (30647) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [134, 122, 19, 23, 60], ⟨areaIndex (1, 4, 7), true, ((mkRat (30391) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 6⟩), [33, 150, 18, 152, 58], ⟨areaIndex (0, 2, 6), true, ((mkRat (28253) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [154, 1, 23, 8, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (255093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [39, 1, 140, 8, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (2119) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [44, 3, 158, 13, 55], ⟨areaIndex (1, 7, 8), true, ((mkRat (57039) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [134, 12, 33, 3, 18, 108, 52], ⟨areaIndex (1, 4, 6), true, ((mkRat (190863) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 21, 149, 2, 8, 17, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (122057) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [164, 143, 40, 19, 25, 31, 64], ⟨areaIndex (1, 3, 6), true, ((mkRat (126343) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [134, 41, 158, 146, 19, 39, 63], ⟨areaIndex (1, 3, 9), true, ((mkRat (162771) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [133, 45, 31, 140, 19, 39, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (35609) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [160, 157, 8, 25, 1, 40, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (141093) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 6), [134, 46, 33, 28, 18, 45, 70], ⟨areaIndex (2, 7, 9), true, ((mkRat (29317) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 156, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (379877) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [25, 2, 157], ⟨areaIndex (0, 1, 6), true, ((mkRat (77147) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [33, 159, 148], ⟨areaIndex (0, 2, 4), true, ((mkRat (447329) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [39, 8, 145], ⟨areaIndex (0, 3, 9), true, ((mkRat (89861) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [30, 18, 165], ⟨areaIndex (1, 2, 3), true, ((mkRat (312343) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [33, 18, 163], ⟨areaIndex (1, 2, 4), true, ((mkRat (376863) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [33, 35, 168], ⟨areaIndex (2, 4, 5), true, ((mkRat (327093) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [167, 169, 45], ⟨areaIndex (2, 4, 7), true, ((mkRat (382021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [49, 21, 10, 2, 170, 172], ⟨areaIndex (0, 2, 5), true, ((mkRat (194657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [49, 21, 10, 2, 171, 148], ⟨areaIndex (0, 5, 6), true, ((mkRat (24551) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [97, 25, 179, 2, 108, 158, 155], ⟨areaIndex (4, 5, 7), true, ((mkRat (39807) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [97, 25, 179, 2, 161, 140, 139], ⟨areaIndex (4, 5, 9), true, ((mkRat (143553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 4, true⟩, [52, 143, 12, 159, 1, 175, 158], ⟨areaIndex (1, 4, 6), true, ((mkRat (23913) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 4, 5, false⟩, [52, 143, 12, 159, 10, 176, 180], ⟨areaIndex (4, 5, 6), true, ((mkRat (7081) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [53, 40, 179, 77, 161, 39, 181], ⟨areaIndex (4, 6, 9), true, ((mkRat (24569) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [54, 42, 15, 173, 1, 160, 23], ⟨areaIndex (1, 4, 9), true, ((mkRat (319) 2500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 2, false⟩, [58, 33, 182, 18, 170, 172], ⟨areaIndex (0, 2, 6), true, ((mkRat (70917) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [58, 33, 182, 18, 59, 158], ⟨areaIndex (1, 6, 7), false, ((mkRat (597783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [58, 33, 182, 18, 19, 177], ⟨areaIndex (2, 6, 7), true, ((mkRat (11531) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [62, 41, 28, 166, 23, 154, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (119683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 0, 4, false⟩, [187, 46, 28, 147, 1, 99, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (635251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [187, 46, 28, 147, 174, 30, 31], ⟨areaIndex (2, 3, 9), true, ((mkRat (31781) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [66, 45, 41, 39, 165, 182, 153], ⟨areaIndex (1, 6, 9), true, ((mkRat (44711) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (844727147) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (122051162319) 250000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [171, 49], ⟨areaIndex (0, 4, 6), true, ((mkRat (53521) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (129825998581) 200000000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (532010547773) 1000000000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [174, 58], ⟨areaIndex (2, 3, 4), true, ((mkRat (36213) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 178, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (380657) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [25, 2, 179], ⟨areaIndex (0, 1, 6), true, ((mkRat (61751) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [33, 186, 193], ⟨areaIndex (0, 2, 4), true, ((mkRat (224459) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [33, 18, 182], ⟨areaIndex (1, 2, 4), true, ((mkRat (47163) 125000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [28, 192, 46], ⟨areaIndex (1, 6, 7), true, ((mkRat (91211) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 5) 6), [33, 35, 183], ⟨areaIndex (2, 4, 5), true, ((mkRat (16381) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 42, 189], ⟨areaIndex (3, 4, 8), true, ((mkRat (305683) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [45, 184, 46], ⟨areaIndex (4, 6, 7), true, ((mkRat (61769) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [197, 2, 10, 195, 49], ⟨areaIndex (0, 2, 5), true, ((mkRat (39043) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [10, 196, 193, 2, 49], ⟨areaIndex (0, 5, 6), true, ((mkRat (61517) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [198, 162, 19, 23, 60], ⟨areaIndex (1, 4, 7), true, ((mkRat (122167) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 6⟩), [33, 195, 18, 197, 58], ⟨areaIndex (0, 2, 6), true, ((mkRat (889) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [201, 1, 23, 8, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (15953) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [39, 1, 185, 8, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (66271) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [44, 3, 205, 13, 55], ⟨areaIndex (1, 7, 8), true, ((mkRat (114273) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 21, 194, 2, 8, 17, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (122087) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [210, 188, 40, 19, 25, 31, 64], ⟨areaIndex (1, 3, 6), true, ((mkRat (31607) 250000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [198, 41, 205, 191, 19, 39, 63], ⟨areaIndex (1, 3, 9), true, ((mkRat (163103) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [174, 45, 31, 185, 19, 39, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (28503) 200000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 6), [198, 46, 33, 28, 18, 45, 70], ⟨areaIndex (2, 7, 9), true, ((mkRat (146991) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 203, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (76243) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [25, 2, 204], ⟨areaIndex (0, 1, 6), true, ((mkRat (154517) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [33, 206, 193], ⟨areaIndex (0, 2, 4), true, ((mkRat (112331) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [39, 8, 190], ⟨areaIndex (0, 3, 9), true, ((mkRat (179817) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [30, 18, 211], ⟨areaIndex (1, 2, 3), true, ((mkRat (78107) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [213, 214, 45], ⟨areaIndex (2, 4, 7), true, ((mkRat (191253) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [49, 21, 10, 2, 215, 217], ⟨areaIndex (0, 2, 5), true, ((mkRat (97721) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [49, 21, 10, 2, 216, 193], ⟨areaIndex (0, 5, 6), true, ((mkRat (123099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [97, 25, 222, 2, 108, 205, 202], ⟨areaIndex (4, 5, 7), true, ((mkRat (199527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [97, 25, 222, 2, 208, 185, 184], ⟨areaIndex (4, 5, 9), true, ((mkRat (14389) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 4, true⟩, [52, 188, 12, 206, 1, 198, 205], ⟨areaIndex (1, 4, 6), true, ((mkRat (191841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 4, 5, false⟩, [52, 188, 12, 206, 10, 200, 223], ⟨areaIndex (4, 5, 6), true, ((mkRat (70957) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [53, 40, 222, 77, 208, 39, 224], ⟨areaIndex (4, 6, 9), true, ((mkRat (7683) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [54, 42, 15, 218, 1, 207, 23], ⟨areaIndex (1, 4, 9), true, ((mkRat (25523) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 2, false⟩, [58, 33, 225, 18, 215, 217], ⟨areaIndex (0, 2, 6), true, ((mkRat (28481) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [58, 33, 225, 18, 59, 205], ⟨areaIndex (1, 6, 7), false, ((mkRat (597679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [58, 33, 225, 18, 19, 220], ⟨areaIndex (2, 6, 7), true, ((mkRat (184579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [62, 41, 28, 212, 23, 201, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (11973) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 0, 4, false⟩, [230, 46, 28, 192, 1, 99, 55], ⟨areaIndex (0, 4, 9), false, ((mkRat (635211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [66, 45, 41, 39, 211, 225, 199], ⟨areaIndex (1, 6, 9), true, ((mkRat (17939) 100000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (844727147) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (122051162319) 250000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [216, 49], ⟨areaIndex (0, 4, 6), true, ((mkRat (107197) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 221, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (190721) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [25, 2, 222], ⟨areaIndex (0, 1, 6), true, ((mkRat (309099) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [33, 229, 235], ⟨areaIndex (0, 2, 4), true, ((mkRat (449799) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [33, 18, 225], ⟨areaIndex (1, 2, 4), true, ((mkRat (377841) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [28, 234, 46], ⟨areaIndex (1, 6, 7), true, ((mkRat (36539) 100000))⟩⟩,
    ⟨.relation (.fan (2, 4, 5) 6), [33, 35, 226], ⟨areaIndex (2, 4, 5), true, ((mkRat (163957) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [39, 42, 232], ⟨areaIndex (3, 4, 8), true, ((mkRat (30573) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [45, 227, 46], ⟨areaIndex (4, 6, 7), true, ((mkRat (4827) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [238, 2, 10, 236, 49], ⟨areaIndex (0, 2, 5), true, ((mkRat (195607) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [10, 237, 235, 2, 49], ⟨areaIndex (0, 5, 6), true, ((mkRat (30797) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [239, 209, 19, 23, 60], ⟨areaIndex (1, 4, 7), true, ((mkRat (1529) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 6⟩), [33, 236, 18, 238, 58], ⟨areaIndex (0, 2, 6), true, ((mkRat (71263) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 5, 7⟩), [31, 241, 29, 220, 64], ⟨areaIndex (2, 3, 4), true, ((mkRat (45311) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [242, 1, 23, 8, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (63817) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [39, 1, 228, 8, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (265109) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [44, 3, 246, 13, 55], ⟨areaIndex (1, 7, 8), true, ((mkRat (114323) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 21, 248, 2, 8, 17, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (61053) 500000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [252, 231, 40, 19, 25, 31, 64], ⟨areaIndex (1, 3, 6), true, ((mkRat (63223) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [219, 45, 31, 228, 19, 39, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (142527) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 6), [239, 46, 33, 28, 18, 45, 70], ⟨areaIndex (2, 7, 9), true, ((mkRat (147131) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 244, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (381607) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [25, 2, 245], ⟨areaIndex (0, 1, 6), true, ((mkRat (77297) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [33, 247, 235], ⟨areaIndex (0, 2, 4), true, ((mkRat (1406) 3125))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [39, 8, 233], ⟨areaIndex (0, 3, 9), true, ((mkRat (179837) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [30, 18, 253], ⟨areaIndex (1, 2, 3), true, ((mkRat (156223) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [254, 255, 45], ⟨areaIndex (2, 4, 7), true, ((mkRat (191329) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [49, 21, 10, 2, 256, 258], ⟨areaIndex (0, 2, 5), true, ((mkRat (97837) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [49, 21, 10, 2, 257, 235], ⟨areaIndex (0, 5, 6), true, ((mkRat (123209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 7, true⟩, [97, 25, 263, 2, 108, 246, 243], ⟨areaIndex (4, 5, 7), true, ((mkRat (6239) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [97, 25, 263, 2, 250, 228, 227], ⟨areaIndex (4, 5, 9), true, ((mkRat (143953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 4, true⟩, [52, 231, 12, 247, 1, 239, 246], ⟨areaIndex (1, 4, 6), true, ((mkRat (192021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 4, 5, false⟩, [52, 231, 12, 247, 10, 241, 264], ⟨areaIndex (4, 5, 6), true, ((mkRat (71007) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [53, 40, 263, 77, 250, 39, 265], ⟨areaIndex (4, 6, 9), true, ((mkRat (61471) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [54, 42, 15, 259, 1, 249, 23], ⟨areaIndex (1, 4, 9), true, ((mkRat (127617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 2, false⟩, [58, 33, 266, 18, 256, 258], ⟨areaIndex (0, 2, 6), true, ((mkRat (5703) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [58, 33, 266, 18, 19, 261], ⟨areaIndex (2, 6, 7), true, ((mkRat (36921) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [66, 45, 41, 39, 253, 266, 240], ⟨areaIndex (1, 6, 9), true, ((mkRat (22441) 125000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (844727147) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (122051162319) 250000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [257, 49], ⟨areaIndex (0, 4, 6), true, ((mkRat (429) 2000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 262, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (190837) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [25, 2, 263], ⟨areaIndex (0, 1, 6), true, ((mkRat (309209) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [33, 270, 273], ⟨areaIndex (0, 2, 4), true, ((mkRat (18003) 40000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [33, 18, 266], ⟨areaIndex (1, 2, 4), true, ((mkRat (378021) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 5) 6), [33, 35, 267], ⟨areaIndex (2, 4, 5), true, ((mkRat (164007) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [276, 2, 10, 274, 49], ⟨areaIndex (0, 2, 5), true, ((mkRat (97863) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [10, 275, 273, 2, 49], ⟨areaIndex (0, 5, 6), true, ((mkRat (123239) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [277, 251, 19, 23, 60], ⟨areaIndex (1, 4, 7), true, ((mkRat (24473) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 6⟩), [33, 274, 18, 276, 58], ⟨areaIndex (0, 2, 6), true, ((mkRat (142613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 5, 7⟩), [31, 278, 29, 261, 64], ⟨areaIndex (2, 3, 4), true, ((mkRat (181313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [39, 1, 269, 8, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (265113) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [44, 3, 281, 13, 55], ⟨areaIndex (1, 7, 8), true, ((mkRat (114337) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 21, 283, 2, 8, 17, 51], ⟨areaIndex (1, 3, 5), true, ((mkRat (122113) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [286, 271, 40, 19, 25, 31, 64], ⟨areaIndex (1, 3, 6), true, ((mkRat (31613) 250000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [260, 45, 31, 269, 19, 39, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (14253) 100000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 6), [277, 46, 33, 28, 18, 45, 70], ⟨areaIndex (2, 7, 9), true, ((mkRat (73589) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 279, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (190863) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [25, 2, 280], ⟨areaIndex (0, 1, 6), true, ((mkRat (309239) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [33, 282, 273], ⟨areaIndex (0, 2, 4), true, ((mkRat (450113) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [30, 18, 287], ⟨areaIndex (1, 2, 3), true, ((mkRat (78113) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [288, 289, 45], ⟨areaIndex (2, 4, 7), true, ((mkRat (95677) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [49, 21, 10, 2, 290, 292], ⟨areaIndex (0, 2, 5), true, ((mkRat (48937) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [49, 21, 10, 2, 291, 273], ⟨areaIndex (0, 5, 6), true, ((mkRat (61623) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [97, 25, 296, 2, 284, 269, 268], ⟨areaIndex (4, 5, 9), true, ((mkRat (35991) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 4, true⟩, [52, 271, 12, 282, 1, 277, 281], ⟨areaIndex (1, 4, 6), true, ((mkRat (192077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [53, 40, 296, 77, 284, 39, 297], ⟨areaIndex (4, 6, 9), true, ((mkRat (24589) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 2, false⟩, [58, 33, 298, 18, 290, 292], ⟨areaIndex (0, 2, 6), true, ((mkRat (35657) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [58, 33, 298, 18, 59, 281], ⟨areaIndex (1, 6, 7), false, ((mkRat (119529) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [58, 33, 298, 18, 19, 294], ⟨areaIndex (2, 6, 7), true, ((mkRat (92307) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [301, 46, 28, 272, 293, 30, 31], ⟨areaIndex (2, 3, 9), true, ((mkRat (127149) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (844727147) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (122051162319) 250000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [291, 49], ⟨areaIndex (0, 4, 6), true, ((mkRat (26817) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 295, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (95437) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [25, 2, 296], ⟨areaIndex (0, 1, 6), true, ((mkRat (154623) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [33, 300, 304], ⟨areaIndex (0, 2, 4), true, ((mkRat (112541) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [33, 18, 298], ⟨areaIndex (1, 2, 4), true, ((mkRat (378077) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [45, 299, 46], ⟨areaIndex (4, 6, 7), true, ((mkRat (61789) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [307, 2, 10, 305, 49], ⟨areaIndex (0, 2, 5), true, ((mkRat (39153) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [10, 306, 304, 2, 49], ⟨areaIndex (0, 5, 6), true, ((mkRat (15407) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [308, 285, 19, 23, 60], ⟨areaIndex (1, 4, 7), true, ((mkRat (61189) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 6⟩), [33, 305, 18, 307, 58], ⟨areaIndex (0, 2, 6), true, ((mkRat (142641) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [44, 3, 312, 13, 55], ⟨areaIndex (1, 7, 8), true, ((mkRat (57171) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [293, 45, 31, 269, 19, 39, 62], ⟨areaIndex (2, 4, 9), true, ((mkRat (142531) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 6), [308, 46, 33, 28, 18, 45, 70], ⟨areaIndex (2, 7, 9), true, ((mkRat (147193) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 310, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (76353) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [25, 2, 311], ⟨areaIndex (0, 1, 6), true, ((mkRat (38657) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [33, 313, 304], ⟨areaIndex (0, 2, 4), true, ((mkRat (450177) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [315, 316, 45], ⟨areaIndex (2, 4, 7), true, ((mkRat (95681) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [49, 21, 10, 2, 317, 319], ⟨areaIndex (0, 2, 5), true, ((mkRat (48943) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [49, 21, 10, 2, 318, 304], ⟨areaIndex (0, 5, 6), true, ((mkRat (61629) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 4, true⟩, [52, 302, 12, 313, 1, 308, 312], ⟨areaIndex (1, 4, 6), true, ((mkRat (96047) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 2, false⟩, [58, 33, 323, 18, 317, 319], ⟨areaIndex (0, 2, 6), true, ((mkRat (71323) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [58, 33, 323, 18, 19, 320], ⟨areaIndex (2, 6, 7), true, ((mkRat (23077) 125000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (844727147) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (122051162319) 250000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [318, 49], ⟨areaIndex (0, 4, 6), true, ((mkRat (53637) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 321, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (95443) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [25, 2, 322], ⟨areaIndex (0, 1, 6), true, ((mkRat (154629) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [33, 324, 326], ⟨areaIndex (0, 2, 4), true, ((mkRat (225097) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [33, 18, 323], ⟨areaIndex (1, 2, 4), true, ((mkRat (189047) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 4, 5⟩), [329, 2, 10, 327, 49], ⟨areaIndex (0, 2, 5), true, ((mkRat (97889) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [10, 328, 326, 2, 49], ⟨areaIndex (0, 5, 6), true, ((mkRat (123261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [330, 314, 19, 23, 60], ⟨areaIndex (1, 4, 7), true, ((mkRat (122383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 6⟩), [33, 327, 18, 329, 58], ⟨areaIndex (0, 2, 6), true, ((mkRat (2853) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [44, 3, 333, 13, 55], ⟨areaIndex (1, 7, 8), true, ((mkRat (114343) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 6), [330, 46, 33, 28, 18, 45, 70], ⟨areaIndex (2, 7, 9), true, ((mkRat (147197) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [17, 331, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (190889) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [25, 2, 332], ⟨areaIndex (0, 1, 6), true, ((mkRat (309261) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 6)), [33, 334, 326], ⟨areaIndex (0, 2, 4), true, ((mkRat (225099) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [315, 336, 45], ⟨areaIndex (2, 4, 7), true, ((mkRat (47841) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 2, false⟩, [49, 21, 10, 2, 337, 339], ⟨areaIndex (0, 2, 5), true, ((mkRat (9789) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 4, true⟩, [52, 325, 12, 334, 1, 330, 333], ⟨areaIndex (1, 4, 6), true, ((mkRat (192099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 2, false⟩, [58, 33, 342, 18, 337, 339], ⟨areaIndex (0, 2, 6), true, ((mkRat (35663) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [58, 33, 342, 18, 19, 340], ⟨areaIndex (2, 6, 7), true, ((mkRat (184617) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (844727147) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (122051162319) 250000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [338, 49], ⟨areaIndex (0, 4, 6), true, ((mkRat (214551) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [17, 341, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (19089) 50000))⟩⟩,
    ⟨.relation (.fan (0, 2, 4) 6), [33, 343, 345], ⟨areaIndex (0, 2, 4), true, ((mkRat (450203) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [33, 18, 342], ⟨areaIndex (1, 2, 4), true, ((mkRat (378099) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [348, 335, 19, 23, 60], ⟨areaIndex (1, 4, 7), true, ((mkRat (7649) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 6⟩), [33, 346, 18, 347, 58], ⟨areaIndex (0, 2, 6), true, ((mkRat (142653) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [348, 41, 349, 303, 19, 39, 63], ⟨areaIndex (1, 3, 9), true, ((mkRat (163251) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 7)), [344, 350, 12], ⟨areaIndex (0, 2, 7), true, ((mkRat (42027) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [41, 351, 28], ⟨areaIndex (1, 3, 7), true, ((mkRat (349251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 4, true⟩, [52, 344, 12, 350, 1, 348, 349], ⟨areaIndex (1, 4, 6), true, ((mkRat (192101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [58, 33, 354, 18, 353, 31, 37], ⟨areaIndex (3, 6, 7), true, ((mkRat (168829) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 352 (0, 2, 7) true, [((mkRat (-42027) 100000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 350 (0, 2, 6) true, [((mkRat (-142653) 1000000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 355 (3, 6, 7) false, [((mkRat (-168829) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 77 (0, 3, 6) true, [((mkRat (-64779) 500000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 33 (2, 4, 6) true, [((mkRat (-93) 1000), []), (1, [1]), (-1, [1, 7]), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 309 (4, 6, 7) true, [((mkRat (-61789) 200000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩],
    [⟨0, 1, true, ((mkRat (19923) 40000))⟩,
    ⟨1, 7, true, ((mkRat (637) 4000))⟩,
    ⟨2, 6, false, ((mkRat (771843) 1000000))⟩,
    ⟨3, 7, true, ((mkRat (32333) 200000))⟩,
    ⟨4, 6, false, ((mkRat (721853) 1000000))⟩,
    ⟨5, 7, false, ((mkRat (564949) 1000000))⟩],
    [((mkRat (705959) 1000000), 1), ((mkRat (19923) 40000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (309263) 1000000), (mkRat (721853) 1000000)), ((mkRat (32333) 200000), (mkRat (564949) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (310077) 500000), (mkRat (874319) 1000000)), ((mkRat (47399) 62500), 1), ((mkRat (544587) 1000000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (798871) 1000000))]⟩⟩

def bittt_node_rmpppppppmmpStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-102312427451) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-85991200557) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-228867588703) 1000000000000)),
    .box (0, 5, 7) false ((mkRat (-100444388731) 500000000000)),
    .box (0, 5, 8) false ((mkRat (-41330329203) 500000000000)),
    .box (0, 5, 9) false ((mkRat (-3566947077) 40000000000)),
    .box (1, 2, 9) true ((mkRat (-21674488919) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (23233117659) 500000000000)),
    .box (1, 6, 7) true ((mkRat (42247141761) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-47693691703) 500000000000)),
    .box (1, 8, 9) false ((mkRat (40613436811) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-4853780397) 40000000000)),
    .box (2, 5, 7) false ((mkRat (-265186571703) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-276527249409) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-17233966153) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-27766295911) 125000000000)),
    .box (3, 5, 8) false ((mkRat (-3238142439) 15625000000)),
    .box (3, 6, 8) false ((mkRat (-3453503387) 500000000000)),
    .box (4, 5, 6) true ((mkRat (-7084729833) 200000000000)),
    .box (4, 5, 7) true ((mkRat (-15595403609) 125000000000)),
    .box (4, 5, 9) true ((mkRat (-72561745091) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-497255017) 250000000000)),
    .box (5, 6, 7) true ((mkRat (81182984391) 1000000000000)),
    .box (5, 6, 8) true ((mkRat (6787258487) 200000000000)),
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(4, 6, 7), [], 2, ((2, 6, 7), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨5, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (705959) 1000000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 9) false, ((mkRat (384456093933) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (19923) 40000))),
    (.floor (0, 2, 5) true, ((mkRat (9376540797) 40000000000))),
    (.floor (0, 3, 4) true, ((mkRat (901885514973) 1000000000000))),
    (.floor (0, 3, 5) true, ((mkRat (52337601589) 125000000000))),
    (.floor (0, 4, 7) false, ((mkRat (468451471091) 1000000000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 2, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.floor (1, 4, 6) false, ((mkRat (121379229) 1000000000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (2, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (895777) 1000000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (395207) 1000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (222386493797) 1000000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (895777) 1000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (755844987499) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (37751287) 50000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (23390390293) 25000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (431535911) 500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (82841233) 125000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (25023103903) 40000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (54239510337) 100000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (36887768401) 40000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (440314265889) 500000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (532010547773) 1000000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (739967) 1000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (27471105481) 40000000000))),
    (.cap (2, 5, 7) false .box, ((mkRat (378535072181) 500000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (590985696533) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (533516207) 1000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [16, 7, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (420413) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [53, 43, 13], ⟨areaIndex (0, 4, 9), false, ((mkRat (42317) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [32, 17, 21], ⟨areaIndex (1, 2, 4), true, ((mkRat (307379) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [56, 32, 17], ⟨areaIndex (1, 4, 6), false, ((mkRat (89099) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [67, 26, 18, 22, 58], ⟨areaIndex (1, 4, 7), true, ((mkRat (13219) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 6⟩), [32, 65, 17, 6, 56], ⟨areaIndex (0, 2, 6), true, ((mkRat (31497) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [33, 17, 32, 18, 56], ⟨areaIndex (2, 6, 7), true, ((mkRat (10427) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 5⟩), [28, 8, 63, 48, 51], ⟨areaIndex (2, 3, 4), true, ((mkRat (79599) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [36, 1, 22, 8, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (48803) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [42, 3, 69, 12, 53], ⟨areaIndex (1, 7, 8), true, ((mkRat (108967) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 3, 8⟩), [30, 74, 39, 18, 60], ⟨areaIndex (2, 7, 8), true, ((mkRat (100917) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 4, 8⟩), [75, 69, 42, 18, 61], ⟨areaIndex (1, 7, 8), true, ((mkRat (109517) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [32, 0, 17, 8, 68, 48, 56], ⟨areaIndex (0, 3, 6), true, ((mkRat (64779) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [67, 11, 32, 3, 17, 10, 50], ⟨areaIndex (1, 4, 6), true, ((mkRat (180849) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 6 9), [17, 13, 35, 3, 19, 11, 50], ⟨areaIndex (1, 6, 9), true, ((mkRat (131161) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [9, 17, 38, 65, 77, 16, 55], ⟨areaIndex (0, 5, 6), true, ((mkRat (28801) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 20, 72, 2, 8, 16, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (119817) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [81, 71, 38, 18, 24, 30, 62], ⟨areaIndex (1, 3, 6), true, ((mkRat (3077) 25000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [67, 40, 69, 31, 18, 37, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (74961) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [15, 43, 30, 23, 18, 37, 60], ⟨areaIndex (2, 4, 9), true, ((mkRat (16747) 125000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 6), [67, 44, 32, 27, 17, 43, 68], ⟨areaIndex (2, 7, 9), true, ((mkRat (25749) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [24, 2, 80], ⟨areaIndex (0, 1, 6), true, ((mkRat (66001) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [37, 8, 66], ⟨areaIndex (0, 3, 9), true, ((mkRat (317813) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [29, 17, 82], ⟨areaIndex (1, 2, 3), true, ((mkRat (7727) 25000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [32, 17, 78], ⟨areaIndex (1, 2, 4), true, ((mkRat (366849) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [27, 79, 44], ⟨areaIndex (1, 6, 7), true, ((mkRat (317161) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [84, 85, 43], ⟨areaIndex (2, 4, 7), true, ((mkRat (355721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [51, 38, 80, 77, 4, 83, 25], ⟨areaIndex (1, 6, 9), true, ((mkRat (34939) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [52, 41, 14, 87, 1, 73, 22], ⟨areaIndex (1, 4, 9), true, ((mkRat (126499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 1, false⟩, [56, 32, 78, 17, 45, 47], ⟨areaIndex (0, 1, 6), false, ((mkRat (656357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 4, false⟩, [56, 32, 78, 17, 1, 49], ⟨areaIndex (0, 4, 6), false, ((mkRat (540757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [56, 32, 78, 17, 57, 69], ⟨areaIndex (1, 6, 7), false, ((mkRat (29391) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [56, 32, 78, 17, 18, 91], ⟨areaIndex (2, 6, 7), true, ((mkRat (89993) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [60, 40, 27, 83, 22, 36, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (14547) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 0, 4, false⟩, [96, 44, 27, 92, 1, 95, 53], ⟨areaIndex (0, 4, 9), false, ((mkRat (631389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [96, 44, 27, 92, 88, 29, 30], ⟨areaIndex (2, 3, 9), true, ((mkRat (63593) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 7, false⟩, [96, 44, 27, 92, 18, 97], ⟨areaIndex (2, 7, 9), true, ((mkRat (69137) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [64, 43, 40, 37, 82, 78, 90], ⟨areaIndex (1, 6, 9), true, ((mkRat (166981) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 7, 8, 4, 1), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 7, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 7, 8) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 7) false [5, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (0, 4, 7) false .box), ((mkRat (431535911) 500000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 7) false .box), ((mkRat (379080456639) 1000000000000))⟩⟩) ⟨areaIndex (0, 1, 7), areaIndex (0, 1, 4), areaIndex (0, 4, 7), (mkRat (20164) 15625)⟩, [3, 47], ⟨areaIndex (0, 4, 7), true, ((mkRat (240733) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (22252511143) 40000000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (532010547773) 1000000000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [88, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (179173) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [27, 102, 44], ⟨areaIndex (1, 6, 7), true, ((mkRat (352981) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [84, 101, 43], ⟨areaIndex (2, 4, 7), true, ((mkRat (1461) 4000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 41, 98], ⟨areaIndex (3, 4, 8), true, ((mkRat (37797) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [89, 76, 18, 22, 58], ⟨areaIndex (1, 4, 7), true, ((mkRat (118913) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [106, 17, 32, 18, 56], ⟨areaIndex (2, 6, 7), true, ((mkRat (9081) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [107, 1, 22, 8, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (7933) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [37, 1, 93, 8, 59], ⟨areaIndex (0, 4, 9), true, ((mkRat (263217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [42, 3, 108, 12, 53], ⟨areaIndex (1, 7, 8), true, ((mkRat (56611) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [89, 11, 32, 3, 17, 103, 50], ⟨areaIndex (1, 4, 6), true, ((mkRat (23721) 125000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 20, 104, 2, 8, 16, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (121891) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [114, 109, 38, 18, 24, 30, 62], ⟨areaIndex (1, 3, 6), true, ((mkRat (62959) 500000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [89, 40, 108, 100, 18, 37, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (41419) 250000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [88, 43, 30, 93, 18, 37, 60], ⟨areaIndex (2, 4, 9), true, ((mkRat (70983) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 6), [89, 44, 32, 27, 17, 43, 68], ⟨areaIndex (2, 7, 9), true, ((mkRat (144263) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [37, 8, 99], ⟨areaIndex (0, 3, 9), true, ((mkRat (45437) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [29, 17, 115], ⟨areaIndex (1, 2, 3), true, ((mkRat (155959) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [32, 17, 113], ⟨areaIndex (1, 2, 4), true, ((mkRat (46971) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [117, 118, 43], ⟨areaIndex (2, 4, 7), true, ((mkRat (379229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [45, 16, 7, 2, 111, 93, 117], ⟨areaIndex (4, 5, 9), true, ((mkRat (71149) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [51, 38, 80, 77, 111, 37, 123], ⟨areaIndex (4, 6, 9), true, ((mkRat (4897) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [52, 41, 14, 119, 1, 110, 22], ⟨areaIndex (1, 4, 9), true, ((mkRat (127477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [56, 32, 113, 17, 57, 108], ⟨areaIndex (1, 6, 7), false, ((mkRat (146391) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [56, 32, 113, 17, 18, 122], ⟨areaIndex (2, 6, 7), true, ((mkRat (184017) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [60, 40, 27, 116, 22, 107, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (59657) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 0, 4, false⟩, [126, 44, 27, 102, 1, 95, 53], ⟨areaIndex (0, 4, 9), false, ((mkRat (630497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [126, 44, 27, 102, 120, 29, 30], ⟨areaIndex (2, 3, 9), true, ((mkRat (15971) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [64, 43, 40, 37, 115, 113, 105], ⟨areaIndex (1, 6, 9), true, ((mkRat (44157) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(2, 3, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (22252511143) 40000000000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (532010547773) 1000000000000))⟩⟩) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 4), areaIndex (2, 3, 4), (mkRat (20164) 15625)⟩, [120, 56], ⟨areaIndex (2, 3, 4), true, ((mkRat (90409) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [27, 131, 44], ⟨areaIndex (1, 6, 7), true, ((mkRat (90657) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 41, 128], ⟨areaIndex (3, 4, 8), true, ((mkRat (152657) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [121, 112, 18, 22, 58], ⟨areaIndex (1, 4, 7), true, ((mkRat (121603) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [134, 1, 22, 8, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (255093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [37, 1, 125, 8, 59], ⟨areaIndex (0, 4, 9), true, ((mkRat (2119) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [42, 3, 135, 12, 53], ⟨areaIndex (1, 7, 8), true, ((mkRat (114091) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [121, 11, 32, 3, 17, 103, 50], ⟨areaIndex (1, 4, 6), true, ((mkRat (38173) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 20, 132, 2, 8, 16, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (61031) 500000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [140, 127, 38, 18, 24, 30, 62], ⟨areaIndex (1, 3, 6), true, ((mkRat (25269) 200000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [121, 40, 135, 130, 18, 37, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (33497) 200000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [120, 43, 30, 125, 18, 37, 60], ⟨areaIndex (2, 4, 9), true, ((mkRat (71223) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [136, 80, 8, 24, 1, 38, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (146557) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 6), [121, 44, 32, 27, 17, 43, 68], ⟨areaIndex (2, 7, 9), true, ((mkRat (14659) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [37, 8, 129], ⟨areaIndex (0, 3, 9), true, ((mkRat (91097) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [29, 17, 141], ⟨areaIndex (1, 2, 3), true, ((mkRat (62469) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [32, 17, 139], ⟨areaIndex (1, 2, 4), true, ((mkRat (75373) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [32, 34, 144], ⟨areaIndex (2, 4, 5), true, ((mkRat (332557) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [143, 145, 43], ⟨areaIndex (2, 4, 7), true, ((mkRat (95509) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [94, 24, 80, 2, 137, 125, 124], ⟨areaIndex (4, 5, 9), true, ((mkRat (143717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 4, true⟩, [50, 127, 11, 70, 1, 148, 135], ⟨areaIndex (1, 4, 6), true, ((mkRat (19133) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [51, 38, 80, 77, 137, 37, 151], ⟨areaIndex (4, 6, 9), true, ((mkRat (122873) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [52, 41, 14, 146, 1, 136, 22], ⟨areaIndex (1, 4, 9), true, ((mkRat (319) 2500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [56, 32, 152, 17, 57, 135], ⟨areaIndex (1, 6, 7), false, ((mkRat (292551) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [56, 32, 152, 17, 18, 150], ⟨areaIndex (2, 6, 7), true, ((mkRat (92249) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [60, 40, 27, 142, 22, 134, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (119683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 0, 4, false⟩, [155, 44, 27, 131, 1, 95, 53], ⟨areaIndex (0, 4, 9), false, ((mkRat (630313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [155, 44, 27, 131, 147, 29, 30], ⟨areaIndex (2, 3, 9), true, ((mkRat (15983) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [64, 43, 40, 37, 141, 152, 133], ⟨areaIndex (1, 6, 9), true, ((mkRat (8943) 50000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [32, 17, 152], ⟨areaIndex (1, 2, 4), true, ((mkRat (37733) 100000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [27, 160, 44], ⟨areaIndex (1, 6, 7), true, ((mkRat (18243) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 41, 157], ⟨areaIndex (3, 4, 8), true, ((mkRat (305683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [161, 138, 18, 22, 58], ⟨areaIndex (1, 4, 7), true, ((mkRat (1909) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 5, 7⟩), [30, 149, 28, 150, 62], ⟨areaIndex (2, 3, 4), true, ((mkRat (90821) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [163, 1, 22, 8, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (15953) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [37, 1, 154, 8, 59], ⟨areaIndex (0, 4, 9), true, ((mkRat (66271) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [42, 3, 164, 12, 53], ⟨areaIndex (1, 7, 8), true, ((mkRat (28569) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 20, 165, 2, 8, 16, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (122147) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [169, 156, 38, 18, 24, 30, 62], ⟨areaIndex (1, 3, 6), true, ((mkRat (126443) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 7), [161, 40, 164, 159, 18, 37, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (8391) 50000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [147, 43, 30, 154, 18, 37, 60], ⟨areaIndex (2, 4, 9), true, ((mkRat (28503) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [166, 80, 8, 24, 1, 38, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (146579) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 6), [161, 44, 32, 27, 17, 43, 68], ⟨areaIndex (2, 7, 9), true, ((mkRat (73499) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [37, 8, 158], ⟨areaIndex (0, 3, 9), true, ((mkRat (91143) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [29, 17, 170], ⟨areaIndex (1, 2, 3), true, ((mkRat (312443) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [32, 34, 173], ⟨areaIndex (2, 4, 5), true, ((mkRat (332579) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [172, 174, 43], ⟨areaIndex (2, 4, 7), true, ((mkRat (382513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [94, 24, 80, 2, 167, 154, 153], ⟨areaIndex (4, 5, 9), true, ((mkRat (7203) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 4, true⟩, [50, 156, 11, 70, 1, 161, 164], ⟨areaIndex (1, 4, 6), true, ((mkRat (3837) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [51, 38, 80, 77, 167, 37, 179], ⟨areaIndex (4, 6, 9), true, ((mkRat (122957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [52, 41, 14, 175, 1, 166, 22], ⟨areaIndex (1, 4, 9), true, ((mkRat (25523) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [56, 32, 180, 17, 57, 164], ⟨areaIndex (1, 6, 7), false, ((mkRat (146251) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [56, 32, 180, 17, 18, 178], ⟨areaIndex (2, 6, 7), true, ((mkRat (9229) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [60, 40, 27, 171, 22, 163, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (11973) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 0, 4, false⟩, [183, 44, 27, 160, 1, 95, 53], ⟨areaIndex (0, 4, 9), false, ((mkRat (315137) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [64, 43, 40, 37, 170, 180, 162], ⟨areaIndex (1, 6, 9), true, ((mkRat (44851) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [32, 17, 180], ⟨areaIndex (1, 2, 4), true, ((mkRat (7557) 20000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [27, 187, 44], ⟨areaIndex (1, 6, 7), true, ((mkRat (91351) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 41, 185], ⟨areaIndex (3, 4, 8), true, ((mkRat (30573) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [188, 168, 18, 22, 58], ⟨areaIndex (1, 4, 7), true, ((mkRat (122323) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 5, 7⟩), [30, 177, 28, 178, 62], ⟨areaIndex (2, 3, 4), true, ((mkRat (9091) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [190, 1, 22, 8, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (63817) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [37, 1, 182, 8, 59], ⟨areaIndex (0, 4, 9), true, ((mkRat (265109) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [42, 3, 191, 12, 53], ⟨areaIndex (1, 7, 8), true, ((mkRat (28581) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 20, 192, 2, 8, 16, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (61083) 500000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [196, 184, 38, 18, 24, 30, 62], ⟨areaIndex (1, 3, 6), true, ((mkRat (126461) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [176, 43, 30, 182, 18, 37, 60], ⟨areaIndex (2, 4, 9), true, ((mkRat (142529) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [193, 80, 8, 24, 1, 38, 46], ⟨areaIndex (4, 5, 6), true, ((mkRat (73291) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 6), [188, 44, 32, 27, 17, 43, 68], ⟨areaIndex (2, 7, 9), true, ((mkRat (73567) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [37, 8, 186], ⟨areaIndex (0, 3, 9), true, ((mkRat (364611) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [29, 17, 197], ⟨areaIndex (1, 2, 3), true, ((mkRat (312461) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [32, 34, 199], ⟨areaIndex (2, 4, 5), true, ((mkRat (166291) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [198, 200, 43], ⟨areaIndex (2, 4, 7), true, ((mkRat (382663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [94, 24, 80, 2, 194, 182, 181], ⟨areaIndex (4, 5, 9), true, ((mkRat (3603) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 4, true⟩, [50, 184, 11, 70, 1, 188, 191], ⟨areaIndex (1, 4, 6), true, ((mkRat (24003) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [51, 38, 80, 77, 194, 37, 205], ⟨areaIndex (4, 6, 9), true, ((mkRat (122971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [52, 41, 14, 201, 1, 193, 22], ⟨areaIndex (1, 4, 9), true, ((mkRat (127617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [56, 32, 206, 17, 18, 204], ⟨areaIndex (2, 6, 7), true, ((mkRat (92303) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [64, 43, 40, 37, 197, 206, 189], ⟨areaIndex (1, 6, 9), true, ((mkRat (179541) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [32, 17, 206], ⟨areaIndex (1, 2, 4), true, ((mkRat (47253) 125000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [27, 210, 44], ⟨areaIndex (1, 6, 7), true, ((mkRat (365541) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [211, 195, 18, 22, 58], ⟨areaIndex (1, 4, 7), true, ((mkRat (61183) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 3, 4, 5, 7⟩), [30, 203, 28, 204, 62], ⟨areaIndex (2, 3, 4), true, ((mkRat (45469) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [37, 1, 208, 8, 59], ⟨areaIndex (0, 4, 9), true, ((mkRat (265113) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [42, 3, 213, 12, 53], ⟨areaIndex (1, 7, 8), true, ((mkRat (57169) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 20, 214, 2, 8, 16, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (122171) 1000000))⟩⟩,
    ⟨.relation (.six 2 7 1 3 5 6), [217, 209, 38, 18, 24, 30, 62], ⟨areaIndex (1, 3, 6), true, ((mkRat (126467) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [202, 43, 30, 208, 18, 37, 60], ⟨areaIndex (2, 4, 9), true, ((mkRat (35633) 250000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 6), [211, 44, 32, 27, 17, 43, 68], ⟨areaIndex (2, 7, 9), true, ((mkRat (147179) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [29, 17, 218], ⟨areaIndex (1, 2, 3), true, ((mkRat (312467) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [219, 220, 43], ⟨areaIndex (2, 4, 7), true, ((mkRat (382711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [94, 24, 80, 2, 215, 208, 207], ⟨areaIndex (4, 5, 9), true, ((mkRat (14413) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 4, true⟩, [50, 209, 11, 70, 1, 211, 213], ⟨areaIndex (1, 4, 6), true, ((mkRat (96039) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [51, 38, 80, 77, 215, 37, 223], ⟨areaIndex (4, 6, 9), true, ((mkRat (122973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [56, 32, 224, 17, 18, 222], ⟨areaIndex (2, 6, 7), true, ((mkRat (92307) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [64, 43, 40, 37, 218, 224, 212], ⟨areaIndex (1, 6, 9), true, ((mkRat (89789) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [32, 17, 224], ⟨areaIndex (1, 2, 4), true, ((mkRat (189039) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [43, 225, 44], ⟨areaIndex (4, 6, 7), true, ((mkRat (308973) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [228, 216, 18, 22, 58], ⟨areaIndex (1, 4, 7), true, ((mkRat (122379) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [42, 3, 230, 12, 53], ⟨areaIndex (1, 7, 8), true, ((mkRat (57171) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [221, 43, 30, 208, 18, 37, 60], ⟨areaIndex (2, 4, 9), true, ((mkRat (142533) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 6), [228, 44, 32, 27, 17, 43, 68], ⟨areaIndex (2, 7, 9), true, ((mkRat (147193) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [232, 233, 43], ⟨areaIndex (2, 4, 7), true, ((mkRat (191363) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 4, true⟩, [50, 226, 11, 70, 1, 228, 230], ⟨areaIndex (1, 4, 6), true, ((mkRat (96047) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [56, 32, 235, 17, 57, 230], ⟨areaIndex (1, 6, 7), false, ((mkRat (584969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [56, 32, 235, 17, 18, 234], ⟨areaIndex (2, 6, 7), true, ((mkRat (184617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 0, 4, false⟩, [236, 44, 27, 227, 1, 95, 53], ⟨areaIndex (0, 4, 9), false, ((mkRat (31513) 50000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [32, 17, 235], ⟨areaIndex (1, 2, 4), true, ((mkRat (189047) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [239, 231, 18, 22, 58], ⟨areaIndex (1, 4, 7), true, ((mkRat (122383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [42, 3, 240, 12, 53], ⟨areaIndex (1, 7, 8), true, ((mkRat (114343) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [37, 8, 238], ⟨areaIndex (0, 3, 9), true, ((mkRat (2917) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 4, true⟩, [50, 237, 11, 70, 1, 239, 240], ⟨areaIndex (1, 4, 6), true, ((mkRat (1921) 10000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [32, 17, 243], ⟨areaIndex (1, 2, 4), true, ((mkRat (3781) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [244, 241, 18, 22, 58], ⟨areaIndex (1, 4, 7), true, ((mkRat (7649) 62500))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 6), [244, 44, 32, 27, 17, 43, 68], ⟨areaIndex (2, 7, 9), true, ((mkRat (147199) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [232, 246, 43], ⟨areaIndex (2, 4, 7), true, ((mkRat (95683) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 1, 4, true⟩, [50, 237, 11, 70, 1, 244, 245], ⟨areaIndex (1, 4, 6), true, ((mkRat (192101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [56, 32, 248, 17, 18, 247], ⟨areaIndex (2, 6, 7), true, ((mkRat (92309) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [249, 70, 11], ⟨areaIndex (0, 2, 7), true, ((mkRat (435103) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 250 (0, 2, 7) true, [((mkRat (-435103) 1000000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 70 (0, 2, 6) true, [((mkRat (-31497) 200000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 86 (0, 1, 6) false, [((mkRat (-66001) 200000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 32 (2, 4, 6) true, [((mkRat (-93) 1000), []), (1, [1]), (-1, [1, 7]), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 242 (0, 3, 9) true, [((mkRat (-2917) 8000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 229 (4, 6, 7) true, [((mkRat (-308973) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 41 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩],
    [⟨0, 1, true, ((mkRat (103131) 200000))⟩,
    ⟨1, 7, true, ((mkRat (2747) 15625))⟩,
    ⟨2, 6, true, ((mkRat (66001) 200000))⟩,
    ⟨3, 6, false, ((mkRat (714773) 1000000))⟩,
    ⟨4, 13, true, ((mkRat (105291) 250000))⟩,
    ⟨5, 7, false, ((mkRat (17513) 31250))⟩,
    ⟨6, 12, false, ((mkRat (425861) 500000))⟩],
    [((mkRat (705959) 1000000), 1), ((mkRat (103131) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (66001) 200000), (mkRat (714773) 1000000)), ((mkRat (2747) 15625), (mkRat (17513) 31250)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (310077) 500000), (mkRat (874319) 1000000)), ((mkRat (47399) 62500), 1), ((mkRat (544587) 1000000), (mkRat (425861) 500000)), ((mkRat (105291) 250000), (mkRat (798871) 1000000))]⟩⟩

def bittt_node_rmpppppppmmpStage0Input : Box := [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (309263) 1000000), (mkRat (54977) 62500)), ((mkRat (125107) 1000000), (mkRat (569329) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (310077) 500000), (mkRat (874319) 1000000)), ((mkRat (47399) 62500), 1), ((mkRat (544587) 1000000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (798871) 1000000))]

def bittt_node_rmpppppppmmpStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))

def bittt_node_rmpppppppmmpStage0SignData1 : List SignStep := (bittt_node_rmpppppppmmpStage0.signs.drop 0).take 8
def bittt_node_rmpppppppmmpStage0Facts1 : List SFact := bittt_node_rmpppppppmmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmpStage0Facts0
theorem bittt_node_rmpppppppmmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts0 bittt_node_rmpppppppmmpStage0SignData1 = some bittt_node_rmpppppppmmpStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppppppmmpStage0SignData2 : List SignStep := (bittt_node_rmpppppppmmpStage0.signs.drop 8).take 8
def bittt_node_rmpppppppmmpStage0Facts2 : List SFact := bittt_node_rmpppppppmmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmpStage0Facts1
theorem bittt_node_rmpppppppmmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts1 bittt_node_rmpppppppmmpStage0SignData2 = some bittt_node_rmpppppppmmpStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppppppmmpStage0SignData3 : List SignStep := (bittt_node_rmpppppppmmpStage0.signs.drop 16).take 8
def bittt_node_rmpppppppmmpStage0Facts3 : List SFact := bittt_node_rmpppppppmmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmpStage0Facts2
theorem bittt_node_rmpppppppmmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts2 bittt_node_rmpppppppmmpStage0SignData3 = some bittt_node_rmpppppppmmpStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppppppmmpStage0SignData4 : List SignStep := (bittt_node_rmpppppppmmpStage0.signs.drop 24).take 8
def bittt_node_rmpppppppmmpStage0Facts4 : List SFact := bittt_node_rmpppppppmmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmpStage0Facts3
theorem bittt_node_rmpppppppmmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts3 bittt_node_rmpppppppmmpStage0SignData4 = some bittt_node_rmpppppppmmpStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppppppmmpStage0SignData5 : List SignStep := (bittt_node_rmpppppppmmpStage0.signs.drop 32).take 8
def bittt_node_rmpppppppmmpStage0Facts5 : List SFact := bittt_node_rmpppppppmmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmpStage0Facts4
theorem bittt_node_rmpppppppmmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts4 bittt_node_rmpppppppmmpStage0SignData5 = some bittt_node_rmpppppppmmpStage0Facts5 := by
  decide +kernel

def bittt_node_rmpppppppmmpStage0SignData6 : List SignStep := (bittt_node_rmpppppppmmpStage0.signs.drop 40).take 4
def bittt_node_rmpppppppmmpStage0Facts6 : List SFact := bittt_node_rmpppppppmmpStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmpStage0Facts5
theorem bittt_node_rmpppppppmmpStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts5 bittt_node_rmpppppppmmpStage0SignData6 = some bittt_node_rmpppppppmmpStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts0 bittt_node_rmpppppppmmpStage0.signs = some bittt_node_rmpppppppmmpStage0Facts6 := by
  let chunks := bittt_node_rmpppppppmmpStage0SignData1 ++ (bittt_node_rmpppppppmmpStage0SignData2 ++ (bittt_node_rmpppppppmmpStage0SignData3 ++ (bittt_node_rmpppppppmmpStage0SignData4 ++ (bittt_node_rmpppppppmmpStage0SignData5 ++ (bittt_node_rmpppppppmmpStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmpppppppmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts0 steps = some bittt_node_rmpppppppmmpStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmpppppppmmpStage0Signs1_checked (replaySigns_compose bittt_node_rmpppppppmmpStage0Signs2_checked (replaySigns_compose bittt_node_rmpppppppmmpStage0Signs3_checked (replaySigns_compose bittt_node_rmpppppppmmpStage0Signs4_checked (replaySigns_compose bittt_node_rmpppppppmmpStage0Signs5_checked (bittt_node_rmpppppppmmpStage0Signs6_checked))))))

theorem bittt_node_rmpppppppmmpStage0Seeds0_checked :
    (listSlice bittt_node_rmpppppppmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Seeds1_checked :
    (listSlice bittt_node_rmpppppppmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Seeds2_checked :
    (listSlice bittt_node_rmpppppppmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Seeds3_checked :
    (listSlice bittt_node_rmpppppppmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Seeds4_checked :
    (listSlice bittt_node_rmpppppppmmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Seeds5_checked :
    (listSlice bittt_node_rmpppppppmmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Seeds6_checked :
    (listSlice bittt_node_rmpppppppmmpStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Seeds7_checked :
    (listSlice bittt_node_rmpppppppmmpStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Seeds8_checked :
    (listSlice bittt_node_rmpppppppmmpStage0.area.seeds (64,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Seeds_checked : bittt_node_rmpppppppmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmmpStage0Seeds0_checked, bittt_node_rmpppppppmmpStage0Seeds1_checked, bittt_node_rmpppppppmmpStage0Seeds2_checked, bittt_node_rmpppppppmmpStage0Seeds3_checked, bittt_node_rmpppppppmmpStage0Seeds4_checked, bittt_node_rmpppppppmmpStage0Seeds5_checked, bittt_node_rmpppppppmmpStage0Seeds6_checked, bittt_node_rmpppppppmmpStage0Seeds7_checked, bittt_node_rmpppppppmmpStage0Seeds8_checked]

def bittt_node_rmpppppppmmpStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (705959) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (384456093933) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (74921) 200000))⟩,
    ⟨25, true, ((mkRat (35260744519) 200000000000))⟩,
    ⟨34, true, ((mkRat (901885514973) 1000000000000))⟩,
    ⟨35, true, ((mkRat (52337601589) 125000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (468451471091) 1000000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨129, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (120157209) 1000000000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨159, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (279) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (895777) 1000000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (395207) 1000000))⟩,
    ⟨23, false, ((mkRat (222386493797) 1000000000000))⟩,
    ⟨24, false, ((mkRat (895777) 1000000))⟩,
    ⟨27, false, ((mkRat (755844987499) 1000000000000))⟩,
    ⟨35, false, ((mkRat (37751287) 50000000))⟩,
    ⟨38, false, ((mkRat (23390390293) 25000000000))⟩,
    ⟨47, false, ((mkRat (431535911) 500000000))⟩,
    ⟨48, false, ((mkRat (82841233) 125000000))⟩,
    ⟨123, false, ((mkRat (143678962381) 200000000000))⟩,
    ⟨124, false, ((mkRat (54239510337) 100000000000))⟩,
    ⟨127, false, ((mkRat (188296365827) 200000000000))⟩,
    ⟨128, false, ((mkRat (440314265889) 500000000000))⟩,
    ⟨134, false, ((mkRat (532010547773) 1000000000000))⟩,
    ⟨137, false, ((mkRat (739967) 1000000))⟩,
    ⟨247, false, ((mkRat (141213051227) 200000000000))⟩,
    ⟨257, false, ((mkRat (378535072181) 500000000000))⟩,
    ⟨345, false, ((mkRat (590985696533) 1000000000000))⟩,
    ⟨347, false, ((mkRat (533516207) 1000000000))⟩,
    ⟨12, true, ((mkRat (362303) 1000000))⟩,
    ⟨49, false, ((mkRat (42317) 62500))⟩,
    ⟨124, true, ((mkRat (306157) 1000000))⟩,
    ⟨146, false, ((mkRat (89099) 250000))⟩,
    ⟨147, true, ((mkRat (52811) 500000))⟩,
    ⟨26, true, ((mkRat (126351) 1000000))⟩,
    ⟨267, true, ((mkRat (10427) 62500))⟩,
    ⟨234, true, ((mkRat (79599) 500000))⟩,
    ⟨134, true, ((mkRat (48803) 200000))⟩,
    ⟨178, true, ((mkRat (4357) 40000))⟩,
    ⟨36, true, ((mkRat (64779) 500000))⟩,
    ⟨146, true, ((mkRat (180699) 1000000))⟩,
    ⟨169, true, ((mkRat (131161) 1000000))⟩,
    ⟨56, true, ((mkRat (117877) 1000000))⟩,
    ⟨46, true, ((mkRat (183881) 1000000))⟩,
    ⟨135, true, ((mkRat (119817) 1000000))⟩,
    ⟨136, true, ((mkRat (3077) 25000))⟩,
    ⟨139, true, ((mkRat (9103) 62500))⟩,
    ⟨249, true, ((mkRat (16747) 125000))⟩,
    ⟨279, true, ((mkRat (64213) 500000))⟩,
    ⟨16, true, ((mkRat (303877) 1000000))⟩,
    ⟨24, true, ((mkRat (12601) 31250))⟩,
    ⟨39, true, ((mkRat (317813) 1000000))⟩,
    ⟨123, true, ((mkRat (7727) 25000))⟩,
    ⟨124, true, ((mkRat (366699) 1000000))⟩,
    ⟨167, true, ((mkRat (317161) 1000000))⟩,
    ⟨247, true, ((mkRat (177701) 500000))⟩,
    ⟨25, true, ((mkRat (36029) 200000))⟩,
    ⟨169, true, ((mkRat (137119) 1000000))⟩,
    ⟨149, true, ((mkRat (126499) 1000000))⟩,
    ⟨16, false, ((mkRat (656357) 1000000))⟩,
    ⟨26, true, ((mkRat (131259) 1000000))⟩,
    ⟨46, false, ((mkRat (540757) 1000000))⟩,
    ⟨167, false, ((mkRat (150129) 250000))⟩,
    ⟨267, true, ((mkRat (44983) 250000))⟩,
    ⟨489, true, ((mkRat (14547) 125000))⟩,
    ⟨49, false, ((mkRat (636287) 1000000))⟩,
    ⟨239, true, ((mkRat (126463) 1000000))⟩,
    ⟨279, true, ((mkRat (135343) 1000000))⟩,
    ⟨169, true, ((mkRat (33391) 200000))⟩,
    ⟨46, true, ((mkRat (3294) 15625))⟩,
    ⟨47, true, ((mkRat (240733) 500000))⟩,
    ⟨234, true, ((mkRat (179173) 1000000))⟩,
    ⟨12, true, ((mkRat (73229) 200000))⟩,
    ⟨24, true, ((mkRat (17403) 40000))⟩,
    ⟨167, true, ((mkRat (70591) 200000))⟩,
    ⟨247, true, ((mkRat (362319) 1000000))⟩,
    ⟨348, true, ((mkRat (37797) 125000))⟩,
    ⟨25, true, ((mkRat (94271) 500000))⟩,
    ⟨56, true, ((mkRat (121117) 1000000))⟩,
    ⟨147, true, ((mkRat (118647) 1000000))⟩,
    ⟨26, true, ((mkRat (68689) 500000))⟩,
    ⟨267, true, ((mkRat (90559) 500000))⟩,
    ⟨134, true, ((mkRat (7933) 31250))⟩,
    ⟨49, true, ((mkRat (263217) 1000000))⟩,
    ⟨178, true, ((mkRat (7071) 62500))⟩,
    ⟨146, true, ((mkRat (189749) 1000000))⟩,
    ⟨135, true, ((mkRat (121891) 1000000))⟩,
    ⟨136, true, ((mkRat (125837) 1000000))⟩,
    ⟨139, true, ((mkRat (160961) 1000000))⟩,
    ⟨249, true, ((mkRat (70983) 500000))⟩,
    ⟨279, true, ((mkRat (4507) 31250))⟩,
    ⟨12, true, ((mkRat (187271) 500000))⟩,
    ⟨16, true, ((mkRat (307117) 1000000))⟩,
    ⟨24, true, ((mkRat (220597) 500000))⟩,
    ⟨39, true, ((mkRat (179299) 500000))⟩,
    ⟨123, true, ((mkRat (311837) 1000000))⟩,
    ⟨124, true, ((mkRat (375749) 1000000))⟩,
    ⟨247, true, ((mkRat (37919) 100000))⟩,
    ⟨459, true, ((mkRat (71149) 500000))⟩,
    ⟨25, true, ((mkRat (95979) 500000))⟩,
    ⟨56, true, ((mkRat (121879) 1000000))⟩,
    ⟨469, true, ((mkRat (4897) 40000))⟩,
    ⟨149, true, ((mkRat (127477) 1000000))⟩,
    ⟨26, true, ((mkRat (139867) 1000000))⟩,
    ⟨167, false, ((mkRat (598283) 1000000))⟩,
    ⟨267, true, ((mkRat (184011) 1000000))⟩,
    ⟨489, true, ((mkRat (59657) 500000))⟩,
    ⟨49, false, ((mkRat (635441) 1000000))⟩,
    ⟨239, true, ((mkRat (127017) 1000000))⟩,
    ⟨169, true, ((mkRat (176567) 1000000))⟩,
    ⟨46, true, ((mkRat (26633) 125000))⟩,
    ⟨234, true, ((mkRat (180771) 1000000))⟩,
    ⟨12, true, ((mkRat (188979) 500000))⟩,
    ⟨16, true, ((mkRat (307879) 1000000))⟩,
    ⟨24, true, ((mkRat (445931) 1000000))⟩,
    ⟨167, true, ((mkRat (362567) 1000000))⟩,
    ⟨348, true, ((mkRat (152657) 500000))⟩,
    ⟨467, true, ((mkRat (12337) 40000))⟩,
    ⟨25, true, ((mkRat (193877) 1000000))⟩,
    ⟨56, true, ((mkRat (30647) 250000))⟩,
    ⟨147, true, ((mkRat (30391) 250000))⟩,
    ⟨26, true, ((mkRat (28253) 200000))⟩,
    ⟨134, true, ((mkRat (255093) 1000000))⟩,
    ⟨49, true, ((mkRat (2119) 8000))⟩,
    ⟨178, true, ((mkRat (57039) 500000))⟩,
    ⟨146, true, ((mkRat (190863) 1000000))⟩,
    ⟨135, true, ((mkRat (122057) 1000000))⟩,
    ⟨136, true, ((mkRat (126343) 1000000))⟩,
    ⟨139, true, ((mkRat (162771) 1000000))⟩,
    ⟨249, true, ((mkRat (35609) 250000))⟩,
    ⟨456, true, ((mkRat (141093) 1000000))⟩,
    ⟨279, true, ((mkRat (29317) 200000))⟩,
    ⟨12, true, ((mkRat (379877) 1000000))⟩,
    ⟨16, true, ((mkRat (77147) 250000))⟩,
    ⟨24, true, ((mkRat (447329) 1000000))⟩,
    ⟨39, true, ((mkRat (89861) 250000))⟩,
    ⟨123, true, ((mkRat (312343) 1000000))⟩,
    ⟨124, true, ((mkRat (376863) 1000000))⟩,
    ⟨245, true, ((mkRat (327093) 1000000))⟩,
    ⟨247, true, ((mkRat (382021) 1000000))⟩,
    ⟨25, true, ((mkRat (194657) 1000000))⟩,
    ⟨56, true, ((mkRat (24551) 200000))⟩,
    ⟨457, true, ((mkRat (39807) 200000))⟩,
    ⟨459, true, ((mkRat (143553) 1000000))⟩,
    ⟨146, true, ((mkRat (23913) 125000))⟩,
    ⟨456, true, ((mkRat (7081) 50000))⟩,
    ⟨469, true, ((mkRat (24569) 200000))⟩,
    ⟨149, true, ((mkRat (319) 2500))⟩,
    ⟨26, true, ((mkRat (70917) 500000))⟩,
    ⟨167, false, ((mkRat (597783) 1000000))⟩,
    ⟨267, true, ((mkRat (11531) 62500))⟩,
    ⟨489, true, ((mkRat (119683) 1000000))⟩,
    ⟨49, false, ((mkRat (635251) 1000000))⟩,
    ⟨239, true, ((mkRat (31781) 250000))⟩,
    ⟨169, true, ((mkRat (44711) 250000))⟩,
    ⟨46, true, ((mkRat (53521) 250000))⟩,
    ⟨234, true, ((mkRat (36213) 200000))⟩,
    ⟨12, true, ((mkRat (380657) 1000000))⟩,
    ⟨16, true, ((mkRat (61751) 200000))⟩,
    ⟨24, true, ((mkRat (224459) 500000))⟩,
    ⟨124, true, ((mkRat (47163) 125000))⟩,
    ⟨167, true, ((mkRat (91211) 250000))⟩,
    ⟨245, true, ((mkRat (16381) 50000))⟩,
    ⟨348, true, ((mkRat (305683) 1000000))⟩,
    ⟨467, true, ((mkRat (61769) 200000))⟩,
    ⟨25, true, ((mkRat (39043) 200000))⟩,
    ⟨56, true, ((mkRat (61517) 500000))⟩,
    ⟨147, true, ((mkRat (122167) 1000000))⟩,
    ⟨26, true, ((mkRat (889) 6250))⟩,
    ⟨134, true, ((mkRat (15953) 62500))⟩,
    ⟨49, true, ((mkRat (66271) 250000))⟩,
    ⟨178, true, ((mkRat (114273) 1000000))⟩,
    ⟨135, true, ((mkRat (122087) 1000000))⟩,
    ⟨136, true, ((mkRat (31607) 250000))⟩,
    ⟨139, true, ((mkRat (163103) 1000000))⟩,
    ⟨249, true, ((mkRat (28503) 200000))⟩,
    ⟨279, true, ((mkRat (146991) 1000000))⟩,
    ⟨12, true, ((mkRat (76243) 200000))⟩,
    ⟨16, true, ((mkRat (154517) 500000))⟩,
    ⟨24, true, ((mkRat (112331) 250000))⟩,
    ⟨39, true, ((mkRat (179817) 500000))⟩,
    ⟨123, true, ((mkRat (78107) 250000))⟩,
    ⟨247, true, ((mkRat (191253) 500000))⟩,
    ⟨25, true, ((mkRat (97721) 500000))⟩,
    ⟨56, true, ((mkRat (123099) 1000000))⟩,
    ⟨457, true, ((mkRat (199527) 1000000))⟩,
    ⟨459, true, ((mkRat (14389) 100000))⟩,
    ⟨146, true, ((mkRat (191841) 1000000))⟩,
    ⟨456, true, ((mkRat (70957) 500000))⟩,
    ⟨469, true, ((mkRat (7683) 62500))⟩,
    ⟨149, true, ((mkRat (25523) 200000))⟩,
    ⟨26, true, ((mkRat (28481) 200000))⟩,
    ⟨167, false, ((mkRat (597679) 1000000))⟩,
    ⟨267, true, ((mkRat (184579) 1000000))⟩,
    ⟨489, true, ((mkRat (11973) 100000))⟩,
    ⟨49, false, ((mkRat (635211) 1000000))⟩,
    ⟨169, true, ((mkRat (17939) 100000))⟩,
    ⟨46, true, ((mkRat (107197) 500000))⟩,
    ⟨12, true, ((mkRat (190721) 500000))⟩,
    ⟨16, true, ((mkRat (309099) 1000000))⟩,
    ⟨24, true, ((mkRat (449799) 1000000))⟩,
    ⟨124, true, ((mkRat (377841) 1000000))⟩,
    ⟨167, true, ((mkRat (36539) 100000))⟩,
    ⟨245, true, ((mkRat (163957) 500000))⟩,
    ⟨348, true, ((mkRat (30573) 100000))⟩,
    ⟨467, true, ((mkRat (4827) 15625))⟩,
    ⟨25, true, ((mkRat (195607) 1000000))⟩,
    ⟨56, true, ((mkRat (30797) 250000))⟩,
    ⟨147, true, ((mkRat (1529) 12500))⟩,
    ⟨26, true, ((mkRat (71263) 500000))⟩,
    ⟨234, true, ((mkRat (45311) 250000))⟩,
    ⟨134, true, ((mkRat (63817) 250000))⟩,
    ⟨49, true, ((mkRat (265109) 1000000))⟩,
    ⟨178, true, ((mkRat (114323) 1000000))⟩,
    ⟨135, true, ((mkRat (61053) 500000))⟩,
    ⟨136, true, ((mkRat (63223) 500000))⟩,
    ⟨249, true, ((mkRat (142527) 1000000))⟩,
    ⟨279, true, ((mkRat (147131) 1000000))⟩,
    ⟨12, true, ((mkRat (381607) 1000000))⟩,
    ⟨16, true, ((mkRat (77297) 250000))⟩,
    ⟨24, true, ((mkRat (1406) 3125))⟩,
    ⟨39, true, ((mkRat (179837) 500000))⟩,
    ⟨123, true, ((mkRat (156223) 500000))⟩,
    ⟨247, true, ((mkRat (191329) 500000))⟩,
    ⟨25, true, ((mkRat (97837) 500000))⟩,
    ⟨56, true, ((mkRat (123209) 1000000))⟩,
    ⟨457, true, ((mkRat (6239) 31250))⟩,
    ⟨459, true, ((mkRat (143953) 1000000))⟩,
    ⟨146, true, ((mkRat (192021) 1000000))⟩,
    ⟨456, true, ((mkRat (71007) 500000))⟩,
    ⟨469, true, ((mkRat (61471) 500000))⟩,
    ⟨149, true, ((mkRat (127617) 1000000))⟩,
    ⟨26, true, ((mkRat (5703) 40000))⟩,
    ⟨267, true, ((mkRat (36921) 200000))⟩,
    ⟨169, true, ((mkRat (22441) 125000))⟩,
    ⟨46, true, ((mkRat (429) 2000))⟩,
    ⟨12, true, ((mkRat (190837) 500000))⟩,
    ⟨16, true, ((mkRat (309209) 1000000))⟩,
    ⟨24, true, ((mkRat (18003) 40000))⟩,
    ⟨124, true, ((mkRat (378021) 1000000))⟩,
    ⟨245, true, ((mkRat (164007) 500000))⟩,
    ⟨25, true, ((mkRat (97863) 500000))⟩,
    ⟨56, true, ((mkRat (123239) 1000000))⟩,
    ⟨147, true, ((mkRat (24473) 200000))⟩,
    ⟨26, true, ((mkRat (142613) 1000000))⟩,
    ⟨234, true, ((mkRat (181313) 1000000))⟩,
    ⟨49, true, ((mkRat (265113) 1000000))⟩,
    ⟨178, true, ((mkRat (114337) 1000000))⟩,
    ⟨135, true, ((mkRat (122113) 1000000))⟩,
    ⟨136, true, ((mkRat (31613) 250000))⟩,
    ⟨249, true, ((mkRat (14253) 100000))⟩,
    ⟨279, true, ((mkRat (73589) 500000))⟩,
    ⟨12, true, ((mkRat (190863) 500000))⟩,
    ⟨16, true, ((mkRat (309239) 1000000))⟩,
    ⟨24, true, ((mkRat (450113) 1000000))⟩,
    ⟨123, true, ((mkRat (78113) 250000))⟩,
    ⟨247, true, ((mkRat (95677) 250000))⟩,
    ⟨25, true, ((mkRat (48937) 250000))⟩,
    ⟨56, true, ((mkRat (61623) 500000))⟩,
    ⟨459, true, ((mkRat (35991) 250000))⟩,
    ⟨146, true, ((mkRat (192077) 1000000))⟩,
    ⟨469, true, ((mkRat (24589) 200000))⟩,
    ⟨26, true, ((mkRat (35657) 250000))⟩,
    ⟨167, false, ((mkRat (119529) 200000))⟩,
    ⟨267, true, ((mkRat (92307) 500000))⟩,
    ⟨239, true, ((mkRat (127149) 1000000))⟩,
    ⟨46, true, ((mkRat (26817) 125000))⟩,
    ⟨12, true, ((mkRat (95437) 250000))⟩,
    ⟨16, true, ((mkRat (154623) 500000))⟩,
    ⟨24, true, ((mkRat (112541) 250000))⟩,
    ⟨124, true, ((mkRat (378077) 1000000))⟩,
    ⟨467, true, ((mkRat (61789) 200000))⟩,
    ⟨25, true, ((mkRat (39153) 200000))⟩,
    ⟨56, true, ((mkRat (15407) 125000))⟩,
    ⟨147, true, ((mkRat (61189) 500000))⟩,
    ⟨26, true, ((mkRat (142641) 1000000))⟩,
    ⟨178, true, ((mkRat (57171) 500000))⟩,
    ⟨249, true, ((mkRat (142531) 1000000))⟩,
    ⟨279, true, ((mkRat (147193) 1000000))⟩,
    ⟨12, true, ((mkRat (76353) 200000))⟩,
    ⟨16, true, ((mkRat (38657) 125000))⟩,
    ⟨24, true, ((mkRat (450177) 1000000))⟩,
    ⟨247, true, ((mkRat (95681) 250000))⟩,
    ⟨25, true, ((mkRat (48943) 250000))⟩,
    ⟨56, true, ((mkRat (61629) 500000))⟩,
    ⟨146, true, ((mkRat (96047) 500000))⟩,
    ⟨26, true, ((mkRat (71323) 500000))⟩,
    ⟨267, true, ((mkRat (23077) 125000))⟩,
    ⟨46, true, ((mkRat (53637) 250000))⟩,
    ⟨12, true, ((mkRat (95443) 250000))⟩,
    ⟨16, true, ((mkRat (154629) 500000))⟩,
    ⟨24, true, ((mkRat (225097) 500000))⟩,
    ⟨124, true, ((mkRat (189047) 500000))⟩,
    ⟨25, true, ((mkRat (97889) 500000))⟩,
    ⟨56, true, ((mkRat (123261) 1000000))⟩,
    ⟨147, true, ((mkRat (122383) 1000000))⟩,
    ⟨26, true, ((mkRat (2853) 20000))⟩,
    ⟨178, true, ((mkRat (114343) 1000000))⟩,
    ⟨279, true, ((mkRat (147197) 1000000))⟩,
    ⟨12, true, ((mkRat (190889) 500000))⟩,
    ⟨16, true, ((mkRat (309261) 1000000))⟩,
    ⟨24, true, ((mkRat (225099) 500000))⟩,
    ⟨247, true, ((mkRat (47841) 125000))⟩,
    ⟨25, true, ((mkRat (9789) 50000))⟩,
    ⟨146, true, ((mkRat (192099) 1000000))⟩,
    ⟨26, true, ((mkRat (35663) 250000))⟩,
    ⟨267, true, ((mkRat (184617) 1000000))⟩,
    ⟨46, true, ((mkRat (214551) 1000000))⟩,
    ⟨12, true, ((mkRat (19089) 50000))⟩,
    ⟨24, true, ((mkRat (450203) 1000000))⟩,
    ⟨124, true, ((mkRat (378099) 1000000))⟩,
    ⟨147, true, ((mkRat (7649) 62500))⟩,
    ⟨26, true, ((mkRat (142653) 1000000))⟩,
    ⟨139, true, ((mkRat (163251) 1000000))⟩,
    ⟨27, true, ((mkRat (42027) 100000))⟩,
    ⟨137, true, ((mkRat (349251) 1000000))⟩,
    ⟨146, true, ((mkRat (192101) 1000000))⟩,
    ⟨367, true, ((mkRat (168829) 1000000))⟩]
theorem bittt_node_rmpppppppmmpStage0Records_eq : bittt_node_rmpppppppmmpStage0Records = bittt_node_rmpppppppmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppppppmmpStage0Area0_checked :
    bittt_node_rmpppppppmmpStage0.area.checkSlice .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 bittt_node_rmpppppppmmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Area1_checked :
    bittt_node_rmpppppppmmpStage0.area.checkSlice .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 bittt_node_rmpppppppmmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Area2_checked :
    bittt_node_rmpppppppmmpStage0.area.checkSlice .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 bittt_node_rmpppppppmmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Area3_checked :
    bittt_node_rmpppppppmmpStage0.area.checkSlice .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 bittt_node_rmpppppppmmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Area4_checked :
    bittt_node_rmpppppppmmpStage0.area.checkSlice .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 bittt_node_rmpppppppmmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Area5_checked :
    bittt_node_rmpppppppmmpStage0.area.checkSlice .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 bittt_node_rmpppppppmmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Area6_checked :
    bittt_node_rmpppppppmmpStage0.area.checkSlice .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 bittt_node_rmpppppppmmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Area7_checked :
    bittt_node_rmpppppppmmpStage0.area.checkSlice .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 bittt_node_rmpppppppmmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Area8_checked :
    bittt_node_rmpppppppmmpStage0.area.checkSlice .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 bittt_node_rmpppppppmmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Area9_checked :
    bittt_node_rmpppppppmmpStage0.area.checkSlice .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 bittt_node_rmpppppppmmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Area10_checked :
    bittt_node_rmpppppppmmpStage0.area.checkSlice .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 bittt_node_rmpppppppmmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Area11_checked :
    bittt_node_rmpppppppmmpStage0.area.checkSlice .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 bittt_node_rmpppppppmmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Area12_checked :
    bittt_node_rmpppppppmmpStage0.area.checkSlice .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 bittt_node_rmpppppppmmpStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Area13_checked :
    bittt_node_rmpppppppmmpStage0.area.checkSlice .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 bittt_node_rmpppppppmmpStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Area14_checked :
    bittt_node_rmpppppppmmpStage0.area.checkSlice .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 bittt_node_rmpppppppmmpStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Area15_checked :
    bittt_node_rmpppppppmmpStage0.area.checkSlice .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 bittt_node_rmpppppppmmpStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Area16_checked :
    bittt_node_rmpppppppmmpStage0.area.checkSlice .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 bittt_node_rmpppppppmmpStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Area17_checked :
    bittt_node_rmpppppppmmpStage0.area.checkSlice .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 bittt_node_rmpppppppmmpStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Area18_checked :
    bittt_node_rmpppppppmmpStage0.area.checkSlice .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 bittt_node_rmpppppppmmpStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Area19_checked :
    bittt_node_rmpppppppmmpStage0.area.checkSlice .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 bittt_node_rmpppppppmmpStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Area20_checked :
    bittt_node_rmpppppppmmpStage0.area.checkSlice .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 bittt_node_rmpppppppmmpStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Area21_checked :
    bittt_node_rmpppppppmmpStage0.area.checkSlice .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 bittt_node_rmpppppppmmpStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Area22_checked :
    bittt_node_rmpppppppmmpStage0.area.checkSlice .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 bittt_node_rmpppppppmmpStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Area23_checked :
    bittt_node_rmpppppppmmpStage0.area.checkSlice .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 bittt_node_rmpppppppmmpStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Area24_checked :
    bittt_node_rmpppppppmmpStage0.area.checkSlice .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 bittt_node_rmpppppppmmpStage0Records (288,1) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Area_checked :
    bittt_node_rmpppppppmmpStage0.area.check .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppppppmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 1)] bittt_node_rmpppppppmmpStage0Records_eq (by decide +kernel) bittt_node_rmpppppppmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmmpStage0Area0_checked, bittt_node_rmpppppppmmpStage0Area1_checked, bittt_node_rmpppppppmmpStage0Area2_checked, bittt_node_rmpppppppmmpStage0Area3_checked, bittt_node_rmpppppppmmpStage0Area4_checked, bittt_node_rmpppppppmmpStage0Area5_checked, bittt_node_rmpppppppmmpStage0Area6_checked, bittt_node_rmpppppppmmpStage0Area7_checked, bittt_node_rmpppppppmmpStage0Area8_checked, bittt_node_rmpppppppmmpStage0Area9_checked, bittt_node_rmpppppppmmpStage0Area10_checked, bittt_node_rmpppppppmmpStage0Area11_checked, bittt_node_rmpppppppmmpStage0Area12_checked, bittt_node_rmpppppppmmpStage0Area13_checked, bittt_node_rmpppppppmmpStage0Area14_checked, bittt_node_rmpppppppmmpStage0Area15_checked, bittt_node_rmpppppppmmpStage0Area16_checked, bittt_node_rmpppppppmmpStage0Area17_checked, bittt_node_rmpppppppmmpStage0Area18_checked, bittt_node_rmpppppppmmpStage0Area19_checked, bittt_node_rmpppppppmmpStage0Area20_checked, bittt_node_rmpppppppmmpStage0Area21_checked, bittt_node_rmpppppppmmpStage0Area22_checked, bittt_node_rmpppppppmmpStage0Area23_checked, bittt_node_rmpppppppmmpStage0Area24_checked]

theorem bittt_node_rmpppppppmmpStage0Factors0_checked :
    (listSlice bittt_node_rmpppppppmmpStage0.coordinate.factors (0,6)).all (CoordinateFactor.check .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 bittt_node_rmpppppppmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Factors_checked : bittt_node_rmpppppppmmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 bittt_node_rmpppppppmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmmpStage0Factors0_checked]

def bittt_node_rmpppppppmmpStage0CutData1 : List Cut := (bittt_node_rmpppppppmmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppppppmmpStage0CutBox1 : Box := [((mkRat (705959) 1000000), 1), ((mkRat (19923) 40000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (309263) 1000000), (mkRat (721853) 1000000)), ((mkRat (32333) 200000), (mkRat (569329) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (310077) 500000), (mkRat (874319) 1000000)), ((mkRat (47399) 62500), 1), ((mkRat (544587) 1000000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (798871) 1000000))]
theorem bittt_node_rmpppppppmmpStage0Cut1_checked : fastRefineBox (bittt_node_rmpppppppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0CutData1 = some bittt_node_rmpppppppmmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppppppmmpStage0CutData2 : List Cut := (bittt_node_rmpppppppmmpStage0.coordinate.updates.drop 5).take 1
def bittt_node_rmpppppppmmpStage0CutBox2 : Box := [((mkRat (705959) 1000000), 1), ((mkRat (19923) 40000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (309263) 1000000), (mkRat (721853) 1000000)), ((mkRat (32333) 200000), (mkRat (564949) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (310077) 500000), (mkRat (874319) 1000000)), ((mkRat (47399) 62500), 1), ((mkRat (544587) 1000000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (798871) 1000000))]
theorem bittt_node_rmpppppppmmpStage0Cut2_checked : fastRefineBox (bittt_node_rmpppppppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmpStage0CutBox1 bittt_node_rmpppppppmmpStage0CutData2 = some bittt_node_rmpppppppmmpStage0CutBox2 := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppppppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0.coordinate.updates = some bittt_node_rmpppppppmmpStage0.coordinate.final := by
  let chunks := bittt_node_rmpppppppmmpStage0CutData1 ++ (bittt_node_rmpppppppmmpStage0CutData2)
  have hUpdates : chunks = bittt_node_rmpppppppmmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppppppmmpStage0CutBox2 = bittt_node_rmpppppppmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppppppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmpStage0Input updates = some bittt_node_rmpppppppmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppppppmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppppppmmpStage0Cut1_checked (bittt_node_rmpppppppmmpStage0Cut2_checked)))

theorem bittt_node_rmpppppppmmpStage0Coordinate_checked :
    bittt_node_rmpppppppmmpStage0.coordinate.check .bittt bittt_node_rmpppppppmmpStage0Input bittt_node_rmpppppppmmpStage0Facts6 bittt_node_rmpppppppmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppppppmmpStage0Factors_checked bittt_node_rmpppppppmmpStage0Cuts_checked

theorem bittt_node_rmpppppppmmpStage0_checked : bittt_node_rmpppppppmmpStage0.check .bittt bittt_node_rmpppppppmmpStage0Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppppppmmpStage0Signs_checked bittt_node_rmpppppppmmpStage0Area_checked (bittt_node_rmpppppppmmpStage0Records_eq ▸ bittt_node_rmpppppppmmpStage0Coordinate_checked)

def bittt_node_rmpppppppmmpStage1Input : Box := [((mkRat (705959) 1000000), 1), ((mkRat (19923) 40000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (309263) 1000000), (mkRat (721853) 1000000)), ((mkRat (32333) 200000), (mkRat (564949) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (310077) 500000), (mkRat (874319) 1000000)), ((mkRat (47399) 62500), 1), ((mkRat (544587) 1000000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (798871) 1000000))]

def bittt_node_rmpppppppmmpStage1Facts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))

def bittt_node_rmpppppppmmpStage1SignData1 : List SignStep := (bittt_node_rmpppppppmmpStage1.signs.drop 0).take 8
def bittt_node_rmpppppppmmpStage1Facts1 : List SFact := bittt_node_rmpppppppmmpStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmpStage1Facts0
theorem bittt_node_rmpppppppmmpStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts0 bittt_node_rmpppppppmmpStage1SignData1 = some bittt_node_rmpppppppmmpStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppppppmmpStage1SignData2 : List SignStep := (bittt_node_rmpppppppmmpStage1.signs.drop 8).take 8
def bittt_node_rmpppppppmmpStage1Facts2 : List SFact := bittt_node_rmpppppppmmpStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmpStage1Facts1
theorem bittt_node_rmpppppppmmpStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts1 bittt_node_rmpppppppmmpStage1SignData2 = some bittt_node_rmpppppppmmpStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppppppmmpStage1SignData3 : List SignStep := (bittt_node_rmpppppppmmpStage1.signs.drop 16).take 8
def bittt_node_rmpppppppmmpStage1Facts3 : List SFact := bittt_node_rmpppppppmmpStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmpStage1Facts2
theorem bittt_node_rmpppppppmmpStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts2 bittt_node_rmpppppppmmpStage1SignData3 = some bittt_node_rmpppppppmmpStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppppppmmpStage1SignData4 : List SignStep := (bittt_node_rmpppppppmmpStage1.signs.drop 24).take 8
def bittt_node_rmpppppppmmpStage1Facts4 : List SFact := bittt_node_rmpppppppmmpStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmpStage1Facts3
theorem bittt_node_rmpppppppmmpStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts3 bittt_node_rmpppppppmmpStage1SignData4 = some bittt_node_rmpppppppmmpStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppppppmmpStage1SignData5 : List SignStep := (bittt_node_rmpppppppmmpStage1.signs.drop 32).take 8
def bittt_node_rmpppppppmmpStage1Facts5 : List SFact := bittt_node_rmpppppppmmpStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmpStage1Facts4
theorem bittt_node_rmpppppppmmpStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts4 bittt_node_rmpppppppmmpStage1SignData5 = some bittt_node_rmpppppppmmpStage1Facts5 := by
  decide +kernel

def bittt_node_rmpppppppmmpStage1SignData6 : List SignStep := (bittt_node_rmpppppppmmpStage1.signs.drop 40).take 4
def bittt_node_rmpppppppmmpStage1Facts6 : List SFact := bittt_node_rmpppppppmmpStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmpStage1Facts5
theorem bittt_node_rmpppppppmmpStage1Signs6_checked :
    replaySigns .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts5 bittt_node_rmpppppppmmpStage1SignData6 = some bittt_node_rmpppppppmmpStage1Facts6 := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts0 bittt_node_rmpppppppmmpStage1.signs = some bittt_node_rmpppppppmmpStage1Facts6 := by
  let chunks := bittt_node_rmpppppppmmpStage1SignData1 ++ (bittt_node_rmpppppppmmpStage1SignData2 ++ (bittt_node_rmpppppppmmpStage1SignData3 ++ (bittt_node_rmpppppppmmpStage1SignData4 ++ (bittt_node_rmpppppppmmpStage1SignData5 ++ (bittt_node_rmpppppppmmpStage1SignData6)))))
  have hSteps : chunks = bittt_node_rmpppppppmmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts0 steps = some bittt_node_rmpppppppmmpStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rmpppppppmmpStage1Signs1_checked (replaySigns_compose bittt_node_rmpppppppmmpStage1Signs2_checked (replaySigns_compose bittt_node_rmpppppppmmpStage1Signs3_checked (replaySigns_compose bittt_node_rmpppppppmmpStage1Signs4_checked (replaySigns_compose bittt_node_rmpppppppmmpStage1Signs5_checked (bittt_node_rmpppppppmmpStage1Signs6_checked))))))

theorem bittt_node_rmpppppppmmpStage1Seeds0_checked :
    (listSlice bittt_node_rmpppppppmmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage1Seeds1_checked :
    (listSlice bittt_node_rmpppppppmmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage1Seeds2_checked :
    (listSlice bittt_node_rmpppppppmmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage1Seeds3_checked :
    (listSlice bittt_node_rmpppppppmmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage1Seeds4_checked :
    (listSlice bittt_node_rmpppppppmmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage1Seeds5_checked :
    (listSlice bittt_node_rmpppppppmmpStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage1Seeds6_checked :
    (listSlice bittt_node_rmpppppppmmpStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage1Seeds7_checked :
    (listSlice bittt_node_rmpppppppmmpStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage1Seeds8_checked :
    (listSlice bittt_node_rmpppppppmmpStage1.area.seeds (64,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage1Seeds_checked : bittt_node_rmpppppppmmpStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmmpStage1Seeds0_checked, bittt_node_rmpppppppmmpStage1Seeds1_checked, bittt_node_rmpppppppmmpStage1Seeds2_checked, bittt_node_rmpppppppmmpStage1Seeds3_checked, bittt_node_rmpppppppmmpStage1Seeds4_checked, bittt_node_rmpppppppmmpStage1Seeds5_checked, bittt_node_rmpppppppmmpStage1Seeds6_checked, bittt_node_rmpppppppmmpStage1Seeds7_checked, bittt_node_rmpppppppmmpStage1Seeds8_checked]

def bittt_node_rmpppppppmmpStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (705959) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (384456093933) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (19923) 40000))⟩,
    ⟨25, true, ((mkRat (9376540797) 40000000000))⟩,
    ⟨34, true, ((mkRat (901885514973) 1000000000000))⟩,
    ⟨35, true, ((mkRat (52337601589) 125000000000))⟩,
    ⟨47, true, ((mkRat (468451471091) 1000000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨129, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (121379229) 1000000000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨159, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (279) 1000))⟩,
    ⟨256, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (895777) 1000000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (395207) 1000000))⟩,
    ⟨23, false, ((mkRat (222386493797) 1000000000000))⟩,
    ⟨24, false, ((mkRat (895777) 1000000))⟩,
    ⟨27, false, ((mkRat (755844987499) 1000000000000))⟩,
    ⟨35, false, ((mkRat (37751287) 50000000))⟩,
    ⟨38, false, ((mkRat (23390390293) 25000000000))⟩,
    ⟨47, false, ((mkRat (431535911) 500000000))⟩,
    ⟨48, false, ((mkRat (82841233) 125000000))⟩,
    ⟨123, false, ((mkRat (25023103903) 40000000000))⟩,
    ⟨124, false, ((mkRat (54239510337) 100000000000))⟩,
    ⟨127, false, ((mkRat (36887768401) 40000000000))⟩,
    ⟨128, false, ((mkRat (440314265889) 500000000000))⟩,
    ⟨134, false, ((mkRat (532010547773) 1000000000000))⟩,
    ⟨137, false, ((mkRat (739967) 1000000))⟩,
    ⟨247, false, ((mkRat (27471105481) 40000000000))⟩,
    ⟨257, false, ((mkRat (378535072181) 500000000000))⟩,
    ⟨345, false, ((mkRat (590985696533) 1000000000000))⟩,
    ⟨347, false, ((mkRat (533516207) 1000000000))⟩,
    ⟨12, true, ((mkRat (420413) 1000000))⟩,
    ⟨49, false, ((mkRat (42317) 62500))⟩,
    ⟨124, true, ((mkRat (307379) 1000000))⟩,
    ⟨146, false, ((mkRat (89099) 250000))⟩,
    ⟨147, true, ((mkRat (13219) 125000))⟩,
    ⟨26, true, ((mkRat (31497) 200000))⟩,
    ⟨267, true, ((mkRat (10427) 62500))⟩,
    ⟨234, true, ((mkRat (79599) 500000))⟩,
    ⟨134, true, ((mkRat (48803) 200000))⟩,
    ⟨178, true, ((mkRat (108967) 1000000))⟩,
    ⟨278, true, ((mkRat (100917) 1000000))⟩,
    ⟨178, true, ((mkRat (109517) 1000000))⟩,
    ⟨36, true, ((mkRat (64779) 500000))⟩,
    ⟨146, true, ((mkRat (180849) 1000000))⟩,
    ⟨169, true, ((mkRat (131161) 1000000))⟩,
    ⟨56, true, ((mkRat (28801) 200000))⟩,
    ⟨135, true, ((mkRat (119817) 1000000))⟩,
    ⟨136, true, ((mkRat (3077) 25000))⟩,
    ⟨139, true, ((mkRat (74961) 500000))⟩,
    ⟨249, true, ((mkRat (16747) 125000))⟩,
    ⟨279, true, ((mkRat (25749) 200000))⟩,
    ⟨16, true, ((mkRat (66001) 200000))⟩,
    ⟨39, true, ((mkRat (317813) 1000000))⟩,
    ⟨123, true, ((mkRat (7727) 25000))⟩,
    ⟨124, true, ((mkRat (366849) 1000000))⟩,
    ⟨167, true, ((mkRat (317161) 1000000))⟩,
    ⟨247, true, ((mkRat (355721) 1000000))⟩,
    ⟨169, true, ((mkRat (34939) 250000))⟩,
    ⟨149, true, ((mkRat (126499) 1000000))⟩,
    ⟨16, false, ((mkRat (656357) 1000000))⟩,
    ⟨46, false, ((mkRat (540757) 1000000))⟩,
    ⟨167, false, ((mkRat (29391) 50000))⟩,
    ⟨267, true, ((mkRat (89993) 500000))⟩,
    ⟨489, true, ((mkRat (14547) 125000))⟩,
    ⟨49, false, ((mkRat (631389) 1000000))⟩,
    ⟨239, true, ((mkRat (63593) 500000))⟩,
    ⟨279, true, ((mkRat (69137) 500000))⟩,
    ⟨169, true, ((mkRat (166981) 1000000))⟩,
    ⟨47, true, ((mkRat (240733) 500000))⟩,
    ⟨234, true, ((mkRat (179173) 1000000))⟩,
    ⟨167, true, ((mkRat (352981) 1000000))⟩,
    ⟨247, true, ((mkRat (1461) 4000))⟩,
    ⟨348, true, ((mkRat (37797) 125000))⟩,
    ⟨147, true, ((mkRat (118913) 1000000))⟩,
    ⟨267, true, ((mkRat (9081) 50000))⟩,
    ⟨134, true, ((mkRat (7933) 31250))⟩,
    ⟨49, true, ((mkRat (263217) 1000000))⟩,
    ⟨178, true, ((mkRat (56611) 500000))⟩,
    ⟨146, true, ((mkRat (23721) 125000))⟩,
    ⟨135, true, ((mkRat (121891) 1000000))⟩,
    ⟨136, true, ((mkRat (62959) 500000))⟩,
    ⟨139, true, ((mkRat (41419) 250000))⟩,
    ⟨249, true, ((mkRat (70983) 500000))⟩,
    ⟨279, true, ((mkRat (144263) 1000000))⟩,
    ⟨39, true, ((mkRat (45437) 125000))⟩,
    ⟨123, true, ((mkRat (155959) 500000))⟩,
    ⟨124, true, ((mkRat (46971) 125000))⟩,
    ⟨247, true, ((mkRat (379229) 1000000))⟩,
    ⟨459, true, ((mkRat (71149) 500000))⟩,
    ⟨469, true, ((mkRat (4897) 40000))⟩,
    ⟨149, true, ((mkRat (127477) 1000000))⟩,
    ⟨167, false, ((mkRat (146391) 250000))⟩,
    ⟨267, true, ((mkRat (184017) 1000000))⟩,
    ⟨489, true, ((mkRat (59657) 500000))⟩,
    ⟨49, false, ((mkRat (630497) 1000000))⟩,
    ⟨239, true, ((mkRat (15971) 125000))⟩,
    ⟨169, true, ((mkRat (44157) 250000))⟩,
    ⟨234, true, ((mkRat (90409) 500000))⟩,
    ⟨167, true, ((mkRat (90657) 250000))⟩,
    ⟨348, true, ((mkRat (152657) 500000))⟩,
    ⟨147, true, ((mkRat (121603) 1000000))⟩,
    ⟨134, true, ((mkRat (255093) 1000000))⟩,
    ⟨49, true, ((mkRat (2119) 8000))⟩,
    ⟨178, true, ((mkRat (114091) 1000000))⟩,
    ⟨146, true, ((mkRat (38173) 200000))⟩,
    ⟨135, true, ((mkRat (61031) 500000))⟩,
    ⟨136, true, ((mkRat (25269) 200000))⟩,
    ⟨139, true, ((mkRat (33497) 200000))⟩,
    ⟨249, true, ((mkRat (71223) 500000))⟩,
    ⟨456, true, ((mkRat (146557) 1000000))⟩,
    ⟨279, true, ((mkRat (14659) 100000))⟩,
    ⟨39, true, ((mkRat (91097) 250000))⟩,
    ⟨123, true, ((mkRat (62469) 200000))⟩,
    ⟨124, true, ((mkRat (75373) 200000))⟩,
    ⟨245, true, ((mkRat (332557) 1000000))⟩,
    ⟨247, true, ((mkRat (95509) 250000))⟩,
    ⟨459, true, ((mkRat (143717) 1000000))⟩,
    ⟨146, true, ((mkRat (19133) 100000))⟩,
    ⟨469, true, ((mkRat (122873) 1000000))⟩,
    ⟨149, true, ((mkRat (319) 2500))⟩,
    ⟨167, false, ((mkRat (292551) 500000))⟩,
    ⟨267, true, ((mkRat (92249) 500000))⟩,
    ⟨489, true, ((mkRat (119683) 1000000))⟩,
    ⟨49, false, ((mkRat (630313) 1000000))⟩,
    ⟨239, true, ((mkRat (15983) 125000))⟩,
    ⟨169, true, ((mkRat (8943) 50000))⟩,
    ⟨124, true, ((mkRat (37733) 100000))⟩,
    ⟨167, true, ((mkRat (18243) 50000))⟩,
    ⟨348, true, ((mkRat (305683) 1000000))⟩,
    ⟨147, true, ((mkRat (1909) 15625))⟩,
    ⟨234, true, ((mkRat (90821) 500000))⟩,
    ⟨134, true, ((mkRat (15953) 62500))⟩,
    ⟨49, true, ((mkRat (66271) 250000))⟩,
    ⟨178, true, ((mkRat (28569) 250000))⟩,
    ⟨135, true, ((mkRat (122147) 1000000))⟩,
    ⟨136, true, ((mkRat (126443) 1000000))⟩,
    ⟨139, true, ((mkRat (8391) 50000))⟩,
    ⟨249, true, ((mkRat (28503) 200000))⟩,
    ⟨456, true, ((mkRat (146579) 1000000))⟩,
    ⟨279, true, ((mkRat (73499) 500000))⟩,
    ⟨39, true, ((mkRat (91143) 250000))⟩,
    ⟨123, true, ((mkRat (312443) 1000000))⟩,
    ⟨245, true, ((mkRat (332579) 1000000))⟩,
    ⟨247, true, ((mkRat (382513) 1000000))⟩,
    ⟨459, true, ((mkRat (7203) 50000))⟩,
    ⟨146, true, ((mkRat (3837) 20000))⟩,
    ⟨469, true, ((mkRat (122957) 1000000))⟩,
    ⟨149, true, ((mkRat (25523) 200000))⟩,
    ⟨167, false, ((mkRat (146251) 250000))⟩,
    ⟨267, true, ((mkRat (9229) 50000))⟩,
    ⟨489, true, ((mkRat (11973) 100000))⟩,
    ⟨49, false, ((mkRat (315137) 500000))⟩,
    ⟨169, true, ((mkRat (44851) 250000))⟩,
    ⟨124, true, ((mkRat (7557) 20000))⟩,
    ⟨167, true, ((mkRat (91351) 250000))⟩,
    ⟨348, true, ((mkRat (30573) 100000))⟩,
    ⟨147, true, ((mkRat (122323) 1000000))⟩,
    ⟨234, true, ((mkRat (9091) 50000))⟩,
    ⟨134, true, ((mkRat (63817) 250000))⟩,
    ⟨49, true, ((mkRat (265109) 1000000))⟩,
    ⟨178, true, ((mkRat (28581) 250000))⟩,
    ⟨135, true, ((mkRat (61083) 500000))⟩,
    ⟨136, true, ((mkRat (126461) 1000000))⟩,
    ⟨249, true, ((mkRat (142529) 1000000))⟩,
    ⟨456, true, ((mkRat (73291) 500000))⟩,
    ⟨279, true, ((mkRat (73567) 500000))⟩,
    ⟨39, true, ((mkRat (364611) 1000000))⟩,
    ⟨123, true, ((mkRat (312461) 1000000))⟩,
    ⟨245, true, ((mkRat (166291) 500000))⟩,
    ⟨247, true, ((mkRat (382663) 1000000))⟩,
    ⟨459, true, ((mkRat (3603) 25000))⟩,
    ⟨146, true, ((mkRat (24003) 125000))⟩,
    ⟨469, true, ((mkRat (122971) 1000000))⟩,
    ⟨149, true, ((mkRat (127617) 1000000))⟩,
    ⟨267, true, ((mkRat (92303) 500000))⟩,
    ⟨169, true, ((mkRat (179541) 1000000))⟩,
    ⟨124, true, ((mkRat (47253) 125000))⟩,
    ⟨167, true, ((mkRat (365541) 1000000))⟩,
    ⟨147, true, ((mkRat (61183) 500000))⟩,
    ⟨234, true, ((mkRat (45469) 250000))⟩,
    ⟨49, true, ((mkRat (265113) 1000000))⟩,
    ⟨178, true, ((mkRat (57169) 500000))⟩,
    ⟨135, true, ((mkRat (122171) 1000000))⟩,
    ⟨136, true, ((mkRat (126467) 1000000))⟩,
    ⟨249, true, ((mkRat (35633) 250000))⟩,
    ⟨279, true, ((mkRat (147179) 1000000))⟩,
    ⟨123, true, ((mkRat (312467) 1000000))⟩,
    ⟨247, true, ((mkRat (382711) 1000000))⟩,
    ⟨459, true, ((mkRat (14413) 100000))⟩,
    ⟨146, true, ((mkRat (96039) 500000))⟩,
    ⟨469, true, ((mkRat (122973) 1000000))⟩,
    ⟨267, true, ((mkRat (92307) 500000))⟩,
    ⟨169, true, ((mkRat (89789) 500000))⟩,
    ⟨124, true, ((mkRat (189039) 500000))⟩,
    ⟨467, true, ((mkRat (308973) 1000000))⟩,
    ⟨147, true, ((mkRat (122379) 1000000))⟩,
    ⟨178, true, ((mkRat (57171) 500000))⟩,
    ⟨249, true, ((mkRat (142533) 1000000))⟩,
    ⟨279, true, ((mkRat (147193) 1000000))⟩,
    ⟨247, true, ((mkRat (191363) 500000))⟩,
    ⟨146, true, ((mkRat (96047) 500000))⟩,
    ⟨167, false, ((mkRat (584969) 1000000))⟩,
    ⟨267, true, ((mkRat (184617) 1000000))⟩,
    ⟨49, false, ((mkRat (31513) 50000))⟩,
    ⟨124, true, ((mkRat (189047) 500000))⟩,
    ⟨147, true, ((mkRat (122383) 1000000))⟩,
    ⟨178, true, ((mkRat (114343) 1000000))⟩,
    ⟨39, true, ((mkRat (2917) 8000))⟩,
    ⟨146, true, ((mkRat (1921) 10000))⟩,
    ⟨124, true, ((mkRat (3781) 10000))⟩,
    ⟨147, true, ((mkRat (7649) 62500))⟩,
    ⟨279, true, ((mkRat (147199) 1000000))⟩,
    ⟨247, true, ((mkRat (95683) 250000))⟩,
    ⟨146, true, ((mkRat (192101) 1000000))⟩,
    ⟨267, true, ((mkRat (92309) 500000))⟩,
    ⟨27, true, ((mkRat (435103) 1000000))⟩]
theorem bittt_node_rmpppppppmmpStage1Records_eq : bittt_node_rmpppppppmmpStage1Records = bittt_node_rmpppppppmmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppppppmmpStage1Area0_checked :
    bittt_node_rmpppppppmmpStage1.area.checkSlice .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 bittt_node_rmpppppppmmpStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage1Area1_checked :
    bittt_node_rmpppppppmmpStage1.area.checkSlice .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 bittt_node_rmpppppppmmpStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage1Area2_checked :
    bittt_node_rmpppppppmmpStage1.area.checkSlice .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 bittt_node_rmpppppppmmpStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage1Area3_checked :
    bittt_node_rmpppppppmmpStage1.area.checkSlice .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 bittt_node_rmpppppppmmpStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage1Area4_checked :
    bittt_node_rmpppppppmmpStage1.area.checkSlice .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 bittt_node_rmpppppppmmpStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage1Area5_checked :
    bittt_node_rmpppppppmmpStage1.area.checkSlice .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 bittt_node_rmpppppppmmpStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage1Area6_checked :
    bittt_node_rmpppppppmmpStage1.area.checkSlice .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 bittt_node_rmpppppppmmpStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage1Area7_checked :
    bittt_node_rmpppppppmmpStage1.area.checkSlice .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 bittt_node_rmpppppppmmpStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage1Area8_checked :
    bittt_node_rmpppppppmmpStage1.area.checkSlice .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 bittt_node_rmpppppppmmpStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage1Area9_checked :
    bittt_node_rmpppppppmmpStage1.area.checkSlice .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 bittt_node_rmpppppppmmpStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage1Area10_checked :
    bittt_node_rmpppppppmmpStage1.area.checkSlice .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 bittt_node_rmpppppppmmpStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage1Area11_checked :
    bittt_node_rmpppppppmmpStage1.area.checkSlice .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 bittt_node_rmpppppppmmpStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage1Area12_checked :
    bittt_node_rmpppppppmmpStage1.area.checkSlice .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 bittt_node_rmpppppppmmpStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage1Area13_checked :
    bittt_node_rmpppppppmmpStage1.area.checkSlice .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 bittt_node_rmpppppppmmpStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage1Area14_checked :
    bittt_node_rmpppppppmmpStage1.area.checkSlice .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 bittt_node_rmpppppppmmpStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage1Area15_checked :
    bittt_node_rmpppppppmmpStage1.area.checkSlice .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 bittt_node_rmpppppppmmpStage1Records (180,6) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage1Area_checked :
    bittt_node_rmpppppppmmpStage1.area.check .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppppppmmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 6)] bittt_node_rmpppppppmmpStage1Records_eq (by decide +kernel) bittt_node_rmpppppppmmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmmpStage1Area0_checked, bittt_node_rmpppppppmmpStage1Area1_checked, bittt_node_rmpppppppmmpStage1Area2_checked, bittt_node_rmpppppppmmpStage1Area3_checked, bittt_node_rmpppppppmmpStage1Area4_checked, bittt_node_rmpppppppmmpStage1Area5_checked, bittt_node_rmpppppppmmpStage1Area6_checked, bittt_node_rmpppppppmmpStage1Area7_checked, bittt_node_rmpppppppmmpStage1Area8_checked, bittt_node_rmpppppppmmpStage1Area9_checked, bittt_node_rmpppppppmmpStage1Area10_checked, bittt_node_rmpppppppmmpStage1Area11_checked, bittt_node_rmpppppppmmpStage1Area12_checked, bittt_node_rmpppppppmmpStage1Area13_checked, bittt_node_rmpppppppmmpStage1Area14_checked, bittt_node_rmpppppppmmpStage1Area15_checked]

theorem bittt_node_rmpppppppmmpStage1Factors0_checked :
    (listSlice bittt_node_rmpppppppmmpStage1.coordinate.factors (0,7)).all (CoordinateFactor.check .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 bittt_node_rmpppppppmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage1Factors_checked : bittt_node_rmpppppppmmpStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 bittt_node_rmpppppppmmpStage1Records) = true := by
  apply list_all_of_slices [(0, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmmpStage1Factors0_checked]

def bittt_node_rmpppppppmmpStage1CutData1 : List Cut := (bittt_node_rmpppppppmmpStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmpppppppmmpStage1CutBox1 : Box := [((mkRat (705959) 1000000), 1), ((mkRat (103131) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (66001) 200000), (mkRat (714773) 1000000)), ((mkRat (2747) 15625), (mkRat (564949) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (310077) 500000), (mkRat (874319) 1000000)), ((mkRat (47399) 62500), 1), ((mkRat (544587) 1000000), (mkRat (426209) 500000)), ((mkRat (105291) 250000), (mkRat (798871) 1000000))]
theorem bittt_node_rmpppppppmmpStage1Cut1_checked : fastRefineBox (bittt_node_rmpppppppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1CutData1 = some bittt_node_rmpppppppmmpStage1CutBox1 := by
  decide +kernel

def bittt_node_rmpppppppmmpStage1CutData2 : List Cut := (bittt_node_rmpppppppmmpStage1.coordinate.updates.drop 5).take 2
def bittt_node_rmpppppppmmpStage1CutBox2 : Box := [((mkRat (705959) 1000000), 1), ((mkRat (103131) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (66001) 200000), (mkRat (714773) 1000000)), ((mkRat (2747) 15625), (mkRat (17513) 31250)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (310077) 500000), (mkRat (874319) 1000000)), ((mkRat (47399) 62500), 1), ((mkRat (544587) 1000000), (mkRat (425861) 500000)), ((mkRat (105291) 250000), (mkRat (798871) 1000000))]
theorem bittt_node_rmpppppppmmpStage1Cut2_checked : fastRefineBox (bittt_node_rmpppppppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmpStage1CutBox1 bittt_node_rmpppppppmmpStage1CutData2 = some bittt_node_rmpppppppmmpStage1CutBox2 := by
  decide +kernel

theorem bittt_node_rmpppppppmmpStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppppppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1.coordinate.updates = some bittt_node_rmpppppppmmpStage1.coordinate.final := by
  let chunks := bittt_node_rmpppppppmmpStage1CutData1 ++ (bittt_node_rmpppppppmmpStage1CutData2)
  have hUpdates : chunks = bittt_node_rmpppppppmmpStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppppppmmpStage1CutBox2 = bittt_node_rmpppppppmmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppppppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmpStage1Input updates = some bittt_node_rmpppppppmmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppppppmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppppppmmpStage1Cut1_checked (bittt_node_rmpppppppmmpStage1Cut2_checked)))

theorem bittt_node_rmpppppppmmpStage1Coordinate_checked :
    bittt_node_rmpppppppmmpStage1.coordinate.check .bittt bittt_node_rmpppppppmmpStage1Input bittt_node_rmpppppppmmpStage1Facts6 bittt_node_rmpppppppmmpStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppppppmmpStage1Factors_checked bittt_node_rmpppppppmmpStage1Cuts_checked

theorem bittt_node_rmpppppppmmpStage1_checked : bittt_node_rmpppppppmmpStage1.check .bittt bittt_node_rmpppppppmmpStage1Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppppppmmpStage1Signs_checked bittt_node_rmpppppppmmpStage1Area_checked (bittt_node_rmpppppppmmpStage1Records_eq ▸ bittt_node_rmpppppppmmpStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
