module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmpppppppmmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppppppmmmStage0 : Stage :=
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
    .support ⟨(4, 5, 6), [], 2, ((2, 5, 6), false)⟩ 0 2 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨5, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (705959) 1000000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 8) false, ((mkRat (218901648843) 500000000000))),
    (.floor (0, 1, 9) false, ((mkRat (384456093933) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (74921) 200000))),
    (.floor (0, 2, 5) true, ((mkRat (35260744519) 200000000000))),
    (.floor (0, 3, 4) true, ((mkRat (901885514973) 1000000000000))),
    (.floor (0, 3, 5) true, ((mkRat (52337601589) 125000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (27766295911) 125000000000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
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
    (.cap (0, 1, 7) false .unit, (1)),
    (.cap (0, 2, 3) true .box, ((mkRat (222386493797) 1000000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (48551711) 50000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (37751287) 50000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (23390390293) 25000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (431535911) 500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (82841233) 125000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (532010547773) 1000000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (739967) 1000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (129825998581) 200000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [18, 8, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (362303) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [42, 33, 15], ⟨areaIndex (0, 4, 9), false, ((mkRat (42317) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [24, 11, 28, 9, 40], ⟨areaIndex (3, 4, 6), true, ((mkRat (2769) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [26, 1, 20, 9, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (48803) 200000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [17, 10, 19, 6, 18, 9, 36], ⟨areaIndex (2, 4, 5), true, ((mkRat (209341) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [10, 23, 28, 7, 11, 51, 46], ⟨areaIndex (0, 5, 6), true, ((mkRat (143647) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [1, 31, 20, 13, 4, 27, 43], ⟨areaIndex (1, 3, 9), true, ((mkRat (139739) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [25, 9, 42], ⟨areaIndex (0, 3, 7), true, ((mkRat (317813) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [27, 9, 48], ⟨areaIndex (0, 3, 9), true, ((mkRat (317813) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [22, 23, 49], ⟨areaIndex (2, 3, 4), true, ((mkRat (6489) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [35, 18, 8, 2, 9, 50, 56], ⟨areaIndex (3, 4, 5), true, ((mkRat (160333) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [37, 21, 15, 5, 1, 42], ⟨areaIndex (0, 4, 9), false, ((mkRat (338297) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [40, 28, 52, 11, 9, 57], ⟨areaIndex (3, 4, 6), true, ((mkRat (150587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [41, 31, 16, 55, 1, 50, 20], ⟨areaIndex (1, 4, 9), true, ((mkRat (126499) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [45, 30, 21, 53, 20, 26, 32], ⟨areaIndex (4, 8, 9), true, ((mkRat (14547) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 5, true⟩, [46, 59, 23, 22, 8, 10, 14], ⟨areaIndex (0, 5, 6), true, ((mkRat (158987) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [22, 23, 59], ⟨areaIndex (2, 3, 4), true, ((mkRat (336587) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [27, 31, 61], ⟨areaIndex (3, 4, 8), true, ((mkRat (37797) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [64, 1, 20, 9, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (7933) 31250))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [65, 15, 27, 3, 60, 54, 42], ⟨areaIndex (1, 3, 9), true, ((mkRat (148717) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [27, 9, 58], ⟨areaIndex (0, 3, 9), true, ((mkRat (318291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [35, 18, 8, 2, 9, 65, 63], ⟨areaIndex (3, 4, 5), true, ((mkRat (329723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [40, 28, 62, 11, 9, 68], ⟨areaIndex (3, 4, 6), true, ((mkRat (75851) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [45, 30, 21, 66, 20, 64, 32], ⟨areaIndex (4, 8, 9), true, ((mkRat (59657) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 5, true⟩, [46, 69, 23, 22, 8, 10, 14], ⟨areaIndex (0, 5, 6), true, ((mkRat (15913) 100000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [22, 23, 69], ⟨areaIndex (2, 3, 4), true, ((mkRat (168851) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [27, 31, 70], ⟨areaIndex (3, 4, 8), true, ((mkRat (152657) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [27, 0, 65, 67, 39], ⟨areaIndex (1, 3, 9), true, ((mkRat (75411) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [73, 1, 20, 9, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (255093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [35, 18, 8, 2, 9, 75, 72], ⟨areaIndex (3, 4, 5), true, ((mkRat (330819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [40, 28, 71, 11, 9, 76], ⟨areaIndex (3, 4, 6), true, ((mkRat (151837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [45, 30, 21, 74, 20, 73, 32], ⟨areaIndex (4, 8, 9), true, ((mkRat (119683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 5, true⟩, [46, 77, 23, 22, 8, 10, 14], ⟨areaIndex (0, 5, 6), true, ((mkRat (39787) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [22, 23, 77], ⟨areaIndex (2, 3, 4), true, ((mkRat (337837) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [27, 31, 78], ⟨areaIndex (3, 4, 8), true, ((mkRat (305683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [27, 0, 75, 67, 39], ⟨areaIndex (1, 3, 9), true, ((mkRat (37807) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [81, 1, 20, 9, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (15953) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [35, 18, 8, 2, 9, 83, 80], ⟨areaIndex (3, 4, 5), true, ((mkRat (82739) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [40, 28, 79, 11, 9, 84], ⟨areaIndex (3, 4, 6), true, ((mkRat (75927) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [45, 30, 21, 82, 20, 81, 32], ⟨areaIndex (4, 8, 9), true, ((mkRat (11973) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 1, true⟩, [46, 85, 23, 22, 47, 0, 1], ⟨areaIndex (0, 1, 6), true, ((mkRat (359657) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 5, true⟩, [46, 85, 23, 22, 8, 10, 14], ⟨areaIndex (0, 5, 6), true, ((mkRat (3183) 20000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [22, 23, 85], ⟨areaIndex (2, 3, 4), true, ((mkRat (168927) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [27, 31, 86], ⟨areaIndex (3, 4, 8), true, ((mkRat (30573) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [27, 0, 83, 67, 39], ⟨areaIndex (1, 3, 9), true, ((mkRat (151279) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [90, 1, 20, 9, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (63817) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [35, 18, 8, 2, 9, 92, 89], ⟨areaIndex (3, 4, 5), true, ((mkRat (165487) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [40, 28, 88, 11, 9, 93], ⟨areaIndex (3, 4, 6), true, ((mkRat (9491) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [41, 31, 16, 67, 1, 92, 20], ⟨areaIndex (1, 4, 9), true, ((mkRat (127617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [45, 30, 21, 91, 20, 90, 32], ⟨areaIndex (4, 8, 9), true, ((mkRat (14967) 125000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [22, 23, 94], ⟨areaIndex (2, 3, 4), true, ((mkRat (5279) 15625))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [27, 31, 96], ⟨areaIndex (3, 4, 8), true, ((mkRat (38217) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [98, 1, 20, 9, 43], ⟨areaIndex (1, 3, 4), true, ((mkRat (25527) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [27, 1, 95, 9, 44], ⟨areaIndex (0, 4, 9), true, ((mkRat (265113) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 3, 9⟩), [97, 95, 27, 17, 44], ⟨areaIndex (2, 4, 9), true, ((mkRat (25963) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [35, 18, 8, 2, 9, 99, 97], ⟨areaIndex (3, 4, 5), true, ((mkRat (10343) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 4, 9, true⟩, [35, 18, 8, 2, 100, 95, 101], ⟨areaIndex (4, 5, 9), true, ((mkRat (3553) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [40, 28, 88, 11, 9, 102], ⟨areaIndex (3, 4, 6), true, ((mkRat (151857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [40, 28, 88, 11, 100, 27, 103], ⟨areaIndex (4, 6, 9), true, ((mkRat (481) 4000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [22, 23, 104], ⟨areaIndex (2, 3, 4), true, ((mkRat (337857) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [33, 105, 34], ⟨areaIndex (4, 6, 7), true, ((mkRat (49) 160))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [98, 11, 104, 12, 39], ⟨areaIndex (3, 6, 8), true, ((mkRat (68907) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [106, 38, 39], ⟨areaIndex (0, 2, 4), false, ((mkRat (213891) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 109 (0, 2, 4) true, [((mkRat (213891) 250000), []), (-1, [1])]⟩,
    ⟨.endpoint 106 (2, 3, 4) true, [((mkRat (662143) 1000000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 18 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 87 (0, 1, 6) false, [((mkRat (-359657) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 28 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 11 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 14 (0, 4, 5) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 23 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 107 (4, 6, 7) true, [((mkRat (-49) 160), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 108 (3, 6, 8) false, [((mkRat (-68907) 500000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 6 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 12 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 29 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 25 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 98 (3, 4, 8) false, [((mkRat (-163217) 125000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 32 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 20 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 96 (4, 8, 9) false, [((mkRat (-14967) 125000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 27 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 31 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 19 (1, 4, 5) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩],
    [⟨0, 1, false, ((mkRat (213891) 250000))⟩,
    ⟨1, 1, false, ((mkRat (197169) 250000))⟩,
    ⟨2, 5, false, ((mkRat (382081) 500000))⟩,
    ⟨3, 6, true, ((mkRat (359657) 1000000))⟩,
    ⟨4, 7, false, ((mkRat (68551) 125000))⟩,
    ⟨5, 7, true, ((mkRat (130339) 1000000))⟩,
    ⟨6, 4, false, ((mkRat (209003) 1000000))⟩,
    ⟨7, 6, true, ((mkRat (207587) 500000))⟩,
    ⟨8, 7, false, ((mkRat (27287) 50000))⟩,
    ⟨9, 6, false, ((mkRat (438129) 500000))⟩,
    ⟨10, 2, true, ((mkRat (117919) 1000000))⟩,
    ⟨11, 11, true, ((mkRat (767127) 1000000))⟩,
    ⟨12, 10, false, ((mkRat (435939) 500000))⟩,
    ⟨13, 9, true, ((mkRat (504881) 1000000))⟩,
    ⟨14, 10, true, ((mkRat (625607) 1000000))⟩,
    ⟨15, 9, false, ((mkRat (843139) 1000000))⟩,
    ⟨16, 0, false, ((mkRat (249493) 250000))⟩,
    ⟨17, 4, true, ((mkRat (23297) 250000))⟩,
    ⟨2, 5, false, ((mkRat (152427) 200000))⟩,
    ⟨18, 13, false, ((mkRat (798043) 1000000))⟩,
    ⟨19, 12, true, ((mkRat (549509) 1000000))⟩,
    ⟨19, 13, true, ((mkRat (21373) 50000))⟩,
    ⟨20, 12, false, ((mkRat (849607) 1000000))⟩,
    ⟨4, 7, false, ((mkRat (510623) 1000000))⟩,
    ⟨5, 7, true, ((mkRat (35489) 250000))⟩,
    ⟨6, 4, false, ((mkRat (104101) 500000))⟩,
    ⟨6, 5, true, ((mkRat (94223) 200000))⟩,
    ⟨7, 6, true, ((mkRat (209393) 500000))⟩,
    ⟨9, 6, false, ((mkRat (869617) 1000000))⟩,
    ⟨21, 3, false, ((mkRat (19277) 50000))⟩,
    ⟨22, 8, true, ((mkRat (810807) 1000000))⟩,
    ⟨22, 11, true, ((mkRat (768539) 1000000))⟩,
    ⟨23, 0, true, ((mkRat (36183) 50000))⟩,
    ⟨23, 3, true, ((mkRat (139783) 500000))⟩,
    ⟨1, 1, false, ((mkRat (788489) 1000000))⟩,
    ⟨12, 10, false, ((mkRat (217941) 250000))⟩,
    ⟨13, 9, true, ((mkRat (101037) 200000))⟩,
    ⟨14, 10, true, ((mkRat (626173) 1000000))⟩,
    ⟨15, 9, false, ((mkRat (421479) 500000))⟩,
    ⟨16, 0, false, ((mkRat (496131) 500000))⟩,
    ⟨17, 4, true, ((mkRat (3749) 40000))⟩,
    ⟨2, 5, false, ((mkRat (756369) 1000000))⟩,
    ⟨24, 5, false, ((mkRat (755221) 1000000))⟩,
    ⟨18, 13, false, ((mkRat (797811) 1000000))⟩,
    ⟨19, 12, true, ((mkRat (110027) 200000))⟩,
    ⟨19, 13, true, ((mkRat (86229) 200000))⟩,
    ⟨20, 12, false, ((mkRat (106129) 125000))⟩,
    ⟨4, 7, false, ((mkRat (251469) 500000))⟩,
    ⟨5, 7, true, ((mkRat (71191) 500000))⟩,
    ⟨6, 4, false, ((mkRat (24771) 125000))⟩,
    ⟨6, 5, true, ((mkRat (3027) 6250))⟩,
    ⟨7, 6, true, ((mkRat (209903) 500000))⟩,
    ⟨9, 6, false, ((mkRat (34773) 40000))⟩,
    ⟨21, 2, false, ((mkRat (247671) 1000000))⟩,
    ⟨22, 8, true, ((mkRat (40571) 50000))⟩,
    ⟨22, 11, true, ((mkRat (769107) 1000000))⟩],
    [((mkRat (36183) 50000), (mkRat (496131) 500000)), ((mkRat (74921) 200000), (mkRat (788489) 1000000)), ((mkRat (117919) 1000000), (mkRat (247671) 1000000)), ((mkRat (139783) 500000), (mkRat (19277) 50000)), ((mkRat (3749) 40000), (mkRat (24771) 125000)), ((mkRat (3027) 6250), (mkRat (755221) 1000000)), ((mkRat (209903) 500000), (mkRat (34773) 40000)), ((mkRat (71191) 500000), (mkRat (251469) 500000)), ((mkRat (40571) 50000), 1), ((mkRat (101037) 200000), (mkRat (421479) 500000)), ((mkRat (626173) 1000000), (mkRat (217941) 250000)), ((mkRat (769107) 1000000), 1), ((mkRat (110027) 200000), (mkRat (106129) 125000)), ((mkRat (86229) 200000), (mkRat (797811) 1000000))]⟩⟩

def bittt_node_rmpppppppmmmStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-27608049441) 125000000000)),
    .box (0, 4, 6) false ((mkRat (-5647582087) 25000000000)),
    .box (0, 4, 9) false ((mkRat (-12127347353) 50000000000)),
    .box (0, 5, 7) false ((mkRat (-14121227091) 62500000000)),
    .box (0, 5, 8) false ((mkRat (-656875671) 6250000000)),
    .box (0, 5, 9) false ((mkRat (-13542596619) 125000000000)),
    .box (1, 2, 9) true ((mkRat (-103443473157) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (374278769) 5000000000)),
    .box (1, 5, 8) true ((mkRat (23254223529) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (5297713217) 62500000000)),
    .box (1, 6, 7) true ((mkRat (5276186589) 200000000000)),
    .box (1, 6, 8) true ((mkRat (-112407256677) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (67705769937) 1000000000000)),
    .box (2, 4, 5) true ((mkRat (-104661551381) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (12924910679) 200000000000)),
    .box (2, 5, 7) false ((mkRat (-60138313329) 200000000000)),
    .box (2, 5, 8) false ((mkRat (-257538345519) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-74504001311) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-59396297507) 250000000000)),
    .box (3, 5, 8) false ((mkRat (-114184088451) 500000000000)),
    .box (3, 5, 9) false ((mkRat (40606828191) 500000000000)),
    .box (3, 6, 8) false ((mkRat (58836505813) 1000000000000)),
    .box (4, 5, 6) true ((mkRat (-18696914909) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-4177242317) 31250000000)),
    .box (4, 5, 9) true ((mkRat (-78173956813) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (5539062043) 200000000000)),
    .box (5, 6, 7) true ((mkRat (1637544667) 125000000000)),
    .box (5, 6, 8) true ((mkRat (-25289305389) 500000000000)),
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
   ⟨[(.floor (0, 1, 3) false, ((mkRat (36183) 50000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 8) false, ((mkRat (22656817659) 50000000000))),
    (.floor (0, 1, 9) false, ((mkRat (3981106941) 10000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (74921) 200000))),
    (.floor (0, 2, 5) true, ((mkRat (226785867) 1250000000))),
    (.floor (0, 3, 4) true, ((mkRat (45225646133) 50000000000))),
    (.floor (0, 3, 5) true, ((mkRat (54404941659) 125000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (140150705891) 500000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (59396297507) 250000000000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (391193836059) 500000000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (496131) 500000))),
    (.cap (0, 1, 7) false .box, ((mkRat (496131) 500000))),
    (.cap (0, 2, 4) true .box, ((mkRat (788489) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (483516928423) 500000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (29766761669) 40000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (85876745029) 100000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (328373916219) 500000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (725039) 1000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (648933404169) 1000000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (261183302019) 500000000000)))], #[⟨.relation (.fan (0, 4, 7) 9), [37, 30, 13], ⟨areaIndex (0, 4, 9), false, ((mkRat (10512) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [21, 10, 25, 8, 36], ⟨areaIndex (3, 4, 6), true, ((mkRat (142729) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [24, 11, 28, 8, 41], ⟨areaIndex (0, 3, 9), true, ((mkRat (17787) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [23, 1, 17, 8, 38], ⟨areaIndex (1, 3, 4), true, ((mkRat (24661) 100000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 5), [14, 9, 16, 5, 15, 8, 32], ⟨areaIndex (2, 4, 5), true, ((mkRat (216441) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 5 6), [9, 20, 25, 6, 10, 46, 40], ⟨areaIndex (0, 5, 6), true, ((mkRat (147079) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [1, 28, 17, 44, 3, 24, 38], ⟨areaIndex (1, 3, 9), true, ((mkRat (5759) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [24, 8, 42], ⟨areaIndex (0, 3, 9), true, ((mkRat (40593) 125000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [19, 20, 43], ⟨areaIndex (2, 3, 4), true, ((mkRat (328729) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [31, 15, 7, 2, 8, 45, 50], ⟨areaIndex (3, 4, 5), true, ((mkRat (167287) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 4, false⟩, [33, 18, 13, 4, 1, 37], ⟨areaIndex (0, 4, 9), false, ((mkRat (335821) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [36, 25, 47, 10, 8, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (3097) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [39, 27, 18, 48, 17, 23, 29], ⟨areaIndex (4, 8, 9), true, ((mkRat (58429) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 5, true⟩, [40, 53, 20, 19, 7, 9, 12], ⟨areaIndex (0, 5, 6), true, ((mkRat (40787) 250000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [19, 20, 53], ⟨areaIndex (2, 3, 4), true, ((mkRat (6817) 20000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 28, 54], ⟨areaIndex (3, 4, 8), true, ((mkRat (151429) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [24, 0, 45, 49, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (152409) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [57, 1, 17, 8, 38], ⟨areaIndex (1, 3, 4), true, ((mkRat (51349) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 16, 56, 2, 8, 15, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (4933) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [60, 32, 2], ⟨areaIndex (0, 3, 5), false, ((mkRat (370703) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [24, 8, 52], ⟨areaIndex (0, 3, 9), true, ((mkRat (32587) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [31, 15, 7, 2, 8, 59, 56], ⟨areaIndex (3, 4, 5), true, ((mkRat (17187) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [61, 25, 55, 10, 8, 63], ⟨areaIndex (3, 4, 6), true, ((mkRat (156577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [39, 27, 18, 58, 17, 57, 29], ⟨areaIndex (4, 8, 9), true, ((mkRat (59959) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 5, true⟩, [40, 64, 20, 19, 7, 9, 12], ⟨areaIndex (0, 5, 6), true, ((mkRat (163383) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [19, 20, 64], ⟨areaIndex (2, 3, 4), true, ((mkRat (342577) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 28, 65], ⟨areaIndex (3, 4, 8), true, ((mkRat (152959) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [24, 0, 59, 62, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (9757) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [68, 1, 17, 8, 38], ⟨areaIndex (1, 3, 4), true, ((mkRat (51609) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 16, 67, 2, 8, 15, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (158059) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [71, 32, 2], ⟨areaIndex (0, 3, 5), false, ((mkRat (741203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [31, 15, 7, 2, 8, 70, 67], ⟨areaIndex (3, 4, 5), true, ((mkRat (43117) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [72, 25, 66, 10, 8, 73], ⟨areaIndex (3, 4, 6), true, ((mkRat (15677) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [39, 27, 18, 69, 17, 68, 29], ⟨areaIndex (4, 8, 9), true, ((mkRat (12031) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 5, true⟩, [40, 74, 20, 19, 7, 9, 12], ⟨areaIndex (0, 5, 6), true, ((mkRat (163409) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [19, 20, 74], ⟨areaIndex (2, 3, 4), true, ((mkRat (34277) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 28, 75], ⟨areaIndex (3, 4, 8), true, ((mkRat (30631) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [24, 0, 70, 62, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (3131) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [78, 1, 17, 8, 38], ⟨areaIndex (1, 3, 4), true, ((mkRat (64553) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 16, 77, 2, 8, 15, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (79041) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [81, 32, 2], ⟨areaIndex (0, 3, 5), false, ((mkRat (37059) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [31, 15, 7, 2, 8, 80, 77], ⟨areaIndex (3, 4, 5), true, ((mkRat (172543) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [82, 25, 76, 10, 8, 83], ⟨areaIndex (3, 4, 6), true, ((mkRat (78397) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [39, 27, 18, 79, 17, 78, 29], ⟨areaIndex (4, 8, 9), true, ((mkRat (120361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 4), 6, 0, 5, true⟩, [40, 84, 20, 19, 7, 9, 12], ⟨areaIndex (0, 5, 6), true, ((mkRat (163413) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [19, 20, 84], ⟨areaIndex (2, 3, 4), true, ((mkRat (171397) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 28, 85], ⟨areaIndex (3, 4, 8), true, ((mkRat (306361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [24, 0, 80, 62, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (78303) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [88, 1, 17, 8, 38], ⟨areaIndex (1, 3, 4), true, ((mkRat (258233) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [5, 16, 87, 2, 8, 15, 34], ⟨areaIndex (1, 3, 5), true, ((mkRat (31617) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [91, 32, 2], ⟨areaIndex (0, 3, 5), false, ((mkRat (741177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [31, 15, 7, 2, 8, 90, 87], ⟨areaIndex (3, 4, 5), true, ((mkRat (69021) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [92, 25, 86, 10, 8, 93], ⟨areaIndex (3, 4, 6), true, ((mkRat (156797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [39, 27, 18, 89, 17, 88, 29], ⟨areaIndex (4, 8, 9), true, ((mkRat (120367) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 3, 4) 6), [19, 20, 94], ⟨areaIndex (2, 3, 4), true, ((mkRat (342797) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 28, 95], ⟨areaIndex (3, 4, 8), true, ((mkRat (306367) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [24, 0, 90, 62, 35], ⟨areaIndex (1, 3, 9), true, ((mkRat (156613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 6, 8⟩), [97, 10, 94, 11, 35], ⟨areaIndex (3, 6, 8), true, ((mkRat (14199) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [39, 27, 18, 98, 17, 97, 29], ⟨areaIndex (4, 8, 9), true, ((mkRat (7523) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [24, 28, 100], ⟨areaIndex (3, 4, 8), true, ((mkRat (4787) 15625))⟩⟩]⟩,
   ⟨[⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 96 (2, 3, 4) true, [((mkRat (657203) 1000000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 26 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 22 (3, 4, 7) false, [((mkRat (-1279) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 101 (3, 4, 8) false, [((mkRat (-20412) 15625), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 29 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 17 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 15 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    ⟨.endpoint 100 (4, 8, 9) false, [((mkRat (-7523) 62500), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 24 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 28 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 25 (3, 5, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [2, 6]), (1, [4, 7]), (1, [5]), (-1, [5, 6]), (-1, [7])]⟩,
    ⟨.endpoint 10 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 12 (0, 4, 5) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 20 (2, 4, 6) false, [((mkRat (-93) 1000), []), (-1, [1]), (1, [1, 7]), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 99 (3, 6, 8) false, [((mkRat (-14199) 100000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (3, 7, 8, 4) [9] false), [((mkRat (-1449) 1000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 11]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (1, [10])]⟩],
    [⟨0, 1, true, ((mkRat (187749) 500000))⟩,
    ⟨0, 2, true, ((mkRat (117947) 1000000))⟩,
    ⟨1, 3, true, ((mkRat (11247) 40000))⟩,
    ⟨2, 1, false, ((mkRat (390497) 500000))⟩,
    ⟨3, 10, false, ((mkRat (871727) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (3163) 6250))⟩,
    ⟨5, 10, true, ((mkRat (62851) 100000))⟩,
    ⟨6, 9, false, ((mkRat (842521) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (991811) 1000000))⟩,
    ⟨8, 4, true, ((mkRat (93767) 1000000))⟩,
    ⟨9, 5, false, ((mkRat (150731) 200000))⟩,
    ⟨10, 13, false, ((mkRat (398089) 500000))⟩,
    ⟨11, 12, true, ((mkRat (276357) 500000))⟩,
    ⟨11, 13, true, ((mkRat (216287) 500000))⟩,
    ⟨12, 12, false, ((mkRat (84881) 100000))⟩,
    ⟨13, 7, false, ((mkRat (49781) 100000))⟩,
    ⟨14, 7, true, ((mkRat (71257) 500000))⟩,
    ⟨15, 4, false, ((mkRat (39513) 200000))⟩,
    ⟨15, 5, true, ((mkRat (484429) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (421543) 1000000))⟩,
    ⟨17, 6, false, ((mkRat (107899) 125000))⟩,
    ⟨18, 2, false, ((mkRat (245987) 1000000))⟩,
    ⟨18, 3, false, ((mkRat (4819) 12500))⟩,
    ⟨19, 8, true, ((mkRat (203279) 250000))⟩,
    ⟨19, 11, true, ((mkRat (770679) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (94517) 250000))⟩,
    ⟨0, 2, true, ((mkRat (119079) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (723697) 1000000))⟩,
    ⟨1, 3, true, ((mkRat (281303) 1000000))⟩,
    ⟨2, 1, false, ((mkRat (194959) 250000))⟩,
    ⟨3, 10, false, ((mkRat (108931) 125000))⟩,
    ⟨4, 9, true, ((mkRat (507281) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (157271) 250000))⟩,
    ⟨6, 9, false, ((mkRat (210603) 250000))⟩,
    ⟨7, 0, false, ((mkRat (19811) 20000))⟩,
    ⟨8, 4, true, ((mkRat (93887) 1000000))⟩,
    ⟨9, 5, false, ((mkRat (752039) 1000000))⟩,
    ⟨10, 13, false, ((mkRat (796037) 1000000))⟩,
    ⟨11, 12, true, ((mkRat (138319) 250000))⟩,
    ⟨11, 13, true, ((mkRat (108449) 250000))⟩,
    ⟨12, 12, false, ((mkRat (848503) 1000000))⟩,
    ⟨13, 7, false, ((mkRat (123723) 250000))⟩,
    ⟨14, 7, true, ((mkRat (35799) 250000))⟩,
    ⟨15, 4, false, ((mkRat (196927) 1000000))⟩,
    ⟨15, 5, true, ((mkRat (242383) 500000))⟩,
    ⟨16, 6, true, ((mkRat (423179) 1000000))⟩,
    ⟨17, 6, false, ((mkRat (862253) 1000000))⟩,
    ⟨18, 2, false, ((mkRat (61463) 250000))⟩,
    ⟨18, 3, false, ((mkRat (384731) 1000000))⟩,
    ⟨19, 8, true, ((mkRat (813993) 1000000))⟩,
    ⟨19, 11, true, ((mkRat (96501) 125000))⟩,
    ⟨0, 1, true, ((mkRat (94569) 250000))⟩,
    ⟨0, 2, true, ((mkRat (23851) 200000))⟩,
    ⟨1, 0, true, ((mkRat (362591) 500000))⟩,
    ⟨1, 3, true, ((mkRat (281661) 1000000))⟩,
    ⟨2, 1, false, ((mkRat (77963) 100000))⟩,
    ⟨3, 10, false, ((mkRat (435699) 500000))⟩,
    ⟨4, 9, true, ((mkRat (507651) 1000000))⟩,
    ⟨5, 10, true, ((mkRat (629511) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (842303) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (494571) 500000))⟩,
    ⟨8, 4, true, ((mkRat (4701) 50000))⟩,
    ⟨9, 5, false, ((mkRat (750569) 1000000))⟩,
    ⟨10, 13, false, ((mkRat (99487) 125000))⟩,
    ⟨11, 12, true, ((mkRat (553721) 1000000))⟩,
    ⟨11, 13, true, ((mkRat (108617) 250000))⟩,
    ⟨12, 12, false, ((mkRat (424191) 500000))⟩,
    ⟨13, 7, false, ((mkRat (492569) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (71733) 500000))⟩,
    ⟨15, 4, false, ((mkRat (24471) 125000))⟩,
    ⟨15, 5, true, ((mkRat (97221) 200000))⟩,
    ⟨16, 6, true, ((mkRat (211843) 500000))⟩,
    ⟨17, 6, false, ((mkRat (862021) 1000000))⟩,
    ⟨18, 2, false, ((mkRat (245477) 1000000))⟩,
    ⟨18, 3, false, ((mkRat (12019) 31250))⟩,
    ⟨19, 8, true, ((mkRat (407241) 500000))⟩,
    ⟨19, 11, true, ((mkRat (38627) 50000))⟩],
    [((mkRat (362591) 500000), (mkRat (494571) 500000)), ((mkRat (94569) 250000), (mkRat (77963) 100000)), ((mkRat (23851) 200000), (mkRat (245477) 1000000)), ((mkRat (281661) 1000000), (mkRat (12019) 31250)), ((mkRat (4701) 50000), (mkRat (24471) 125000)), ((mkRat (97221) 200000), (mkRat (750569) 1000000)), ((mkRat (211843) 500000), (mkRat (862021) 1000000)), ((mkRat (71733) 500000), (mkRat (492569) 1000000)), ((mkRat (407241) 500000), 1), ((mkRat (507651) 1000000), (mkRat (842303) 1000000)), ((mkRat (629511) 1000000), (mkRat (435699) 500000)), ((mkRat (38627) 50000), 1), ((mkRat (553721) 1000000), (mkRat (424191) 500000)), ((mkRat (108617) 250000), (mkRat (99487) 125000))]⟩⟩

def bittt_node_rmpppppppmmmStage0Input : Box := [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (309263) 1000000), (mkRat (54977) 62500)), ((mkRat (125107) 1000000), (mkRat (569329) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (310077) 500000), (mkRat (874319) 1000000)), ((mkRat (47399) 62500), 1), ((mkRat (544587) 1000000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (798871) 1000000))]

def bittt_node_rmpppppppmmmStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))

def bittt_node_rmpppppppmmmStage0SignData1 : List SignStep := (bittt_node_rmpppppppmmmStage0.signs.drop 0).take 8
def bittt_node_rmpppppppmmmStage0Facts1 : List SFact := bittt_node_rmpppppppmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmmStage0Facts0
theorem bittt_node_rmpppppppmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0Facts0 bittt_node_rmpppppppmmmStage0SignData1 = some bittt_node_rmpppppppmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage0SignData2 : List SignStep := (bittt_node_rmpppppppmmmStage0.signs.drop 8).take 8
def bittt_node_rmpppppppmmmStage0Facts2 : List SFact := bittt_node_rmpppppppmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmmStage0Facts1
theorem bittt_node_rmpppppppmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0Facts1 bittt_node_rmpppppppmmmStage0SignData2 = some bittt_node_rmpppppppmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage0SignData3 : List SignStep := (bittt_node_rmpppppppmmmStage0.signs.drop 16).take 8
def bittt_node_rmpppppppmmmStage0Facts3 : List SFact := bittt_node_rmpppppppmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmmStage0Facts2
theorem bittt_node_rmpppppppmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0Facts2 bittt_node_rmpppppppmmmStage0SignData3 = some bittt_node_rmpppppppmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage0SignData4 : List SignStep := (bittt_node_rmpppppppmmmStage0.signs.drop 24).take 8
def bittt_node_rmpppppppmmmStage0Facts4 : List SFact := bittt_node_rmpppppppmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmmStage0Facts3
theorem bittt_node_rmpppppppmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0Facts3 bittt_node_rmpppppppmmmStage0SignData4 = some bittt_node_rmpppppppmmmStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage0SignData5 : List SignStep := (bittt_node_rmpppppppmmmStage0.signs.drop 32).take 8
def bittt_node_rmpppppppmmmStage0Facts5 : List SFact := bittt_node_rmpppppppmmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmmStage0Facts4
theorem bittt_node_rmpppppppmmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0Facts4 bittt_node_rmpppppppmmmStage0SignData5 = some bittt_node_rmpppppppmmmStage0Facts5 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage0SignData6 : List SignStep := (bittt_node_rmpppppppmmmStage0.signs.drop 40).take 1
def bittt_node_rmpppppppmmmStage0Facts6 : List SFact := bittt_node_rmpppppppmmmStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmmStage0Facts5
theorem bittt_node_rmpppppppmmmStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0Facts5 bittt_node_rmpppppppmmmStage0SignData6 = some bittt_node_rmpppppppmmmStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0Facts0 bittt_node_rmpppppppmmmStage0.signs = some bittt_node_rmpppppppmmmStage0Facts6 := by
  let chunks := bittt_node_rmpppppppmmmStage0SignData1 ++ (bittt_node_rmpppppppmmmStage0SignData2 ++ (bittt_node_rmpppppppmmmStage0SignData3 ++ (bittt_node_rmpppppppmmmStage0SignData4 ++ (bittt_node_rmpppppppmmmStage0SignData5 ++ (bittt_node_rmpppppppmmmStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmpppppppmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0Facts0 steps = some bittt_node_rmpppppppmmmStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmpppppppmmmStage0Signs1_checked (replaySigns_compose bittt_node_rmpppppppmmmStage0Signs2_checked (replaySigns_compose bittt_node_rmpppppppmmmStage0Signs3_checked (replaySigns_compose bittt_node_rmpppppppmmmStage0Signs4_checked (replaySigns_compose bittt_node_rmpppppppmmmStage0Signs5_checked (bittt_node_rmpppppppmmmStage0Signs6_checked))))))

theorem bittt_node_rmpppppppmmmStage0Seeds0_checked :
    (listSlice bittt_node_rmpppppppmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage0Seeds1_checked :
    (listSlice bittt_node_rmpppppppmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage0Seeds2_checked :
    (listSlice bittt_node_rmpppppppmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage0Seeds3_checked :
    (listSlice bittt_node_rmpppppppmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage0Seeds4_checked :
    (listSlice bittt_node_rmpppppppmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage0Seeds5_checked :
    (listSlice bittt_node_rmpppppppmmmStage0.area.seeds (40,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage0Seeds_checked : bittt_node_rmpppppppmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmmmStage0Seeds0_checked, bittt_node_rmpppppppmmmStage0Seeds1_checked, bittt_node_rmpppppppmmmStage0Seeds2_checked, bittt_node_rmpppppppmmmStage0Seeds3_checked, bittt_node_rmpppppppmmmStage0Seeds4_checked, bittt_node_rmpppppppmmmStage0Seeds5_checked]

def bittt_node_rmpppppppmmmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (705959) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (218901648843) 500000000000))⟩,
    ⟨19, true, ((mkRat (384456093933) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (74921) 200000))⟩,
    ⟨25, true, ((mkRat (35260744519) 200000000000))⟩,
    ⟨34, true, ((mkRat (901885514973) 1000000000000))⟩,
    ⟨35, true, ((mkRat (52337601589) 125000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (27766295911) 125000000000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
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
    ⟨17, false, (1)⟩,
    ⟨23, false, ((mkRat (222386493797) 1000000000000))⟩,
    ⟨34, false, ((mkRat (48551711) 50000000))⟩,
    ⟨35, false, ((mkRat (37751287) 50000000))⟩,
    ⟨38, false, ((mkRat (23390390293) 25000000000))⟩,
    ⟨47, false, ((mkRat (431535911) 500000000))⟩,
    ⟨48, false, ((mkRat (82841233) 125000000))⟩,
    ⟨134, false, ((mkRat (532010547773) 1000000000000))⟩,
    ⟨137, false, ((mkRat (739967) 1000000))⟩,
    ⟨234, false, ((mkRat (129825998581) 200000000000))⟩,
    ⟨12, true, ((mkRat (362303) 1000000))⟩,
    ⟨49, false, ((mkRat (42317) 62500))⟩,
    ⟨346, true, ((mkRat (2769) 20000))⟩,
    ⟨134, true, ((mkRat (48803) 200000))⟩,
    ⟨245, true, ((mkRat (209341) 1000000))⟩,
    ⟨56, true, ((mkRat (143647) 1000000))⟩,
    ⟨139, true, ((mkRat (139739) 1000000))⟩,
    ⟨37, true, ((mkRat (317813) 1000000))⟩,
    ⟨39, true, ((mkRat (317813) 1000000))⟩,
    ⟨234, true, ((mkRat (6489) 20000))⟩,
    ⟨345, true, ((mkRat (160333) 500000))⟩,
    ⟨49, false, ((mkRat (338297) 500000))⟩,
    ⟨346, true, ((mkRat (150587) 1000000))⟩,
    ⟨149, true, ((mkRat (126499) 1000000))⟩,
    ⟨489, true, ((mkRat (14547) 125000))⟩,
    ⟨56, true, ((mkRat (158987) 1000000))⟩,
    ⟨234, true, ((mkRat (336587) 1000000))⟩,
    ⟨348, true, ((mkRat (37797) 125000))⟩,
    ⟨134, true, ((mkRat (7933) 31250))⟩,
    ⟨139, true, ((mkRat (148717) 1000000))⟩,
    ⟨39, true, ((mkRat (318291) 1000000))⟩,
    ⟨345, true, ((mkRat (329723) 1000000))⟩,
    ⟨346, true, ((mkRat (75851) 500000))⟩,
    ⟨489, true, ((mkRat (59657) 500000))⟩,
    ⟨56, true, ((mkRat (15913) 100000))⟩,
    ⟨234, true, ((mkRat (168851) 500000))⟩,
    ⟨348, true, ((mkRat (152657) 500000))⟩,
    ⟨139, true, ((mkRat (75411) 500000))⟩,
    ⟨134, true, ((mkRat (255093) 1000000))⟩,
    ⟨345, true, ((mkRat (330819) 1000000))⟩,
    ⟨346, true, ((mkRat (151837) 1000000))⟩,
    ⟨489, true, ((mkRat (119683) 1000000))⟩,
    ⟨56, true, ((mkRat (39787) 250000))⟩,
    ⟨234, true, ((mkRat (337837) 1000000))⟩,
    ⟨348, true, ((mkRat (305683) 1000000))⟩,
    ⟨139, true, ((mkRat (37807) 250000))⟩,
    ⟨134, true, ((mkRat (15953) 62500))⟩,
    ⟨345, true, ((mkRat (82739) 250000))⟩,
    ⟨346, true, ((mkRat (75927) 500000))⟩,
    ⟨489, true, ((mkRat (11973) 100000))⟩,
    ⟨16, true, ((mkRat (359657) 1000000))⟩,
    ⟨56, true, ((mkRat (3183) 20000))⟩,
    ⟨234, true, ((mkRat (168927) 500000))⟩,
    ⟨348, true, ((mkRat (30573) 100000))⟩,
    ⟨139, true, ((mkRat (151279) 1000000))⟩,
    ⟨134, true, ((mkRat (63817) 250000))⟩,
    ⟨345, true, ((mkRat (165487) 500000))⟩,
    ⟨346, true, ((mkRat (9491) 62500))⟩,
    ⟨149, true, ((mkRat (127617) 1000000))⟩,
    ⟨489, true, ((mkRat (14967) 125000))⟩,
    ⟨234, true, ((mkRat (5279) 15625))⟩,
    ⟨348, true, ((mkRat (38217) 125000))⟩,
    ⟨134, true, ((mkRat (25527) 100000))⟩,
    ⟨49, true, ((mkRat (265113) 1000000))⟩,
    ⟨249, true, ((mkRat (25963) 200000))⟩,
    ⟨345, true, ((mkRat (10343) 31250))⟩,
    ⟨459, true, ((mkRat (3553) 25000))⟩,
    ⟨346, true, ((mkRat (151857) 1000000))⟩,
    ⟨469, true, ((mkRat (481) 4000))⟩,
    ⟨234, true, ((mkRat (337857) 1000000))⟩,
    ⟨467, true, ((mkRat (49) 160))⟩,
    ⟨368, true, ((mkRat (68907) 500000))⟩,
    ⟨24, false, ((mkRat (213891) 250000))⟩]
theorem bittt_node_rmpppppppmmmStage0Records_eq : bittt_node_rmpppppppmmmStage0Records = bittt_node_rmpppppppmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppppppmmmStage0Area0_checked :
    bittt_node_rmpppppppmmmStage0.area.checkSlice .bittt bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0Facts6 bittt_node_rmpppppppmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage0Area1_checked :
    bittt_node_rmpppppppmmmStage0.area.checkSlice .bittt bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0Facts6 bittt_node_rmpppppppmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage0Area2_checked :
    bittt_node_rmpppppppmmmStage0.area.checkSlice .bittt bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0Facts6 bittt_node_rmpppppppmmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage0Area3_checked :
    bittt_node_rmpppppppmmmStage0.area.checkSlice .bittt bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0Facts6 bittt_node_rmpppppppmmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage0Area4_checked :
    bittt_node_rmpppppppmmmStage0.area.checkSlice .bittt bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0Facts6 bittt_node_rmpppppppmmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage0Area5_checked :
    bittt_node_rmpppppppmmmStage0.area.checkSlice .bittt bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0Facts6 bittt_node_rmpppppppmmmStage0Records (60,3) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage0Area_checked :
    bittt_node_rmpppppppmmmStage0.area.check .bittt bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppppppmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 3)] bittt_node_rmpppppppmmmStage0Records_eq (by decide +kernel) bittt_node_rmpppppppmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmmmStage0Area0_checked, bittt_node_rmpppppppmmmStage0Area1_checked, bittt_node_rmpppppppmmmStage0Area2_checked, bittt_node_rmpppppppmmmStage0Area3_checked, bittt_node_rmpppppppmmmStage0Area4_checked, bittt_node_rmpppppppmmmStage0Area5_checked]

theorem bittt_node_rmpppppppmmmStage0Factors0_checked :
    (listSlice bittt_node_rmpppppppmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0Facts6 bittt_node_rmpppppppmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage0Factors1_checked :
    (listSlice bittt_node_rmpppppppmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0Facts6 bittt_node_rmpppppppmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage0Factors2_checked :
    (listSlice bittt_node_rmpppppppmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0Facts6 bittt_node_rmpppppppmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage0Factors3_checked :
    (listSlice bittt_node_rmpppppppmmmStage0.coordinate.factors (24,1)).all (CoordinateFactor.check .bittt bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0Facts6 bittt_node_rmpppppppmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage0Factors_checked : bittt_node_rmpppppppmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0Facts6 bittt_node_rmpppppppmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmmmStage0Factors0_checked, bittt_node_rmpppppppmmmStage0Factors1_checked, bittt_node_rmpppppppmmmStage0Factors2_checked, bittt_node_rmpppppppmmmStage0Factors3_checked]

def bittt_node_rmpppppppmmmStage0CutData1 : List Cut := (bittt_node_rmpppppppmmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppppppmmmStage0CutBox1 : Box := [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (197169) 250000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (382081) 500000)), ((mkRat (359657) 1000000), (mkRat (54977) 62500)), ((mkRat (125107) 1000000), (mkRat (68551) 125000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (310077) 500000), (mkRat (874319) 1000000)), ((mkRat (47399) 62500), 1), ((mkRat (544587) 1000000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (798871) 1000000))]
theorem bittt_node_rmpppppppmmmStage0Cut1_checked : fastRefineBox (bittt_node_rmpppppppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0CutData1 = some bittt_node_rmpppppppmmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage0CutData2 : List Cut := (bittt_node_rmpppppppmmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmpppppppmmmStage0CutBox2 : Box := [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (197169) 250000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (209003) 1000000)), ((mkRat (470639) 1000000), (mkRat (382081) 500000)), ((mkRat (207587) 500000), (mkRat (438129) 500000)), ((mkRat (130339) 1000000), (mkRat (27287) 50000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (310077) 500000), (mkRat (874319) 1000000)), ((mkRat (47399) 62500), 1), ((mkRat (544587) 1000000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (798871) 1000000))]
theorem bittt_node_rmpppppppmmmStage0Cut2_checked : fastRefineBox (bittt_node_rmpppppppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage0CutBox1 bittt_node_rmpppppppmmmStage0CutData2 = some bittt_node_rmpppppppmmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage0CutData3 : List Cut := (bittt_node_rmpppppppmmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmpppppppmmmStage0CutBox3 : Box := [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (197169) 250000)), ((mkRat (117919) 1000000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (209003) 1000000)), ((mkRat (470639) 1000000), (mkRat (382081) 500000)), ((mkRat (207587) 500000), (mkRat (438129) 500000)), ((mkRat (130339) 1000000), (mkRat (27287) 50000)), ((mkRat (400961) 500000), 1), ((mkRat (504881) 1000000), (mkRat (843787) 1000000)), ((mkRat (625607) 1000000), (mkRat (435939) 500000)), ((mkRat (767127) 1000000), 1), ((mkRat (544587) 1000000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (798871) 1000000))]
theorem bittt_node_rmpppppppmmmStage0Cut3_checked : fastRefineBox (bittt_node_rmpppppppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage0CutBox2 bittt_node_rmpppppppmmmStage0CutData3 = some bittt_node_rmpppppppmmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage0CutData4 : List Cut := (bittt_node_rmpppppppmmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmpppppppmmmStage0CutBox4 : Box := [((mkRat (705959) 1000000), (mkRat (249493) 250000)), ((mkRat (74921) 200000), (mkRat (197169) 250000)), ((mkRat (117919) 1000000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (23297) 250000), (mkRat (209003) 1000000)), ((mkRat (470639) 1000000), (mkRat (152427) 200000)), ((mkRat (207587) 500000), (mkRat (438129) 500000)), ((mkRat (130339) 1000000), (mkRat (27287) 50000)), ((mkRat (400961) 500000), 1), ((mkRat (504881) 1000000), (mkRat (843139) 1000000)), ((mkRat (625607) 1000000), (mkRat (435939) 500000)), ((mkRat (767127) 1000000), 1), ((mkRat (544587) 1000000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (798043) 1000000))]
theorem bittt_node_rmpppppppmmmStage0Cut4_checked : fastRefineBox (bittt_node_rmpppppppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage0CutBox3 bittt_node_rmpppppppmmmStage0CutData4 = some bittt_node_rmpppppppmmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage0CutData5 : List Cut := (bittt_node_rmpppppppmmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmpppppppmmmStage0CutBox5 : Box := [((mkRat (705959) 1000000), (mkRat (249493) 250000)), ((mkRat (74921) 200000), (mkRat (197169) 250000)), ((mkRat (117919) 1000000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (23297) 250000), (mkRat (209003) 1000000)), ((mkRat (470639) 1000000), (mkRat (152427) 200000)), ((mkRat (207587) 500000), (mkRat (438129) 500000)), ((mkRat (35489) 250000), (mkRat (510623) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (504881) 1000000), (mkRat (843139) 1000000)), ((mkRat (625607) 1000000), (mkRat (435939) 500000)), ((mkRat (767127) 1000000), 1), ((mkRat (549509) 1000000), (mkRat (849607) 1000000)), ((mkRat (21373) 50000), (mkRat (798043) 1000000))]
theorem bittt_node_rmpppppppmmmStage0Cut5_checked : fastRefineBox (bittt_node_rmpppppppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage0CutBox4 bittt_node_rmpppppppmmmStage0CutData5 = some bittt_node_rmpppppppmmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage0CutData6 : List Cut := (bittt_node_rmpppppppmmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmpppppppmmmStage0CutBox6 : Box := [((mkRat (705959) 1000000), (mkRat (249493) 250000)), ((mkRat (74921) 200000), (mkRat (197169) 250000)), ((mkRat (117919) 1000000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (19277) 50000)), ((mkRat (23297) 250000), (mkRat (104101) 500000)), ((mkRat (94223) 200000), (mkRat (152427) 200000)), ((mkRat (209393) 500000), (mkRat (869617) 1000000)), ((mkRat (35489) 250000), (mkRat (510623) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (504881) 1000000), (mkRat (843139) 1000000)), ((mkRat (625607) 1000000), (mkRat (435939) 500000)), ((mkRat (767127) 1000000), 1), ((mkRat (549509) 1000000), (mkRat (849607) 1000000)), ((mkRat (21373) 50000), (mkRat (798043) 1000000))]
theorem bittt_node_rmpppppppmmmStage0Cut6_checked : fastRefineBox (bittt_node_rmpppppppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage0CutBox5 bittt_node_rmpppppppmmmStage0CutData6 = some bittt_node_rmpppppppmmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage0CutData7 : List Cut := (bittt_node_rmpppppppmmmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmpppppppmmmStage0CutBox7 : Box := [((mkRat (36183) 50000), (mkRat (249493) 250000)), ((mkRat (74921) 200000), (mkRat (788489) 1000000)), ((mkRat (117919) 1000000), (mkRat (248261) 1000000)), ((mkRat (139783) 500000), (mkRat (19277) 50000)), ((mkRat (23297) 250000), (mkRat (104101) 500000)), ((mkRat (94223) 200000), (mkRat (152427) 200000)), ((mkRat (209393) 500000), (mkRat (869617) 1000000)), ((mkRat (35489) 250000), (mkRat (510623) 1000000)), ((mkRat (810807) 1000000), 1), ((mkRat (504881) 1000000), (mkRat (843139) 1000000)), ((mkRat (625607) 1000000), (mkRat (435939) 500000)), ((mkRat (768539) 1000000), 1), ((mkRat (549509) 1000000), (mkRat (849607) 1000000)), ((mkRat (21373) 50000), (mkRat (798043) 1000000))]
theorem bittt_node_rmpppppppmmmStage0Cut7_checked : fastRefineBox (bittt_node_rmpppppppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage0CutBox6 bittt_node_rmpppppppmmmStage0CutData7 = some bittt_node_rmpppppppmmmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage0CutData8 : List Cut := (bittt_node_rmpppppppmmmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmpppppppmmmStage0CutBox8 : Box := [((mkRat (36183) 50000), (mkRat (496131) 500000)), ((mkRat (74921) 200000), (mkRat (788489) 1000000)), ((mkRat (117919) 1000000), (mkRat (248261) 1000000)), ((mkRat (139783) 500000), (mkRat (19277) 50000)), ((mkRat (23297) 250000), (mkRat (104101) 500000)), ((mkRat (94223) 200000), (mkRat (152427) 200000)), ((mkRat (209393) 500000), (mkRat (869617) 1000000)), ((mkRat (35489) 250000), (mkRat (510623) 1000000)), ((mkRat (810807) 1000000), 1), ((mkRat (101037) 200000), (mkRat (421479) 500000)), ((mkRat (626173) 1000000), (mkRat (217941) 250000)), ((mkRat (768539) 1000000), 1), ((mkRat (549509) 1000000), (mkRat (849607) 1000000)), ((mkRat (21373) 50000), (mkRat (798043) 1000000))]
theorem bittt_node_rmpppppppmmmStage0Cut8_checked : fastRefineBox (bittt_node_rmpppppppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage0CutBox7 bittt_node_rmpppppppmmmStage0CutData8 = some bittt_node_rmpppppppmmmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage0CutData9 : List Cut := (bittt_node_rmpppppppmmmStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmpppppppmmmStage0CutBox9 : Box := [((mkRat (36183) 50000), (mkRat (496131) 500000)), ((mkRat (74921) 200000), (mkRat (788489) 1000000)), ((mkRat (117919) 1000000), (mkRat (248261) 1000000)), ((mkRat (139783) 500000), (mkRat (19277) 50000)), ((mkRat (3749) 40000), (mkRat (104101) 500000)), ((mkRat (94223) 200000), (mkRat (755221) 1000000)), ((mkRat (209393) 500000), (mkRat (869617) 1000000)), ((mkRat (35489) 250000), (mkRat (510623) 1000000)), ((mkRat (810807) 1000000), 1), ((mkRat (101037) 200000), (mkRat (421479) 500000)), ((mkRat (626173) 1000000), (mkRat (217941) 250000)), ((mkRat (768539) 1000000), 1), ((mkRat (110027) 200000), (mkRat (849607) 1000000)), ((mkRat (21373) 50000), (mkRat (797811) 1000000))]
theorem bittt_node_rmpppppppmmmStage0Cut9_checked : fastRefineBox (bittt_node_rmpppppppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage0CutBox8 bittt_node_rmpppppppmmmStage0CutData9 = some bittt_node_rmpppppppmmmStage0CutBox9 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage0CutData10 : List Cut := (bittt_node_rmpppppppmmmStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmpppppppmmmStage0CutBox10 : Box := [((mkRat (36183) 50000), (mkRat (496131) 500000)), ((mkRat (74921) 200000), (mkRat (788489) 1000000)), ((mkRat (117919) 1000000), (mkRat (248261) 1000000)), ((mkRat (139783) 500000), (mkRat (19277) 50000)), ((mkRat (3749) 40000), (mkRat (24771) 125000)), ((mkRat (94223) 200000), (mkRat (755221) 1000000)), ((mkRat (209393) 500000), (mkRat (869617) 1000000)), ((mkRat (71191) 500000), (mkRat (251469) 500000)), ((mkRat (810807) 1000000), 1), ((mkRat (101037) 200000), (mkRat (421479) 500000)), ((mkRat (626173) 1000000), (mkRat (217941) 250000)), ((mkRat (768539) 1000000), 1), ((mkRat (110027) 200000), (mkRat (106129) 125000)), ((mkRat (86229) 200000), (mkRat (797811) 1000000))]
theorem bittt_node_rmpppppppmmmStage0Cut10_checked : fastRefineBox (bittt_node_rmpppppppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage0CutBox9 bittt_node_rmpppppppmmmStage0CutData10 = some bittt_node_rmpppppppmmmStage0CutBox10 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage0CutData11 : List Cut := (bittt_node_rmpppppppmmmStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmpppppppmmmStage0CutBox11 : Box := [((mkRat (36183) 50000), (mkRat (496131) 500000)), ((mkRat (74921) 200000), (mkRat (788489) 1000000)), ((mkRat (117919) 1000000), (mkRat (247671) 1000000)), ((mkRat (139783) 500000), (mkRat (19277) 50000)), ((mkRat (3749) 40000), (mkRat (24771) 125000)), ((mkRat (3027) 6250), (mkRat (755221) 1000000)), ((mkRat (209903) 500000), (mkRat (34773) 40000)), ((mkRat (71191) 500000), (mkRat (251469) 500000)), ((mkRat (40571) 50000), 1), ((mkRat (101037) 200000), (mkRat (421479) 500000)), ((mkRat (626173) 1000000), (mkRat (217941) 250000)), ((mkRat (768539) 1000000), 1), ((mkRat (110027) 200000), (mkRat (106129) 125000)), ((mkRat (86229) 200000), (mkRat (797811) 1000000))]
theorem bittt_node_rmpppppppmmmStage0Cut11_checked : fastRefineBox (bittt_node_rmpppppppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage0CutBox10 bittt_node_rmpppppppmmmStage0CutData11 = some bittt_node_rmpppppppmmmStage0CutBox11 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage0CutData12 : List Cut := (bittt_node_rmpppppppmmmStage0.coordinate.updates.drop 55).take 1
def bittt_node_rmpppppppmmmStage0CutBox12 : Box := [((mkRat (36183) 50000), (mkRat (496131) 500000)), ((mkRat (74921) 200000), (mkRat (788489) 1000000)), ((mkRat (117919) 1000000), (mkRat (247671) 1000000)), ((mkRat (139783) 500000), (mkRat (19277) 50000)), ((mkRat (3749) 40000), (mkRat (24771) 125000)), ((mkRat (3027) 6250), (mkRat (755221) 1000000)), ((mkRat (209903) 500000), (mkRat (34773) 40000)), ((mkRat (71191) 500000), (mkRat (251469) 500000)), ((mkRat (40571) 50000), 1), ((mkRat (101037) 200000), (mkRat (421479) 500000)), ((mkRat (626173) 1000000), (mkRat (217941) 250000)), ((mkRat (769107) 1000000), 1), ((mkRat (110027) 200000), (mkRat (106129) 125000)), ((mkRat (86229) 200000), (mkRat (797811) 1000000))]
theorem bittt_node_rmpppppppmmmStage0Cut12_checked : fastRefineBox (bittt_node_rmpppppppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage0CutBox11 bittt_node_rmpppppppmmmStage0CutData12 = some bittt_node_rmpppppppmmmStage0CutBox12 := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppppppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0.coordinate.updates = some bittt_node_rmpppppppmmmStage0.coordinate.final := by
  let chunks := bittt_node_rmpppppppmmmStage0CutData1 ++ (bittt_node_rmpppppppmmmStage0CutData2 ++ (bittt_node_rmpppppppmmmStage0CutData3 ++ (bittt_node_rmpppppppmmmStage0CutData4 ++ (bittt_node_rmpppppppmmmStage0CutData5 ++ (bittt_node_rmpppppppmmmStage0CutData6 ++ (bittt_node_rmpppppppmmmStage0CutData7 ++ (bittt_node_rmpppppppmmmStage0CutData8 ++ (bittt_node_rmpppppppmmmStage0CutData9 ++ (bittt_node_rmpppppppmmmStage0CutData10 ++ (bittt_node_rmpppppppmmmStage0CutData11 ++ (bittt_node_rmpppppppmmmStage0CutData12)))))))))))
  have hUpdates : chunks = bittt_node_rmpppppppmmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppppppmmmStage0CutBox12 = bittt_node_rmpppppppmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppppppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage0Input updates = some bittt_node_rmpppppppmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppppppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppppppmmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmpppppppmmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmpppppppmmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmpppppppmmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmpppppppmmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmpppppppmmmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmpppppppmmmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmpppppppmmmStage0Cut8_checked (fastRefineBox_compose bittt_node_rmpppppppmmmStage0Cut9_checked (fastRefineBox_compose bittt_node_rmpppppppmmmStage0Cut10_checked (fastRefineBox_compose bittt_node_rmpppppppmmmStage0Cut11_checked (bittt_node_rmpppppppmmmStage0Cut12_checked)))))))))))))

theorem bittt_node_rmpppppppmmmStage0Coordinate_checked :
    bittt_node_rmpppppppmmmStage0.coordinate.check .bittt bittt_node_rmpppppppmmmStage0Input bittt_node_rmpppppppmmmStage0Facts6 bittt_node_rmpppppppmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppppppmmmStage0Factors_checked bittt_node_rmpppppppmmmStage0Cuts_checked

theorem bittt_node_rmpppppppmmmStage0_checked : bittt_node_rmpppppppmmmStage0.check .bittt bittt_node_rmpppppppmmmStage0Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppppppmmmStage0Signs_checked bittt_node_rmpppppppmmmStage0Area_checked (bittt_node_rmpppppppmmmStage0Records_eq ▸ bittt_node_rmpppppppmmmStage0Coordinate_checked)

def bittt_node_rmpppppppmmmStage1Input : Box := [((mkRat (36183) 50000), (mkRat (496131) 500000)), ((mkRat (74921) 200000), (mkRat (788489) 1000000)), ((mkRat (117919) 1000000), (mkRat (247671) 1000000)), ((mkRat (139783) 500000), (mkRat (19277) 50000)), ((mkRat (3749) 40000), (mkRat (24771) 125000)), ((mkRat (3027) 6250), (mkRat (755221) 1000000)), ((mkRat (209903) 500000), (mkRat (34773) 40000)), ((mkRat (71191) 500000), (mkRat (251469) 500000)), ((mkRat (40571) 50000), 1), ((mkRat (101037) 200000), (mkRat (421479) 500000)), ((mkRat (626173) 1000000), (mkRat (217941) 250000)), ((mkRat (769107) 1000000), 1), ((mkRat (110027) 200000), (mkRat (106129) 125000)), ((mkRat (86229) 200000), (mkRat (797811) 1000000))]

def bittt_node_rmpppppppmmmStage1Facts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))

def bittt_node_rmpppppppmmmStage1SignData1 : List SignStep := (bittt_node_rmpppppppmmmStage1.signs.drop 0).take 8
def bittt_node_rmpppppppmmmStage1Facts1 : List SFact := bittt_node_rmpppppppmmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmmStage1Facts0
theorem bittt_node_rmpppppppmmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppppppmmmStage1Input bittt_node_rmpppppppmmmStage1Facts0 bittt_node_rmpppppppmmmStage1SignData1 = some bittt_node_rmpppppppmmmStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage1SignData2 : List SignStep := (bittt_node_rmpppppppmmmStage1.signs.drop 8).take 8
def bittt_node_rmpppppppmmmStage1Facts2 : List SFact := bittt_node_rmpppppppmmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmmStage1Facts1
theorem bittt_node_rmpppppppmmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppppppmmmStage1Input bittt_node_rmpppppppmmmStage1Facts1 bittt_node_rmpppppppmmmStage1SignData2 = some bittt_node_rmpppppppmmmStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage1SignData3 : List SignStep := (bittt_node_rmpppppppmmmStage1.signs.drop 16).take 8
def bittt_node_rmpppppppmmmStage1Facts3 : List SFact := bittt_node_rmpppppppmmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmmStage1Facts2
theorem bittt_node_rmpppppppmmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppppppmmmStage1Input bittt_node_rmpppppppmmmStage1Facts2 bittt_node_rmpppppppmmmStage1SignData3 = some bittt_node_rmpppppppmmmStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage1SignData4 : List SignStep := (bittt_node_rmpppppppmmmStage1.signs.drop 24).take 8
def bittt_node_rmpppppppmmmStage1Facts4 : List SFact := bittt_node_rmpppppppmmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmmStage1Facts3
theorem bittt_node_rmpppppppmmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppppppmmmStage1Input bittt_node_rmpppppppmmmStage1Facts3 bittt_node_rmpppppppmmmStage1SignData4 = some bittt_node_rmpppppppmmmStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage1SignData5 : List SignStep := (bittt_node_rmpppppppmmmStage1.signs.drop 32).take 8
def bittt_node_rmpppppppmmmStage1Facts5 : List SFact := bittt_node_rmpppppppmmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmmStage1Facts4
theorem bittt_node_rmpppppppmmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppppppmmmStage1Input bittt_node_rmpppppppmmmStage1Facts4 bittt_node_rmpppppppmmmStage1SignData5 = some bittt_node_rmpppppppmmmStage1Facts5 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage1SignData6 : List SignStep := (bittt_node_rmpppppppmmmStage1.signs.drop 40).take 1
def bittt_node_rmpppppppmmmStage1Facts6 : List SFact := bittt_node_rmpppppppmmmStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmpppppppmmmStage1Facts5
theorem bittt_node_rmpppppppmmmStage1Signs6_checked :
    replaySigns .bittt bittt_node_rmpppppppmmmStage1Input bittt_node_rmpppppppmmmStage1Facts5 bittt_node_rmpppppppmmmStage1SignData6 = some bittt_node_rmpppppppmmmStage1Facts6 := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppppppmmmStage1Input bittt_node_rmpppppppmmmStage1Facts0 bittt_node_rmpppppppmmmStage1.signs = some bittt_node_rmpppppppmmmStage1Facts6 := by
  let chunks := bittt_node_rmpppppppmmmStage1SignData1 ++ (bittt_node_rmpppppppmmmStage1SignData2 ++ (bittt_node_rmpppppppmmmStage1SignData3 ++ (bittt_node_rmpppppppmmmStage1SignData4 ++ (bittt_node_rmpppppppmmmStage1SignData5 ++ (bittt_node_rmpppppppmmmStage1SignData6)))))
  have hSteps : chunks = bittt_node_rmpppppppmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppppppmmmStage1Input bittt_node_rmpppppppmmmStage1Facts0 steps = some bittt_node_rmpppppppmmmStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rmpppppppmmmStage1Signs1_checked (replaySigns_compose bittt_node_rmpppppppmmmStage1Signs2_checked (replaySigns_compose bittt_node_rmpppppppmmmStage1Signs3_checked (replaySigns_compose bittt_node_rmpppppppmmmStage1Signs4_checked (replaySigns_compose bittt_node_rmpppppppmmmStage1Signs5_checked (bittt_node_rmpppppppmmmStage1Signs6_checked))))))

theorem bittt_node_rmpppppppmmmStage1Seeds0_checked :
    (listSlice bittt_node_rmpppppppmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmmStage1Input bittt_node_rmpppppppmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage1Seeds1_checked :
    (listSlice bittt_node_rmpppppppmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmmStage1Input bittt_node_rmpppppppmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage1Seeds2_checked :
    (listSlice bittt_node_rmpppppppmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmmStage1Input bittt_node_rmpppppppmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage1Seeds3_checked :
    (listSlice bittt_node_rmpppppppmmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmmStage1Input bittt_node_rmpppppppmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage1Seeds4_checked :
    (listSlice bittt_node_rmpppppppmmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmmStage1Input bittt_node_rmpppppppmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage1Seeds5_checked :
    (listSlice bittt_node_rmpppppppmmmStage1.area.seeds (40,2)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmmStage1Input bittt_node_rmpppppppmmmStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage1Seeds_checked : bittt_node_rmpppppppmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppppppmmmStage1Input bittt_node_rmpppppppmmmStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmmmStage1Seeds0_checked, bittt_node_rmpppppppmmmStage1Seeds1_checked, bittt_node_rmpppppppmmmStage1Seeds2_checked, bittt_node_rmpppppppmmmStage1Seeds3_checked, bittt_node_rmpppppppmmmStage1Seeds4_checked, bittt_node_rmpppppppmmmStage1Seeds5_checked]

def bittt_node_rmpppppppmmmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (36183) 50000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (22656817659) 50000000000))⟩,
    ⟨19, true, ((mkRat (3981106941) 10000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (74921) 200000))⟩,
    ⟨25, true, ((mkRat (226785867) 1250000000))⟩,
    ⟨34, true, ((mkRat (45225646133) 50000000000))⟩,
    ⟨35, true, ((mkRat (54404941659) 125000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (140150705891) 500000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (59396297507) 250000000000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (391193836059) 500000000000))⟩,
    ⟨13, false, ((mkRat (496131) 500000))⟩,
    ⟨17, false, ((mkRat (496131) 500000))⟩,
    ⟨24, false, ((mkRat (788489) 1000000))⟩,
    ⟨34, false, ((mkRat (483516928423) 500000000000))⟩,
    ⟨35, false, ((mkRat (29766761669) 40000000000))⟩,
    ⟨47, false, ((mkRat (85876745029) 100000000000))⟩,
    ⟨48, false, ((mkRat (328373916219) 500000000000))⟩,
    ⟨137, false, ((mkRat (725039) 1000000))⟩,
    ⟨234, false, ((mkRat (648933404169) 1000000000000))⟩,
    ⟨348, false, ((mkRat (261183302019) 500000000000))⟩,
    ⟨49, false, ((mkRat (10512) 15625))⟩,
    ⟨346, true, ((mkRat (142729) 1000000))⟩,
    ⟨39, true, ((mkRat (17787) 62500))⟩,
    ⟨134, true, ((mkRat (24661) 100000))⟩,
    ⟨245, true, ((mkRat (216441) 1000000))⟩,
    ⟨56, true, ((mkRat (147079) 1000000))⟩,
    ⟨139, true, ((mkRat (5759) 40000))⟩,
    ⟨39, true, ((mkRat (40593) 125000))⟩,
    ⟨234, true, ((mkRat (328729) 1000000))⟩,
    ⟨345, true, ((mkRat (167287) 500000))⟩,
    ⟨49, false, ((mkRat (335821) 500000))⟩,
    ⟨346, true, ((mkRat (3097) 20000))⟩,
    ⟨489, true, ((mkRat (58429) 500000))⟩,
    ⟨56, true, ((mkRat (40787) 250000))⟩,
    ⟨234, true, ((mkRat (6817) 20000))⟩,
    ⟨348, true, ((mkRat (151429) 500000))⟩,
    ⟨139, true, ((mkRat (152409) 1000000))⟩,
    ⟨134, true, ((mkRat (51349) 200000))⟩,
    ⟨135, true, ((mkRat (4933) 31250))⟩,
    ⟨35, false, ((mkRat (370703) 500000))⟩,
    ⟨39, true, ((mkRat (32587) 100000))⟩,
    ⟨345, true, ((mkRat (17187) 50000))⟩,
    ⟨346, true, ((mkRat (156577) 1000000))⟩,
    ⟨489, true, ((mkRat (59959) 500000))⟩,
    ⟨56, true, ((mkRat (163383) 1000000))⟩,
    ⟨234, true, ((mkRat (342577) 1000000))⟩,
    ⟨348, true, ((mkRat (152959) 500000))⟩,
    ⟨139, true, ((mkRat (9757) 62500))⟩,
    ⟨134, true, ((mkRat (51609) 200000))⟩,
    ⟨135, true, ((mkRat (158059) 1000000))⟩,
    ⟨35, false, ((mkRat (741203) 1000000))⟩,
    ⟨345, true, ((mkRat (43117) 125000))⟩,
    ⟨346, true, ((mkRat (15677) 100000))⟩,
    ⟨489, true, ((mkRat (12031) 100000))⟩,
    ⟨56, true, ((mkRat (163409) 1000000))⟩,
    ⟨234, true, ((mkRat (34277) 100000))⟩,
    ⟨348, true, ((mkRat (30631) 100000))⟩,
    ⟨139, true, ((mkRat (3131) 20000))⟩,
    ⟨134, true, ((mkRat (64553) 250000))⟩,
    ⟨135, true, ((mkRat (79041) 500000))⟩,
    ⟨35, false, ((mkRat (37059) 50000))⟩,
    ⟨345, true, ((mkRat (172543) 500000))⟩,
    ⟨346, true, ((mkRat (78397) 500000))⟩,
    ⟨489, true, ((mkRat (120361) 1000000))⟩,
    ⟨56, true, ((mkRat (163413) 1000000))⟩,
    ⟨234, true, ((mkRat (171397) 500000))⟩,
    ⟨348, true, ((mkRat (306361) 1000000))⟩,
    ⟨139, true, ((mkRat (78303) 500000))⟩,
    ⟨134, true, ((mkRat (258233) 1000000))⟩,
    ⟨135, true, ((mkRat (31617) 200000))⟩,
    ⟨35, false, ((mkRat (741177) 1000000))⟩,
    ⟨345, true, ((mkRat (69021) 200000))⟩,
    ⟨346, true, ((mkRat (156797) 1000000))⟩,
    ⟨489, true, ((mkRat (120367) 1000000))⟩,
    ⟨234, true, ((mkRat (342797) 1000000))⟩,
    ⟨348, true, ((mkRat (306367) 1000000))⟩,
    ⟨139, true, ((mkRat (156613) 1000000))⟩,
    ⟨368, true, ((mkRat (14199) 100000))⟩,
    ⟨489, true, ((mkRat (7523) 62500))⟩,
    ⟨348, true, ((mkRat (4787) 15625))⟩]
theorem bittt_node_rmpppppppmmmStage1Records_eq : bittt_node_rmpppppppmmmStage1Records = bittt_node_rmpppppppmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppppppmmmStage1Area0_checked :
    bittt_node_rmpppppppmmmStage1.area.checkSlice .bittt bittt_node_rmpppppppmmmStage1Input bittt_node_rmpppppppmmmStage1Facts6 bittt_node_rmpppppppmmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage1Area1_checked :
    bittt_node_rmpppppppmmmStage1.area.checkSlice .bittt bittt_node_rmpppppppmmmStage1Input bittt_node_rmpppppppmmmStage1Facts6 bittt_node_rmpppppppmmmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage1Area2_checked :
    bittt_node_rmpppppppmmmStage1.area.checkSlice .bittt bittt_node_rmpppppppmmmStage1Input bittt_node_rmpppppppmmmStage1Facts6 bittt_node_rmpppppppmmmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage1Area3_checked :
    bittt_node_rmpppppppmmmStage1.area.checkSlice .bittt bittt_node_rmpppppppmmmStage1Input bittt_node_rmpppppppmmmStage1Facts6 bittt_node_rmpppppppmmmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage1Area4_checked :
    bittt_node_rmpppppppmmmStage1.area.checkSlice .bittt bittt_node_rmpppppppmmmStage1Input bittt_node_rmpppppppmmmStage1Facts6 bittt_node_rmpppppppmmmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage1Area_checked :
    bittt_node_rmpppppppmmmStage1.area.check .bittt bittt_node_rmpppppppmmmStage1Input bittt_node_rmpppppppmmmStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppppppmmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12)] bittt_node_rmpppppppmmmStage1Records_eq (by decide +kernel) bittt_node_rmpppppppmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmmmStage1Area0_checked, bittt_node_rmpppppppmmmStage1Area1_checked, bittt_node_rmpppppppmmmStage1Area2_checked, bittt_node_rmpppppppmmmStage1Area3_checked, bittt_node_rmpppppppmmmStage1Area4_checked]

theorem bittt_node_rmpppppppmmmStage1Factors0_checked :
    (listSlice bittt_node_rmpppppppmmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppppppmmmStage1Input bittt_node_rmpppppppmmmStage1Facts6 bittt_node_rmpppppppmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage1Factors1_checked :
    (listSlice bittt_node_rmpppppppmmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppppppmmmStage1Input bittt_node_rmpppppppmmmStage1Facts6 bittt_node_rmpppppppmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage1Factors2_checked :
    (listSlice bittt_node_rmpppppppmmmStage1.coordinate.factors (16,4)).all (CoordinateFactor.check .bittt bittt_node_rmpppppppmmmStage1Input bittt_node_rmpppppppmmmStage1Facts6 bittt_node_rmpppppppmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage1Factors_checked : bittt_node_rmpppppppmmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppppppmmmStage1Input bittt_node_rmpppppppmmmStage1Facts6 bittt_node_rmpppppppmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppppppmmmStage1Factors0_checked, bittt_node_rmpppppppmmmStage1Factors1_checked, bittt_node_rmpppppppmmmStage1Factors2_checked]

def bittt_node_rmpppppppmmmStage1CutData1 : List Cut := (bittt_node_rmpppppppmmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmpppppppmmmStage1CutBox1 : Box := [((mkRat (36183) 50000), (mkRat (496131) 500000)), ((mkRat (187749) 500000), (mkRat (390497) 500000)), ((mkRat (117947) 1000000), (mkRat (247671) 1000000)), ((mkRat (11247) 40000), (mkRat (19277) 50000)), ((mkRat (3749) 40000), (mkRat (24771) 125000)), ((mkRat (3027) 6250), (mkRat (755221) 1000000)), ((mkRat (209903) 500000), (mkRat (34773) 40000)), ((mkRat (71191) 500000), (mkRat (251469) 500000)), ((mkRat (40571) 50000), 1), ((mkRat (101037) 200000), (mkRat (421479) 500000)), ((mkRat (626173) 1000000), (mkRat (871727) 1000000)), ((mkRat (769107) 1000000), 1), ((mkRat (110027) 200000), (mkRat (106129) 125000)), ((mkRat (86229) 200000), (mkRat (797811) 1000000))]
theorem bittt_node_rmpppppppmmmStage1Cut1_checked : fastRefineBox (bittt_node_rmpppppppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage1Input bittt_node_rmpppppppmmmStage1CutData1 = some bittt_node_rmpppppppmmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage1CutData2 : List Cut := (bittt_node_rmpppppppmmmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmpppppppmmmStage1CutBox2 : Box := [((mkRat (36183) 50000), (mkRat (991811) 1000000)), ((mkRat (187749) 500000), (mkRat (390497) 500000)), ((mkRat (117947) 1000000), (mkRat (247671) 1000000)), ((mkRat (11247) 40000), (mkRat (19277) 50000)), ((mkRat (93767) 1000000), (mkRat (24771) 125000)), ((mkRat (3027) 6250), (mkRat (755221) 1000000)), ((mkRat (209903) 500000), (mkRat (34773) 40000)), ((mkRat (71191) 500000), (mkRat (251469) 500000)), ((mkRat (40571) 50000), 1), ((mkRat (3163) 6250), (mkRat (842521) 1000000)), ((mkRat (62851) 100000), (mkRat (871727) 1000000)), ((mkRat (769107) 1000000), 1), ((mkRat (110027) 200000), (mkRat (106129) 125000)), ((mkRat (86229) 200000), (mkRat (797811) 1000000))]
theorem bittt_node_rmpppppppmmmStage1Cut2_checked : fastRefineBox (bittt_node_rmpppppppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage1CutBox1 bittt_node_rmpppppppmmmStage1CutData2 = some bittt_node_rmpppppppmmmStage1CutBox2 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage1CutData3 : List Cut := (bittt_node_rmpppppppmmmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmpppppppmmmStage1CutBox3 : Box := [((mkRat (36183) 50000), (mkRat (991811) 1000000)), ((mkRat (187749) 500000), (mkRat (390497) 500000)), ((mkRat (117947) 1000000), (mkRat (247671) 1000000)), ((mkRat (11247) 40000), (mkRat (19277) 50000)), ((mkRat (93767) 1000000), (mkRat (24771) 125000)), ((mkRat (3027) 6250), (mkRat (150731) 200000)), ((mkRat (209903) 500000), (mkRat (34773) 40000)), ((mkRat (71191) 500000), (mkRat (251469) 500000)), ((mkRat (40571) 50000), 1), ((mkRat (3163) 6250), (mkRat (842521) 1000000)), ((mkRat (62851) 100000), (mkRat (871727) 1000000)), ((mkRat (769107) 1000000), 1), ((mkRat (276357) 500000), (mkRat (84881) 100000)), ((mkRat (216287) 500000), (mkRat (398089) 500000))]
theorem bittt_node_rmpppppppmmmStage1Cut3_checked : fastRefineBox (bittt_node_rmpppppppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage1CutBox2 bittt_node_rmpppppppmmmStage1CutData3 = some bittt_node_rmpppppppmmmStage1CutBox3 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage1CutData4 : List Cut := (bittt_node_rmpppppppmmmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmpppppppmmmStage1CutBox4 : Box := [((mkRat (36183) 50000), (mkRat (991811) 1000000)), ((mkRat (187749) 500000), (mkRat (390497) 500000)), ((mkRat (117947) 1000000), (mkRat (247671) 1000000)), ((mkRat (11247) 40000), (mkRat (19277) 50000)), ((mkRat (93767) 1000000), (mkRat (39513) 200000)), ((mkRat (484429) 1000000), (mkRat (150731) 200000)), ((mkRat (421543) 1000000), (mkRat (34773) 40000)), ((mkRat (71257) 500000), (mkRat (49781) 100000)), ((mkRat (40571) 50000), 1), ((mkRat (3163) 6250), (mkRat (842521) 1000000)), ((mkRat (62851) 100000), (mkRat (871727) 1000000)), ((mkRat (769107) 1000000), 1), ((mkRat (276357) 500000), (mkRat (84881) 100000)), ((mkRat (216287) 500000), (mkRat (398089) 500000))]
theorem bittt_node_rmpppppppmmmStage1Cut4_checked : fastRefineBox (bittt_node_rmpppppppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage1CutBox3 bittt_node_rmpppppppmmmStage1CutData4 = some bittt_node_rmpppppppmmmStage1CutBox4 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage1CutData5 : List Cut := (bittt_node_rmpppppppmmmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmpppppppmmmStage1CutBox5 : Box := [((mkRat (36183) 50000), (mkRat (991811) 1000000)), ((mkRat (187749) 500000), (mkRat (390497) 500000)), ((mkRat (117947) 1000000), (mkRat (245987) 1000000)), ((mkRat (11247) 40000), (mkRat (4819) 12500)), ((mkRat (93767) 1000000), (mkRat (39513) 200000)), ((mkRat (484429) 1000000), (mkRat (150731) 200000)), ((mkRat (421543) 1000000), (mkRat (107899) 125000)), ((mkRat (71257) 500000), (mkRat (49781) 100000)), ((mkRat (203279) 250000), 1), ((mkRat (3163) 6250), (mkRat (842521) 1000000)), ((mkRat (62851) 100000), (mkRat (871727) 1000000)), ((mkRat (770679) 1000000), 1), ((mkRat (276357) 500000), (mkRat (84881) 100000)), ((mkRat (216287) 500000), (mkRat (398089) 500000))]
theorem bittt_node_rmpppppppmmmStage1Cut5_checked : fastRefineBox (bittt_node_rmpppppppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage1CutBox4 bittt_node_rmpppppppmmmStage1CutData5 = some bittt_node_rmpppppppmmmStage1CutBox5 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage1CutData6 : List Cut := (bittt_node_rmpppppppmmmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmpppppppmmmStage1CutBox6 : Box := [((mkRat (723697) 1000000), (mkRat (991811) 1000000)), ((mkRat (94517) 250000), (mkRat (194959) 250000)), ((mkRat (119079) 1000000), (mkRat (245987) 1000000)), ((mkRat (281303) 1000000), (mkRat (4819) 12500)), ((mkRat (93767) 1000000), (mkRat (39513) 200000)), ((mkRat (484429) 1000000), (mkRat (150731) 200000)), ((mkRat (421543) 1000000), (mkRat (107899) 125000)), ((mkRat (71257) 500000), (mkRat (49781) 100000)), ((mkRat (203279) 250000), 1), ((mkRat (3163) 6250), (mkRat (842521) 1000000)), ((mkRat (62851) 100000), (mkRat (871727) 1000000)), ((mkRat (770679) 1000000), 1), ((mkRat (276357) 500000), (mkRat (84881) 100000)), ((mkRat (216287) 500000), (mkRat (398089) 500000))]
theorem bittt_node_rmpppppppmmmStage1Cut6_checked : fastRefineBox (bittt_node_rmpppppppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage1CutBox5 bittt_node_rmpppppppmmmStage1CutData6 = some bittt_node_rmpppppppmmmStage1CutBox6 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage1CutData7 : List Cut := (bittt_node_rmpppppppmmmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmpppppppmmmStage1CutBox7 : Box := [((mkRat (723697) 1000000), (mkRat (19811) 20000)), ((mkRat (94517) 250000), (mkRat (194959) 250000)), ((mkRat (119079) 1000000), (mkRat (245987) 1000000)), ((mkRat (281303) 1000000), (mkRat (4819) 12500)), ((mkRat (93767) 1000000), (mkRat (39513) 200000)), ((mkRat (484429) 1000000), (mkRat (150731) 200000)), ((mkRat (421543) 1000000), (mkRat (107899) 125000)), ((mkRat (71257) 500000), (mkRat (49781) 100000)), ((mkRat (203279) 250000), 1), ((mkRat (507281) 1000000), (mkRat (210603) 250000)), ((mkRat (157271) 250000), (mkRat (108931) 125000)), ((mkRat (770679) 1000000), 1), ((mkRat (276357) 500000), (mkRat (84881) 100000)), ((mkRat (216287) 500000), (mkRat (398089) 500000))]
theorem bittt_node_rmpppppppmmmStage1Cut7_checked : fastRefineBox (bittt_node_rmpppppppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage1CutBox6 bittt_node_rmpppppppmmmStage1CutData7 = some bittt_node_rmpppppppmmmStage1CutBox7 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage1CutData8 : List Cut := (bittt_node_rmpppppppmmmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmpppppppmmmStage1CutBox8 : Box := [((mkRat (723697) 1000000), (mkRat (19811) 20000)), ((mkRat (94517) 250000), (mkRat (194959) 250000)), ((mkRat (119079) 1000000), (mkRat (245987) 1000000)), ((mkRat (281303) 1000000), (mkRat (4819) 12500)), ((mkRat (93887) 1000000), (mkRat (39513) 200000)), ((mkRat (484429) 1000000), (mkRat (752039) 1000000)), ((mkRat (421543) 1000000), (mkRat (107899) 125000)), ((mkRat (71257) 500000), (mkRat (49781) 100000)), ((mkRat (203279) 250000), 1), ((mkRat (507281) 1000000), (mkRat (210603) 250000)), ((mkRat (157271) 250000), (mkRat (108931) 125000)), ((mkRat (770679) 1000000), 1), ((mkRat (138319) 250000), (mkRat (84881) 100000)), ((mkRat (108449) 250000), (mkRat (796037) 1000000))]
theorem bittt_node_rmpppppppmmmStage1Cut8_checked : fastRefineBox (bittt_node_rmpppppppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage1CutBox7 bittt_node_rmpppppppmmmStage1CutData8 = some bittt_node_rmpppppppmmmStage1CutBox8 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage1CutData9 : List Cut := (bittt_node_rmpppppppmmmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmpppppppmmmStage1CutBox9 : Box := [((mkRat (723697) 1000000), (mkRat (19811) 20000)), ((mkRat (94517) 250000), (mkRat (194959) 250000)), ((mkRat (119079) 1000000), (mkRat (245987) 1000000)), ((mkRat (281303) 1000000), (mkRat (4819) 12500)), ((mkRat (93887) 1000000), (mkRat (196927) 1000000)), ((mkRat (242383) 500000), (mkRat (752039) 1000000)), ((mkRat (421543) 1000000), (mkRat (107899) 125000)), ((mkRat (35799) 250000), (mkRat (123723) 250000)), ((mkRat (203279) 250000), 1), ((mkRat (507281) 1000000), (mkRat (210603) 250000)), ((mkRat (157271) 250000), (mkRat (108931) 125000)), ((mkRat (770679) 1000000), 1), ((mkRat (138319) 250000), (mkRat (848503) 1000000)), ((mkRat (108449) 250000), (mkRat (796037) 1000000))]
theorem bittt_node_rmpppppppmmmStage1Cut9_checked : fastRefineBox (bittt_node_rmpppppppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage1CutBox8 bittt_node_rmpppppppmmmStage1CutData9 = some bittt_node_rmpppppppmmmStage1CutBox9 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage1CutData10 : List Cut := (bittt_node_rmpppppppmmmStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmpppppppmmmStage1CutBox10 : Box := [((mkRat (723697) 1000000), (mkRat (19811) 20000)), ((mkRat (94517) 250000), (mkRat (194959) 250000)), ((mkRat (119079) 1000000), (mkRat (61463) 250000)), ((mkRat (281303) 1000000), (mkRat (384731) 1000000)), ((mkRat (93887) 1000000), (mkRat (196927) 1000000)), ((mkRat (242383) 500000), (mkRat (752039) 1000000)), ((mkRat (423179) 1000000), (mkRat (862253) 1000000)), ((mkRat (35799) 250000), (mkRat (123723) 250000)), ((mkRat (813993) 1000000), 1), ((mkRat (507281) 1000000), (mkRat (210603) 250000)), ((mkRat (157271) 250000), (mkRat (108931) 125000)), ((mkRat (770679) 1000000), 1), ((mkRat (138319) 250000), (mkRat (848503) 1000000)), ((mkRat (108449) 250000), (mkRat (796037) 1000000))]
theorem bittt_node_rmpppppppmmmStage1Cut10_checked : fastRefineBox (bittt_node_rmpppppppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage1CutBox9 bittt_node_rmpppppppmmmStage1CutData10 = some bittt_node_rmpppppppmmmStage1CutBox10 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage1CutData11 : List Cut := (bittt_node_rmpppppppmmmStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmpppppppmmmStage1CutBox11 : Box := [((mkRat (362591) 500000), (mkRat (19811) 20000)), ((mkRat (94569) 250000), (mkRat (194959) 250000)), ((mkRat (23851) 200000), (mkRat (61463) 250000)), ((mkRat (281661) 1000000), (mkRat (384731) 1000000)), ((mkRat (93887) 1000000), (mkRat (196927) 1000000)), ((mkRat (242383) 500000), (mkRat (752039) 1000000)), ((mkRat (423179) 1000000), (mkRat (862253) 1000000)), ((mkRat (35799) 250000), (mkRat (123723) 250000)), ((mkRat (813993) 1000000), 1), ((mkRat (507281) 1000000), (mkRat (210603) 250000)), ((mkRat (157271) 250000), (mkRat (108931) 125000)), ((mkRat (96501) 125000), 1), ((mkRat (138319) 250000), (mkRat (848503) 1000000)), ((mkRat (108449) 250000), (mkRat (796037) 1000000))]
theorem bittt_node_rmpppppppmmmStage1Cut11_checked : fastRefineBox (bittt_node_rmpppppppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage1CutBox10 bittt_node_rmpppppppmmmStage1CutData11 = some bittt_node_rmpppppppmmmStage1CutBox11 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage1CutData12 : List Cut := (bittt_node_rmpppppppmmmStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmpppppppmmmStage1CutBox12 : Box := [((mkRat (362591) 500000), (mkRat (19811) 20000)), ((mkRat (94569) 250000), (mkRat (77963) 100000)), ((mkRat (23851) 200000), (mkRat (61463) 250000)), ((mkRat (281661) 1000000), (mkRat (384731) 1000000)), ((mkRat (93887) 1000000), (mkRat (196927) 1000000)), ((mkRat (242383) 500000), (mkRat (752039) 1000000)), ((mkRat (423179) 1000000), (mkRat (862253) 1000000)), ((mkRat (35799) 250000), (mkRat (123723) 250000)), ((mkRat (813993) 1000000), 1), ((mkRat (507651) 1000000), (mkRat (842303) 1000000)), ((mkRat (629511) 1000000), (mkRat (435699) 500000)), ((mkRat (96501) 125000), 1), ((mkRat (138319) 250000), (mkRat (848503) 1000000)), ((mkRat (108449) 250000), (mkRat (796037) 1000000))]
theorem bittt_node_rmpppppppmmmStage1Cut12_checked : fastRefineBox (bittt_node_rmpppppppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage1CutBox11 bittt_node_rmpppppppmmmStage1CutData12 = some bittt_node_rmpppppppmmmStage1CutBox12 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage1CutData13 : List Cut := (bittt_node_rmpppppppmmmStage1.coordinate.updates.drop 60).take 5
def bittt_node_rmpppppppmmmStage1CutBox13 : Box := [((mkRat (362591) 500000), (mkRat (494571) 500000)), ((mkRat (94569) 250000), (mkRat (77963) 100000)), ((mkRat (23851) 200000), (mkRat (61463) 250000)), ((mkRat (281661) 1000000), (mkRat (384731) 1000000)), ((mkRat (4701) 50000), (mkRat (196927) 1000000)), ((mkRat (242383) 500000), (mkRat (750569) 1000000)), ((mkRat (423179) 1000000), (mkRat (862253) 1000000)), ((mkRat (35799) 250000), (mkRat (123723) 250000)), ((mkRat (813993) 1000000), 1), ((mkRat (507651) 1000000), (mkRat (842303) 1000000)), ((mkRat (629511) 1000000), (mkRat (435699) 500000)), ((mkRat (96501) 125000), 1), ((mkRat (553721) 1000000), (mkRat (848503) 1000000)), ((mkRat (108449) 250000), (mkRat (99487) 125000))]
theorem bittt_node_rmpppppppmmmStage1Cut13_checked : fastRefineBox (bittt_node_rmpppppppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage1CutBox12 bittt_node_rmpppppppmmmStage1CutData13 = some bittt_node_rmpppppppmmmStage1CutBox13 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage1CutData14 : List Cut := (bittt_node_rmpppppppmmmStage1.coordinate.updates.drop 65).take 5
def bittt_node_rmpppppppmmmStage1CutBox14 : Box := [((mkRat (362591) 500000), (mkRat (494571) 500000)), ((mkRat (94569) 250000), (mkRat (77963) 100000)), ((mkRat (23851) 200000), (mkRat (61463) 250000)), ((mkRat (281661) 1000000), (mkRat (384731) 1000000)), ((mkRat (4701) 50000), (mkRat (24471) 125000)), ((mkRat (242383) 500000), (mkRat (750569) 1000000)), ((mkRat (423179) 1000000), (mkRat (862253) 1000000)), ((mkRat (71733) 500000), (mkRat (492569) 1000000)), ((mkRat (813993) 1000000), 1), ((mkRat (507651) 1000000), (mkRat (842303) 1000000)), ((mkRat (629511) 1000000), (mkRat (435699) 500000)), ((mkRat (96501) 125000), 1), ((mkRat (553721) 1000000), (mkRat (424191) 500000)), ((mkRat (108617) 250000), (mkRat (99487) 125000))]
theorem bittt_node_rmpppppppmmmStage1Cut14_checked : fastRefineBox (bittt_node_rmpppppppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage1CutBox13 bittt_node_rmpppppppmmmStage1CutData14 = some bittt_node_rmpppppppmmmStage1CutBox14 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage1CutData15 : List Cut := (bittt_node_rmpppppppmmmStage1.coordinate.updates.drop 70).take 5
def bittt_node_rmpppppppmmmStage1CutBox15 : Box := [((mkRat (362591) 500000), (mkRat (494571) 500000)), ((mkRat (94569) 250000), (mkRat (77963) 100000)), ((mkRat (23851) 200000), (mkRat (245477) 1000000)), ((mkRat (281661) 1000000), (mkRat (12019) 31250)), ((mkRat (4701) 50000), (mkRat (24471) 125000)), ((mkRat (97221) 200000), (mkRat (750569) 1000000)), ((mkRat (211843) 500000), (mkRat (862021) 1000000)), ((mkRat (71733) 500000), (mkRat (492569) 1000000)), ((mkRat (813993) 1000000), 1), ((mkRat (507651) 1000000), (mkRat (842303) 1000000)), ((mkRat (629511) 1000000), (mkRat (435699) 500000)), ((mkRat (96501) 125000), 1), ((mkRat (553721) 1000000), (mkRat (424191) 500000)), ((mkRat (108617) 250000), (mkRat (99487) 125000))]
theorem bittt_node_rmpppppppmmmStage1Cut15_checked : fastRefineBox (bittt_node_rmpppppppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage1CutBox14 bittt_node_rmpppppppmmmStage1CutData15 = some bittt_node_rmpppppppmmmStage1CutBox15 := by
  decide +kernel

def bittt_node_rmpppppppmmmStage1CutData16 : List Cut := (bittt_node_rmpppppppmmmStage1.coordinate.updates.drop 75).take 2
def bittt_node_rmpppppppmmmStage1CutBox16 : Box := [((mkRat (362591) 500000), (mkRat (494571) 500000)), ((mkRat (94569) 250000), (mkRat (77963) 100000)), ((mkRat (23851) 200000), (mkRat (245477) 1000000)), ((mkRat (281661) 1000000), (mkRat (12019) 31250)), ((mkRat (4701) 50000), (mkRat (24471) 125000)), ((mkRat (97221) 200000), (mkRat (750569) 1000000)), ((mkRat (211843) 500000), (mkRat (862021) 1000000)), ((mkRat (71733) 500000), (mkRat (492569) 1000000)), ((mkRat (407241) 500000), 1), ((mkRat (507651) 1000000), (mkRat (842303) 1000000)), ((mkRat (629511) 1000000), (mkRat (435699) 500000)), ((mkRat (38627) 50000), 1), ((mkRat (553721) 1000000), (mkRat (424191) 500000)), ((mkRat (108617) 250000), (mkRat (99487) 125000))]
theorem bittt_node_rmpppppppmmmStage1Cut16_checked : fastRefineBox (bittt_node_rmpppppppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage1CutBox15 bittt_node_rmpppppppmmmStage1CutData16 = some bittt_node_rmpppppppmmmStage1CutBox16 := by
  decide +kernel

theorem bittt_node_rmpppppppmmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppppppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage1Input bittt_node_rmpppppppmmmStage1.coordinate.updates = some bittt_node_rmpppppppmmmStage1.coordinate.final := by
  let chunks := bittt_node_rmpppppppmmmStage1CutData1 ++ (bittt_node_rmpppppppmmmStage1CutData2 ++ (bittt_node_rmpppppppmmmStage1CutData3 ++ (bittt_node_rmpppppppmmmStage1CutData4 ++ (bittt_node_rmpppppppmmmStage1CutData5 ++ (bittt_node_rmpppppppmmmStage1CutData6 ++ (bittt_node_rmpppppppmmmStage1CutData7 ++ (bittt_node_rmpppppppmmmStage1CutData8 ++ (bittt_node_rmpppppppmmmStage1CutData9 ++ (bittt_node_rmpppppppmmmStage1CutData10 ++ (bittt_node_rmpppppppmmmStage1CutData11 ++ (bittt_node_rmpppppppmmmStage1CutData12 ++ (bittt_node_rmpppppppmmmStage1CutData13 ++ (bittt_node_rmpppppppmmmStage1CutData14 ++ (bittt_node_rmpppppppmmmStage1CutData15 ++ (bittt_node_rmpppppppmmmStage1CutData16)))))))))))))))
  have hUpdates : chunks = bittt_node_rmpppppppmmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppppppmmmStage1CutBox16 = bittt_node_rmpppppppmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppppppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage1Input updates = some bittt_node_rmpppppppmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppppppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppppppmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppppppmmmStage1Cut1_checked (fastRefineBox_compose bittt_node_rmpppppppmmmStage1Cut2_checked (fastRefineBox_compose bittt_node_rmpppppppmmmStage1Cut3_checked (fastRefineBox_compose bittt_node_rmpppppppmmmStage1Cut4_checked (fastRefineBox_compose bittt_node_rmpppppppmmmStage1Cut5_checked (fastRefineBox_compose bittt_node_rmpppppppmmmStage1Cut6_checked (fastRefineBox_compose bittt_node_rmpppppppmmmStage1Cut7_checked (fastRefineBox_compose bittt_node_rmpppppppmmmStage1Cut8_checked (fastRefineBox_compose bittt_node_rmpppppppmmmStage1Cut9_checked (fastRefineBox_compose bittt_node_rmpppppppmmmStage1Cut10_checked (fastRefineBox_compose bittt_node_rmpppppppmmmStage1Cut11_checked (fastRefineBox_compose bittt_node_rmpppppppmmmStage1Cut12_checked (fastRefineBox_compose bittt_node_rmpppppppmmmStage1Cut13_checked (fastRefineBox_compose bittt_node_rmpppppppmmmStage1Cut14_checked (fastRefineBox_compose bittt_node_rmpppppppmmmStage1Cut15_checked (bittt_node_rmpppppppmmmStage1Cut16_checked)))))))))))))))))

theorem bittt_node_rmpppppppmmmStage1Coordinate_checked :
    bittt_node_rmpppppppmmmStage1.coordinate.check .bittt bittt_node_rmpppppppmmmStage1Input bittt_node_rmpppppppmmmStage1Facts6 bittt_node_rmpppppppmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppppppmmmStage1Factors_checked bittt_node_rmpppppppmmmStage1Cuts_checked

theorem bittt_node_rmpppppppmmmStage1_checked : bittt_node_rmpppppppmmmStage1.check .bittt bittt_node_rmpppppppmmmStage1Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppppppmmmStage1Signs_checked bittt_node_rmpppppppmmmStage1Area_checked (bittt_node_rmpppppppmmmStage1Records_eq ▸ bittt_node_rmpppppppmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
