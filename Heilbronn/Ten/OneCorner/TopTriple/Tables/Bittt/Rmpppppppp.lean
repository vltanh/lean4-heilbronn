module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmpppppppp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmppppppppStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-102312427451) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-80764983189) 1000000000000)),
    .box (0, 4, 9) false ((mkRat (-207648957701) 1000000000000)),
    .box (0, 5, 7) false ((mkRat (-100444388731) 500000000000)),
    .box (0, 5, 8) false ((mkRat (-68620085119) 1000000000000)),
    .box (0, 5, 9) false ((mkRat (-39388450953) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-7445488919) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (23446459659) 500000000000)),
    .box (1, 6, 8) true ((mkRat (-1246901187) 40000000000)),
    .box (2, 4, 5) true ((mkRat (-18457934599) 200000000000)),
    .box (2, 5, 7) false ((mkRat (-265186571703) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-14137497471) 62500000000)),
    .box (2, 5, 9) false ((mkRat (-1588330051) 250000000000)),
    .box (3, 4, 5) true ((mkRat (-27766295911) 125000000000)),
    .box (3, 5, 8) false ((mkRat (-9410330227) 50000000000)),
    .box (4, 5, 6) true ((mkRat (-32963998389) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-15595403609) 125000000000)),
    .box (4, 5, 9) true ((mkRat (-32961906363) 500000000000)),
    .box (4, 6, 7) true ((mkRat (8790062747) 100000000000)),
    .box (5, 6, 8) true ((mkRat (43190772639) 1000000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨5, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 8), [], 9, ((1, 8, 9), false)⟩ false ((mkRat (243739110079) 1000000000000)),
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (705959) 1000000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 5) true, ((mkRat (35260744519) 200000000000))),
    (.floor (0, 3, 4) true, ((mkRat (901885514973) 1000000000000))),
    (.floor (0, 3, 5) true, ((mkRat (52337601589) 125000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (536736690741) 1000000000000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (468451471091) 1000000000000))),
    (.floor (0, 4, 9) false, ((mkRat (207648957701) 1000000000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (895777) 1000000))),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 4) false .box, ((mkRat (395207) 1000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (48551711) 50000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (37751287) 50000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (19013286449) 25000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (431535911) 500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (166002479) 250000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (143678962381) 200000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (188296365827) 200000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (440314265889) 500000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (739967) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (820502568341) 1000000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (533516207) 1000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (26675649071) 50000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [19, 6, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (362303) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 5), [41, 21, 12], ⟨areaIndex (0, 1, 5), false, ((mkRat (209207) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [37, 14, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (24603) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [46, 37, 16], ⟨areaIndex (0, 4, 9), false, ((mkRat (47801) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [53, 30, 37], ⟨areaIndex (3, 8, 9), false, ((mkRat (347513) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [17, 2, 19, 0, 39], ⟨areaIndex (1, 3, 5), true, ((mkRat (51129) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [31, 0, 59, 9, 43], ⟨areaIndex (1, 3, 6), true, ((mkRat (99551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [30, 13, 36, 7, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (23887) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [29, 4, 22, 11, 46], ⟨areaIndex (1, 3, 8), true, ((mkRat (14671) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 7⟩), [32, 4, 25, 11, 51], ⟨areaIndex (0, 7, 8), true, ((mkRat (69749) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [35, 4, 22, 63, 46], ⟨areaIndex (1, 7, 8), true, ((mkRat (58369) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [32, 16, 11, 38, 58], ⟨areaIndex (0, 7, 8), true, ((mkRat (168527) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 8), [32, 3, 64, 9, 62, 15, 50], ⟨areaIndex (0, 6, 8), true, ((mkRat (95833) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [28, 16, 36, 11, 30, 65, 46], ⟨areaIndex (3, 7, 9), true, ((mkRat (68927) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [8, 20, 31, 54, 9, 19, 47], ⟨areaIndex (0, 5, 6), true, ((mkRat (14143) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 8), [34, 54, 66, 18, 56, 20, 49], ⟨areaIndex (0, 4, 6), true, ((mkRat (93359) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [65, 30, 38, 7, 16, 28, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (29403) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 38, 28, 16, 10, 37, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (157309) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [60, 9, 40], ⟨areaIndex (0, 1, 6), false, ((mkRat (807449) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [24, 2, 68], ⟨areaIndex (0, 1, 6), true, ((mkRat (37393) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [28, 7, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (317813) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [30, 7, 57], ⟨areaIndex (0, 3, 9), true, ((mkRat (827) 1600))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [36, 61, 70], ⟨areaIndex (0, 4, 7), true, ((mkRat (283547) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [30, 67, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (161927) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 71, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (343309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [40, 60, 9, 73, 61, 23, 30], ⟨areaIndex (4, 6, 9), true, ((mkRat (107521) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [41, 21, 12, 2, 73, 69], ⟨areaIndex (0, 5, 6), true, ((mkRat (28583) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 8, false⟩, [41, 21, 12, 2, 65, 64, 35], ⟨areaIndex (5, 7, 8), true, ((mkRat (116359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [72, 24, 80, 2, 61, 23, 79], ⟨areaIndex (4, 5, 9), true, ((mkRat (111473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [43, 31, 80, 9, 40, 55], ⟨areaIndex (0, 1, 6), false, ((mkRat (38971) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [43, 31, 80, 9, 61, 30, 82], ⟨areaIndex (4, 6, 9), true, ((mkRat (56621) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [43, 31, 80, 9, 65, 32, 81], ⟨areaIndex (6, 7, 8), true, ((mkRat (5259) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [46, 37, 16, 61, 74, 77, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (156819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [46, 37, 16, 61, 15, 33, 85], ⟨areaIndex (6, 7, 9), true, ((mkRat (15429) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [52, 36, 86, 30, 7, 76], ⟨areaIndex (0, 4, 9), true, ((mkRat (51213) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 8, true⟩, [52, 36, 86, 30, 53, 32], ⟨areaIndex (3, 8, 9), false, ((mkRat (331303) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (849893147) 1000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (244861832541) 500000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [73, 41], ⟨areaIndex (0, 4, 6), true, ((mkRat (51883) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [24, 2, 80], ⟨areaIndex (0, 1, 6), true, ((mkRat (75083) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [36, 88, 70], ⟨areaIndex (0, 4, 7), true, ((mkRat (584289) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [30, 86, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (342819) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [36, 84, 87], ⟨areaIndex (4, 6, 7), true, ((mkRat (164837) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [12, 91, 90, 2, 41], ⟨areaIndex (0, 5, 6), true, ((mkRat (11951) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [30, 92, 36, 7, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (129531) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [35, 4, 22, 65, 46], ⟨areaIndex (1, 7, 8), true, ((mkRat (120803) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [32, 16, 11, 38, 89], ⟨areaIndex (0, 7, 8), true, ((mkRat (176773) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 7), [94, 54, 15, 18, 92, 20, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (212141) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [98, 30, 38, 7, 16, 93, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (123893) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 38, 93, 16, 74, 37, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (10523) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [24, 2, 95], ⟨areaIndex (0, 1, 6), true, ((mkRat (30551) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [93, 7, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (5963) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [78, 7, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (9081) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [36, 96, 100], ⟨areaIndex (0, 4, 7), true, ((mkRat (74981) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 101, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (5537) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [41, 21, 12, 2, 102, 99], ⟨areaIndex (0, 5, 6), true, ((mkRat (121813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 8, false⟩, [41, 21, 12, 2, 98, 97, 35], ⟨areaIndex (5, 7, 8), true, ((mkRat (14907) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [83, 24, 107, 2, 96, 23, 84], ⟨areaIndex (4, 5, 9), true, ((mkRat (115229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [43, 31, 107, 9, 96, 30, 109], ⟨areaIndex (4, 6, 9), true, ((mkRat (3631) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [43, 31, 107, 9, 98, 32, 108], ⟨areaIndex (6, 7, 8), true, ((mkRat (13319) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [46, 37, 16, 96, 103, 93, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (84207) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [46, 37, 16, 96, 15, 94, 111], ⟨areaIndex (6, 7, 9), true, ((mkRat (26287) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [52, 36, 112, 30, 7, 105], ⟨areaIndex (0, 4, 9), true, ((mkRat (10471) 40000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [24, 2, 107], ⟨areaIndex (0, 1, 6), true, ((mkRat (307813) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [36, 114, 100], ⟨areaIndex (0, 4, 7), true, ((mkRat (602561) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [30, 112, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (177207) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [36, 110, 113], ⟨areaIndex (4, 6, 7), true, ((mkRat (340627) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [12, 115, 99, 2, 41], ⟨areaIndex (0, 5, 6), true, ((mkRat (24471) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [30, 116, 36, 7, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (262247) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [35, 4, 22, 98, 46], ⟨areaIndex (1, 7, 8), true, ((mkRat (60979) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [32, 16, 104, 38, 89], ⟨areaIndex (0, 7, 8), true, ((mkRat (757) 4000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 7), [118, 54, 15, 18, 116, 20, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (218161) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [122, 30, 38, 7, 16, 117, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (125991) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 38, 117, 16, 103, 37, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (88247) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [24, 2, 119], ⟨areaIndex (0, 1, 6), true, ((mkRat (61671) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [117, 7, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (393227) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [106, 7, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (592243) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [36, 120, 124], ⟨areaIndex (0, 4, 7), true, ((mkRat (607229) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 125, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (181247) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [41, 21, 12, 2, 126, 123], ⟨areaIndex (0, 5, 6), true, ((mkRat (123899) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 8, false⟩, [41, 21, 12, 2, 122, 121, 35], ⟨areaIndex (5, 7, 8), true, ((mkRat (122463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [83, 24, 131, 2, 120, 23, 110], ⟨areaIndex (4, 5, 9), true, ((mkRat (115961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [43, 31, 131, 9, 120, 30, 133], ⟨areaIndex (4, 6, 9), true, ((mkRat (4667) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [43, 31, 131, 9, 122, 32, 132], ⟨areaIndex (6, 7, 8), true, ((mkRat (27121) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [46, 37, 16, 120, 127, 117, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (85831) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [46, 37, 16, 120, 15, 118, 135], ⟨areaIndex (6, 7, 9), true, ((mkRat (133797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [52, 36, 136, 30, 7, 129], ⟨areaIndex (0, 4, 9), true, ((mkRat (263061) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [24, 2, 131], ⟨areaIndex (0, 1, 6), true, ((mkRat (309899) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [36, 138, 124], ⟨areaIndex (0, 4, 7), true, ((mkRat (608043) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [30, 136, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (178831) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [36, 134, 137], ⟨areaIndex (4, 6, 7), true, ((mkRat (21467) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [12, 139, 123, 2, 41], ⟨areaIndex (0, 5, 6), true, ((mkRat (62131) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [30, 140, 36, 7, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (263203) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [35, 4, 22, 122, 46], ⟨areaIndex (1, 7, 8), true, ((mkRat (61853) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [32, 16, 128, 38, 89], ⟨areaIndex (0, 7, 8), true, ((mkRat (96177) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 7), [142, 54, 15, 18, 140, 20, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (109899) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [146, 30, 38, 7, 16, 141, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (25309) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 38, 141, 16, 127, 37, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (89047) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [24, 2, 143], ⟨areaIndex (0, 1, 6), true, ((mkRat (155131) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [141, 7, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (15859) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [130, 7, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (600369) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [36, 144, 148], ⟨areaIndex (0, 4, 7), true, ((mkRat (609293) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 149, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (182047) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [41, 21, 12, 2, 150, 147], ⟨areaIndex (0, 5, 6), true, ((mkRat (124733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 8, false⟩, [41, 21, 12, 2, 146, 145, 35], ⟨areaIndex (5, 7, 8), true, ((mkRat (24721) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [83, 24, 155, 2, 144, 23, 134], ⟨areaIndex (4, 5, 9), true, ((mkRat (116133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [43, 31, 155, 9, 144, 30, 157], ⟨areaIndex (4, 6, 9), true, ((mkRat (58407) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [43, 31, 155, 9, 146, 32, 156], ⟨areaIndex (6, 7, 8), true, ((mkRat (109007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [46, 37, 16, 144, 151, 141, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (43143) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [46, 37, 16, 144, 15, 142, 159], ⟨areaIndex (6, 7, 9), true, ((mkRat (5377) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [52, 36, 160, 30, 7, 153], ⟨areaIndex (0, 4, 9), true, ((mkRat (263421) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [24, 2, 155], ⟨areaIndex (0, 1, 6), true, ((mkRat (310733) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [36, 162, 148], ⟨areaIndex (0, 4, 7), true, ((mkRat (609511) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [30, 160, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (89643) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [36, 158, 161], ⟨areaIndex (4, 6, 7), true, ((mkRat (344239) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [12, 163, 147, 2, 41], ⟨areaIndex (0, 5, 6), true, ((mkRat (31211) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [30, 164, 36, 7, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (263459) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [35, 4, 22, 146, 46], ⟨areaIndex (1, 7, 8), true, ((mkRat (124141) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [32, 16, 152, 38, 89], ⟨areaIndex (0, 7, 8), true, ((mkRat (38927) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 7), [166, 54, 15, 18, 164, 20, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (110119) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [170, 30, 38, 7, 16, 165, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (126823) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 38, 165, 16, 151, 37, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (89271) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [24, 2, 167], ⟨areaIndex (0, 1, 6), true, ((mkRat (77711) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [165, 7, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (79477) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [154, 7, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (601969) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [36, 168, 172], ⟨areaIndex (0, 4, 7), true, ((mkRat (122021) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 173, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (182271) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [41, 21, 12, 2, 174, 171], ⟨areaIndex (0, 5, 6), true, ((mkRat (62487) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 8, false⟩, [41, 21, 12, 2, 170, 169, 35], ⟨areaIndex (5, 7, 8), true, ((mkRat (31061) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [83, 24, 179, 2, 168, 23, 158], ⟨areaIndex (4, 5, 9), true, ((mkRat (5809) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [43, 31, 179, 9, 168, 30, 181], ⟨areaIndex (4, 6, 9), true, ((mkRat (116851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [43, 31, 179, 9, 170, 32, 180], ⟨areaIndex (6, 7, 8), true, ((mkRat (109367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [46, 37, 16, 168, 175, 165, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (172827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [46, 37, 16, 168, 15, 166, 183], ⟨areaIndex (6, 7, 9), true, ((mkRat (134681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [52, 36, 184, 30, 7, 177], ⟨areaIndex (0, 4, 9), true, ((mkRat (131781) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [24, 2, 179], ⟨areaIndex (0, 1, 6), true, ((mkRat (155487) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [36, 186, 172], ⟨areaIndex (0, 4, 7), true, ((mkRat (19069) 31250))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [30, 184, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (358827) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [36, 182, 185], ⟨areaIndex (4, 6, 7), true, ((mkRat (86133) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [12, 187, 171, 2, 41], ⟨areaIndex (0, 5, 6), true, ((mkRat (31251) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [30, 188, 36, 7, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (13179) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [35, 4, 22, 170, 46], ⟨areaIndex (1, 7, 8), true, ((mkRat (6223) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [32, 16, 176, 38, 89], ⟨areaIndex (0, 7, 8), true, ((mkRat (48771) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 7), [190, 54, 15, 18, 188, 20, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (220419) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [194, 30, 38, 7, 16, 189, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (253769) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 38, 189, 16, 175, 37, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (178667) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [24, 2, 191], ⟨areaIndex (0, 1, 6), true, ((mkRat (77751) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [189, 7, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (9941) 25000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [178, 7, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (602417) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [36, 192, 196], ⟨areaIndex (0, 4, 7), true, ((mkRat (610349) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 197, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (364667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [41, 21, 12, 2, 198, 195], ⟨areaIndex (0, 5, 6), true, ((mkRat (62527) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 8, false⟩, [41, 21, 12, 2, 194, 193, 35], ⟨areaIndex (5, 7, 8), true, ((mkRat (4977) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [83, 24, 203, 2, 192, 23, 182], ⟨areaIndex (4, 5, 9), true, ((mkRat (116199) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [43, 31, 203, 9, 192, 30, 205], ⟨areaIndex (4, 6, 9), true, ((mkRat (29217) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [43, 31, 203, 9, 194, 32, 204], ⟨areaIndex (6, 7, 8), true, ((mkRat (27361) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [46, 37, 16, 192, 199, 189, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (86449) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [46, 37, 16, 192, 15, 190, 207], ⟨areaIndex (6, 7, 9), true, ((mkRat (33689) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [52, 36, 208, 30, 7, 201], ⟨areaIndex (0, 4, 9), true, ((mkRat (52721) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [24, 2, 203], ⟨areaIndex (0, 1, 6), true, ((mkRat (155527) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [36, 210, 196], ⟨areaIndex (0, 4, 7), true, ((mkRat (305187) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [30, 208, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (179449) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [36, 206, 209], ⟨areaIndex (4, 6, 7), true, ((mkRat (21539) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [12, 211, 195, 2, 41], ⟨areaIndex (0, 5, 6), true, ((mkRat (62533) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [202, 1, 22, 7, 46], ⟨areaIndex (1, 3, 4), true, ((mkRat (13977) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [30, 212, 36, 7, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (263609) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [35, 4, 22, 194, 46], ⟨areaIndex (1, 7, 8), true, ((mkRat (124523) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [32, 16, 200, 38, 89], ⟨areaIndex (0, 7, 8), true, ((mkRat (19521) 100000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 7), [214, 54, 15, 18, 212, 20, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (220471) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [219, 30, 38, 7, 16, 213, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (253803) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 38, 213, 16, 199, 37, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (89351) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [24, 2, 215], ⟨areaIndex (0, 1, 6), true, ((mkRat (155533) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [213, 7, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (397711) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [202, 7, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (301271) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [36, 217, 221], ⟨areaIndex (0, 4, 7), true, ((mkRat (152603) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 222, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (182351) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [41, 21, 12, 2, 223, 220], ⟨areaIndex (0, 5, 6), true, ((mkRat (125081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 8, false⟩, [41, 21, 12, 2, 219, 218, 35], ⟨areaIndex (5, 7, 8), true, ((mkRat (12447) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [83, 24, 228, 2, 217, 23, 206], ⟨areaIndex (4, 5, 9), true, ((mkRat (29051) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [43, 31, 228, 9, 217, 30, 230], ⟨areaIndex (4, 6, 9), true, ((mkRat (14609) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [43, 31, 228, 9, 219, 32, 229], ⟨areaIndex (6, 7, 8), true, ((mkRat (21893) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [46, 37, 16, 217, 224, 213, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (86459) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [46, 37, 16, 217, 15, 214, 232], ⟨areaIndex (6, 7, 9), true, ((mkRat (67389) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [52, 36, 233, 30, 7, 226], ⟨areaIndex (0, 4, 9), true, ((mkRat (4119) 15625))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [24, 2, 228], ⟨areaIndex (0, 1, 6), true, ((mkRat (311081) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [36, 235, 221], ⟨areaIndex (0, 4, 7), true, ((mkRat (610419) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [30, 233, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (179459) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [36, 231, 234], ⟨areaIndex (4, 6, 7), true, ((mkRat (6893) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [12, 236, 220, 2, 41], ⟨areaIndex (0, 5, 6), true, ((mkRat (31271) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [238, 0, 216, 224, 42], ⟨areaIndex (1, 3, 7), true, ((mkRat (46929) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [227, 1, 22, 7, 46], ⟨areaIndex (1, 3, 4), true, ((mkRat (139777) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [30, 237, 36, 7, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (263617) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [35, 4, 22, 219, 46], ⟨areaIndex (1, 7, 8), true, ((mkRat (124541) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [32, 16, 225, 38, 89], ⟨areaIndex (0, 7, 8), true, ((mkRat (39049) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 7), [239, 54, 15, 18, 237, 20, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (110243) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [245, 30, 38, 7, 16, 238, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (63453) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 38, 238, 16, 224, 37, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (22339) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [24, 2, 240], ⟨areaIndex (0, 1, 6), true, ((mkRat (77771) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [238, 7, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (397731) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [227, 7, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (602577) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [36, 243, 247], ⟨areaIndex (0, 4, 7), true, ((mkRat (610429) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 248, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (45589) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [41, 21, 12, 2, 249, 246], ⟨areaIndex (0, 5, 6), true, ((mkRat (3909) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [41, 21, 12, 2, 250, 241, 238], ⟨areaIndex (3, 5, 7), true, ((mkRat (371937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 8, false⟩, [41, 21, 12, 2, 245, 244, 35], ⟨areaIndex (5, 7, 8), true, ((mkRat (62241) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [83, 24, 254, 2, 243, 23, 231], ⟨areaIndex (4, 5, 9), true, ((mkRat (58103) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [43, 31, 254, 9, 250, 255], ⟨areaIndex (3, 6, 7), true, ((mkRat (94803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [43, 31, 254, 9, 243, 30, 257], ⟨areaIndex (4, 6, 9), true, ((mkRat (58437) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [43, 31, 254, 9, 245, 32, 256], ⟨areaIndex (6, 7, 8), true, ((mkRat (109471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [44, 258, 15, 9, 16, 248, 38], ⟨areaIndex (6, 8, 9), true, ((mkRat (103481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [46, 37, 16, 243, 250, 238, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (43231) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [46, 37, 16, 243, 15, 239, 260], ⟨areaIndex (6, 7, 9), true, ((mkRat (2106) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [52, 36, 262, 30, 7, 252], ⟨areaIndex (0, 4, 9), true, ((mkRat (263619) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [24, 2, 254], ⟨areaIndex (0, 1, 6), true, ((mkRat (19443) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [36, 264, 247], ⟨areaIndex (0, 4, 7), true, ((mkRat (610431) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [30, 262, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (89731) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [36, 259, 263], ⟨areaIndex (4, 6, 7), true, ((mkRat (172329) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [37, 259, 261], ⟨areaIndex (4, 6, 8), true, ((mkRat (62671) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [12, 265, 246, 2, 41], ⟨areaIndex (0, 5, 6), true, ((mkRat (125089) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [267, 0, 242, 250, 42], ⟨areaIndex (1, 3, 7), true, ((mkRat (46931) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [32, 16, 251, 38, 89], ⟨areaIndex (0, 7, 8), true, ((mkRat (39051) 200000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 7), [268, 54, 15, 18, 266, 20, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (22049) 100000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [272, 30, 38, 7, 16, 267, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (50763) 200000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [1, 248, 22, 75, 4, 30, 46], ⟨areaIndex (1, 3, 9), true, ((mkRat (244683) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 38, 267, 16, 250, 37, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (35743) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [24, 2, 270], ⟨areaIndex (0, 1, 6), true, ((mkRat (311089) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [267, 7, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (397737) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [253, 7, 46], ⟨areaIndex (0, 3, 8), true, ((mkRat (602587) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [36, 264, 274], ⟨areaIndex (0, 4, 7), true, ((mkRat (305217) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [276, 275, 26], ⟨areaIndex (1, 3, 8), true, ((mkRat (258199) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 276, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (72943) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [41, 21, 12, 2, 277, 273], ⟨areaIndex (0, 5, 6), true, ((mkRat (125091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [41, 21, 12, 2, 278, 271, 267], ⟨areaIndex (3, 5, 7), true, ((mkRat (74389) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 8, false⟩, [41, 21, 12, 2, 279, 281, 282], ⟨areaIndex (3, 5, 8), true, ((mkRat (7131) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [43, 31, 283, 9, 278, 284], ⟨areaIndex (3, 6, 7), true, ((mkRat (18961) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 8, false⟩, [43, 31, 283, 9, 279, 285], ⟨areaIndex (3, 6, 8), true, ((mkRat (65219) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [46, 37, 16, 264, 278, 267, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (6917) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [52, 36, 288, 30, 7, 280], ⟨areaIndex (0, 4, 9), true, ((mkRat (13181) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [24, 2, 283], ⟨areaIndex (0, 1, 6), true, ((mkRat (311091) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [37, 289, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (22481) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [30, 288, 36], ⟨areaIndex (3, 4, 7), true, ((mkRat (14357) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [32, 16, 279, 38, 89], ⟨areaIndex (0, 7, 8), true, ((mkRat (97629) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [293, 30, 38, 7, 16, 292, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (31727) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 38, 292, 16, 278, 37, 45], ⟨areaIndex (3, 8, 9), true, ((mkRat (44679) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [292, 7, 45], ⟨areaIndex (0, 3, 7), true, ((mkRat (198869) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [30, 295, 37], ⟨areaIndex (3, 4, 8), true, ((mkRat (91179) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [46, 37, 16, 289, 296, 292, 32], ⟨areaIndex (3, 7, 9), true, ((mkRat (86463) 500000))⟩⟩]⟩,
   ⟨[⟨.endpoint 291 (0, 4, 8) false, [((mkRat (-22481) 50000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 4 (0, 1, 8) false, [((mkRat (-347) 500), []), (1, [0, 10])]⟩,
    ⟨.endpoint 292 (3, 4, 7) false, [((mkRat (-54357) 40000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 297 (3, 4, 8) false, [((mkRat (-341179) 250000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 22 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 27 (2, 3, 5) true, [((mkRat (-279) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 21 (1, 4, 5) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 286 (3, 6, 7) false, [((mkRat (-18961) 200000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 269 (4, 6, 8) true, [((mkRat (-62671) 200000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 290 (0, 1, 6) false, [((mkRat (-311091) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 298 (3, 7, 9) true, [((mkRat (-86463) 500000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 30 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 295 (3, 8, 9) true, [((mkRat (-44679) 250000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 9 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 12 (0, 4, 5) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 294 (0, 7, 9) true, [((mkRat (-31727) 125000), []), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 287 (3, 6, 8) false, [((mkRat (-65219) 500000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 35 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 38 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 36 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 16 (0, 8, 9) true, [((mkRat (-93) 1000), []), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 32 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩],
    [⟨0, 10, true, ((mkRat (659929) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (4961) 6250))⟩,
    ⟨1, 10, true, ((mkRat (347) 500))⟩,
    ⟨2, 8, true, ((mkRat (402591) 500000))⟩,
    ⟨2, 9, true, ((mkRat (120327) 200000))⟩,
    ⟨3, 11, true, ((mkRat (191471) 250000))⟩,
    ⟨4, 0, false, ((mkRat (31219) 31250))⟩,
    ⟨5, 4, true, ((mkRat (23273) 250000))⟩,
    ⟨6, 1, false, ((mkRat (35829) 40000))⟩,
    ⟨7, 5, false, ((mkRat (382107) 500000))⟩,
    ⟨8, 6, false, ((mkRat (881093) 1000000))⟩,
    ⟨9, 7, false, ((mkRat (118409) 250000))⟩,
    ⟨10, 6, true, ((mkRat (311399) 1000000))⟩,
    ⟨11, 12, false, ((mkRat (383153) 500000))⟩,
    ⟨12, 13, true, ((mkRat (523281) 1000000))⟩,
    ⟨13, 12, false, ((mkRat (148351) 200000))⟩,
    ⟨14, 7, true, ((mkRat (125329) 1000000))⟩,
    ⟨15, 4, false, ((mkRat (209023) 1000000))⟩,
    ⟨15, 5, true, ((mkRat (58859) 125000))⟩,
    ⟨16, 13, true, ((mkRat (572897) 1000000))⟩,
    ⟨17, 6, false, ((mkRat (438263) 500000))⟩,
    ⟨1, 10, true, ((mkRat (694689) 1000000))⟩,
    ⟨18, 3, true, ((mkRat (279277) 1000000))⟩,
    ⟨2, 8, true, ((mkRat (805411) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (300913) 500000))⟩,
    ⟨3, 11, true, ((mkRat (766139) 1000000))⟩,
    ⟨19, 9, false, ((mkRat (843709) 1000000))⟩,
    ⟨4, 0, false, ((mkRat (998797) 1000000))⟩,
    ⟨5, 4, true, ((mkRat (11639) 125000))⟩,
    ⟨6, 1, false, ((mkRat (895621) 1000000))⟩,
    ⟨7, 5, false, ((mkRat (382057) 500000))⟩,
    ⟨9, 7, false, ((mkRat (473391) 1000000))⟩,
    ⟨10, 6, true, ((mkRat (62293) 200000))⟩,
    ⟨20, 11, true, ((mkRat (390521) 500000))⟩,
    ⟨12, 12, true, ((mkRat (265289) 500000))⟩,
    ⟨21, 13, false, ((mkRat (204117) 250000))⟩,
    ⟨13, 12, false, ((mkRat (734797) 1000000))⟩,
    ⟨15, 4, false, ((mkRat (26123) 125000))⟩,
    ⟨15, 5, true, ((mkRat (235461) 500000))⟩,
    ⟨16, 13, true, ((mkRat (573131) 1000000))⟩,
    ⟨22, 13, true, ((mkRat (580341) 1000000))⟩,
    ⟨17, 6, false, ((mkRat (876413) 1000000))⟩,
    ⟨23, 2, false, ((mkRat (61993) 250000))⟩,
    ⟨24, 1, true, ((mkRat (187521) 500000))⟩,
    ⟨24, 2, true, ((mkRat (51919) 500000))⟩,
    ⟨1, 10, true, ((mkRat (138967) 200000))⟩,
    ⟨18, 3, true, ((mkRat (34917) 125000))⟩,
    ⟨25, 10, false, ((mkRat (874303) 1000000))⟩,
    ⟨2, 8, true, ((mkRat (805533) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (120377) 200000))⟩,
    ⟨19, 9, false, ((mkRat (843689) 1000000))⟩,
    ⟨4, 0, false, ((mkRat (123313) 125000))⟩,
    ⟨5, 4, true, ((mkRat (1473) 15625))⟩,
    ⟨6, 1, false, ((mkRat (447297) 500000))⟩,
    ⟨7, 5, false, ((mkRat (758321) 1000000))⟩,
    ⟨9, 7, false, ((mkRat (118331) 250000))⟩,
    ⟨10, 6, true, ((mkRat (157673) 500000))⟩,
    ⟨20, 11, true, ((mkRat (157199) 200000))⟩,
    ⟨12, 12, true, ((mkRat (265351) 500000))⟩,
    ⟨21, 13, false, ((mkRat (51027) 62500))⟩,
    ⟨13, 12, false, ((mkRat (366871) 500000))⟩,
    ⟨14, 7, true, ((mkRat (7859) 62500))⟩,
    ⟨15, 4, false, ((mkRat (103347) 500000))⟩,
    ⟨15, 5, true, ((mkRat (236929) 500000))⟩,
    ⟨22, 13, true, ((mkRat (583469) 1000000))⟩,
    ⟨17, 6, false, ((mkRat (876151) 1000000))⟩,
    ⟨23, 2, false, ((mkRat (247911) 1000000))⟩,
    ⟨23, 3, false, ((mkRat (79039) 200000))⟩],
    [((mkRat (4961) 6250), (mkRat (123313) 125000)), ((mkRat (187521) 500000), (mkRat (447297) 500000)), ((mkRat (51919) 500000), (mkRat (247911) 1000000)), ((mkRat (34917) 125000), (mkRat (79039) 200000)), ((mkRat (1473) 15625), (mkRat (103347) 500000)), ((mkRat (236929) 500000), (mkRat (758321) 1000000)), ((mkRat (157673) 500000), (mkRat (876151) 1000000)), ((mkRat (7859) 62500), (mkRat (118331) 250000)), ((mkRat (805533) 1000000), 1), ((mkRat (120377) 200000), (mkRat (843689) 1000000)), ((mkRat (138967) 200000), (mkRat (874303) 1000000)), ((mkRat (157199) 200000), 1), ((mkRat (265351) 500000), (mkRat (366871) 500000)), ((mkRat (583469) 1000000), (mkRat (51027) 62500))]⟩⟩

def bittt_node_rmppppppppStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (-200783143519) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-6414536091) 50000000000)),
    .box (0, 4, 9) false ((mkRat (-2600651947) 12500000000)),
    .box (0, 5, 7) false ((mkRat (-51830700537) 250000000000)),
    .box (0, 5, 8) false ((mkRat (-12255912343) 100000000000)),
    .box (0, 5, 9) false ((mkRat (-20681448127) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-81493476509) 500000000000)),
    .box (1, 3, 9) true ((mkRat (5531108857) 500000000000)),
    .box (1, 5, 7) true ((mkRat (11112127263) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-4603855731) 200000000000)),
    .box (1, 5, 9) true ((mkRat (385286559) 15625000000)),
    .box (1, 6, 7) true ((mkRat (-76399103471) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-180899264441) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (3230954637) 40000000000)),
    .box (1, 8, 9) false ((mkRat (14474948279) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-47886065187) 500000000000)),
    .box (2, 4, 9) false ((mkRat (72508164869) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-152658870129) 500000000000)),
    .box (2, 5, 8) false ((mkRat (-141928578827) 500000000000)),
    .box (2, 5, 9) false ((mkRat (-15677672471) 125000000000)),
    .box (2, 7, 9) true ((mkRat (51453091021) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-114401301997) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-135552999027) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-3333222821) 125000000000)),
    .box (3, 6, 8) false ((mkRat (28269732897) 1000000000000)),
    .box (4, 5, 6) true ((mkRat (-23480829391) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-128634857313) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-67351947821) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-6159844637) 250000000000)),
    .box (5, 6, 7) true ((mkRat (-1423016963) 100000000000)),
    .box (5, 6, 8) true ((mkRat (-17087488309) 500000000000)),
    .box (5, 6, 9) true ((mkRat (6178646847) 250000000000)),
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(5, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (4961) 6250))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 8) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 5) true, ((mkRat (44429163009) 250000000000))),
    (.floor (0, 3, 4) true, ((mkRat (180405362471) 200000000000))),
    (.floor (0, 3, 5) true, ((mkRat (211308141883) 500000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 7) true, ((mkRat (176987) 500000))),
    (.floor (0, 3, 8) true, ((mkRat (569245668967) 1000000000000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (94422265129) 200000000000))),
    (.floor (0, 4, 9) false, ((mkRat (2600651947) 12500000000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (17539228011) 62500000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (55157534961) 62500000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (123313) 125000))),
    (.cap (0, 1, 4) false .box, ((mkRat (9746536207) 25000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (60687144277) 62500000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (11695812251) 15625000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (380022032173) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (20796796291) 25000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (16368657517) 25000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (354750302047) 500000000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (93294237677) 100000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (5490548849) 6250000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (739851) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (404720437183) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (66647997633) 125000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (266593408327) 500000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [19, 6, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (90929) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 4) 5), [40, 21, 12], ⟨areaIndex (0, 1, 5), false, ((mkRat (101931) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [36, 14, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (98513) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [52, 29, 36], ⟨areaIndex (3, 8, 9), false, ((mkRat (347187) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [17, 2, 19, 0, 38], ⟨areaIndex (1, 3, 5), true, ((mkRat (113047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [30, 0, 57, 9, 42], ⟨areaIndex (1, 3, 6), true, ((mkRat (14083) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [29, 13, 35, 7, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (119841) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [28, 4, 22, 11, 45], ⟨areaIndex (1, 3, 8), true, ((mkRat (188291) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 7⟩), [31, 4, 25, 11, 50], ⟨areaIndex (0, 7, 8), true, ((mkRat (145139) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [34, 4, 22, 61, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (119191) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [31, 16, 11, 37, 56], ⟨areaIndex (0, 7, 8), true, ((mkRat (177393) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 8), [31, 3, 62, 9, 60, 15, 49], ⟨areaIndex (0, 6, 8), true, ((mkRat (97389) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [27, 16, 35, 11, 29, 63, 45], ⟨areaIndex (3, 7, 9), true, ((mkRat (145681) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [8, 20, 30, 53, 9, 19, 46], ⟨areaIndex (0, 5, 6), true, ((mkRat (115261) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 8), [33, 53, 64, 18, 55, 20, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (188339) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [63, 29, 37, 7, 16, 27, 52], ⟨areaIndex (0, 7, 9), true, ((mkRat (236939) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 37, 27, 16, 10, 36, 44], ⟨areaIndex (3, 8, 9), true, ((mkRat (171607) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [58, 9, 39], ⟨areaIndex (0, 1, 6), false, ((mkRat (19521) 25000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [24, 2, 66], ⟨areaIndex (0, 1, 6), true, ((mkRat (301261) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [35, 59, 68], ⟨areaIndex (0, 4, 7), true, ((mkRat (569621) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [29, 65, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (331681) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 69, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (357607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [39, 58, 9, 71, 59, 23, 29], ⟨areaIndex (4, 6, 9), true, ((mkRat (109751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, true⟩, [40, 21, 12, 2, 39, 41], ⟨areaIndex (0, 3, 5), false, ((mkRat (373739) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [40, 21, 12, 2, 71, 67], ⟨areaIndex (0, 5, 6), true, ((mkRat (14599) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 8, false⟩, [40, 21, 12, 2, 63, 62, 34], ⟨areaIndex (5, 7, 8), true, ((mkRat (119379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [70, 24, 77, 2, 59, 23, 75], ⟨areaIndex (4, 5, 9), true, ((mkRat (22493) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 0, 1, false⟩, [76, 30, 77, 9, 39, 54], ⟨areaIndex (0, 1, 6), false, ((mkRat (76639) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [76, 30, 77, 9, 59, 29, 79], ⟨areaIndex (4, 6, 9), true, ((mkRat (113671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [76, 30, 77, 9, 63, 31, 78], ⟨areaIndex (6, 7, 8), true, ((mkRat (53391) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 36, 16, 59, 10, 73, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (16397) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [45, 36, 16, 59, 15, 32, 82], ⟨areaIndex (6, 7, 9), true, ((mkRat (7779) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [51, 35, 83, 29, 7, 72], ⟨areaIndex (0, 4, 9), true, ((mkRat (25669) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 8, true⟩, [51, 35, 83, 29, 52, 31], ⟨areaIndex (3, 8, 9), false, ((mkRat (66193) 200000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (13141033969) 15625000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (5558674567) 12500000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [71, 40], ⟨areaIndex (0, 4, 6), true, ((mkRat (210249) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [24, 2, 77], ⟨areaIndex (0, 1, 6), true, ((mkRat (37849) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [35, 85, 68], ⟨areaIndex (0, 4, 7), true, ((mkRat (586629) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 83, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (34997) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [35, 81, 84], ⟨areaIndex (4, 6, 7), true, ((mkRat (66227) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [12, 88, 87, 2, 40], ⟨areaIndex (0, 5, 6), true, ((mkRat (7649) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [29, 89, 35, 7, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (259657) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [34, 4, 22, 63, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (30943) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [31, 16, 11, 37, 86], ⟨areaIndex (0, 7, 8), true, ((mkRat (23261) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 7), [91, 53, 15, 18, 89, 20, 47], ⟨areaIndex (0, 4, 6), true, ((mkRat (53887) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [95, 29, 37, 7, 16, 90, 52], ⟨areaIndex (0, 7, 9), true, ((mkRat (125417) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 37, 90, 16, 10, 36, 44], ⟨areaIndex (3, 8, 9), true, ((mkRat (179541) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [24, 2, 92], ⟨areaIndex (0, 1, 6), true, ((mkRat (9637) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [90, 7, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (105031) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [74, 7, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (604887) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [35, 93, 97], ⟨areaIndex (0, 4, 7), true, ((mkRat (603491) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 98, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (365541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [40, 21, 12, 2, 99, 96], ⟨areaIndex (0, 5, 6), true, ((mkRat (62491) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 8, false⟩, [40, 21, 12, 2, 95, 94, 34], ⟨areaIndex (5, 7, 8), true, ((mkRat (61273) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [80, 24, 104, 2, 93, 23, 81], ⟨areaIndex (4, 5, 9), true, ((mkRat (115731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [76, 30, 104, 9, 93, 29, 106], ⟨areaIndex (4, 6, 9), true, ((mkRat (116563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [76, 30, 104, 9, 95, 31, 105], ⟨areaIndex (6, 7, 8), true, ((mkRat (108257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 36, 16, 93, 100, 90, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (43991) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [45, 36, 16, 93, 15, 91, 108], ⟨areaIndex (6, 7, 9), true, ((mkRat (1063) 8000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [51, 35, 109, 29, 7, 102], ⟨areaIndex (0, 4, 9), true, ((mkRat (131299) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [24, 2, 104], ⟨areaIndex (0, 1, 6), true, ((mkRat (155491) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [35, 111, 97], ⟨areaIndex (0, 4, 7), true, ((mkRat (18951) 31250))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 109, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (90491) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [35, 107, 110], ⟨areaIndex (4, 6, 7), true, ((mkRat (171219) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [12, 112, 96, 2, 40], ⟨areaIndex (0, 5, 6), true, ((mkRat (125601) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [29, 113, 35, 7, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (263111) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [34, 4, 22, 95, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (125007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [31, 16, 101, 37, 86], ⟨areaIndex (0, 7, 8), true, ((mkRat (196103) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 7), [115, 53, 15, 18, 113, 20, 47], ⟨areaIndex (0, 4, 6), true, ((mkRat (27741) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [119, 29, 37, 7, 16, 114, 52], ⟨areaIndex (0, 7, 9), true, ((mkRat (254673) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 37, 114, 16, 100, 36, 44], ⟨areaIndex (3, 8, 9), true, ((mkRat (188277) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [24, 2, 116], ⟨areaIndex (0, 1, 6), true, ((mkRat (311601) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [114, 7, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (216059) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [103, 7, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (612821) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [35, 117, 121], ⟨areaIndex (0, 4, 7), true, ((mkRat (19087) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 122, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (374277) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [40, 21, 12, 2, 123, 120], ⟨areaIndex (0, 5, 6), true, ((mkRat (127271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 8, false⟩, [40, 21, 12, 2, 119, 118, 34], ⟨areaIndex (5, 7, 8), true, ((mkRat (125229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [80, 24, 128, 2, 117, 23, 107], ⟨areaIndex (4, 5, 9), true, ((mkRat (116501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [76, 30, 128, 9, 117, 29, 130], ⟨areaIndex (4, 6, 9), true, ((mkRat (3659) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [76, 30, 128, 9, 119, 31, 129], ⟨areaIndex (6, 7, 8), true, ((mkRat (109837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 36, 16, 117, 124, 114, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (179371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [45, 36, 16, 117, 15, 115, 132], ⟨areaIndex (6, 7, 9), true, ((mkRat (33799) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [51, 35, 133, 29, 7, 126], ⟨areaIndex (0, 4, 9), true, ((mkRat (26387) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [24, 2, 128], ⟨areaIndex (0, 1, 6), true, ((mkRat (313271) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [35, 135, 121], ⟨areaIndex (0, 4, 7), true, ((mkRat (611543) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 133, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (365371) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [35, 131, 134], ⟨areaIndex (4, 6, 7), true, ((mkRat (86321) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [12, 136, 120, 2, 40], ⟨areaIndex (0, 5, 6), true, ((mkRat (127669) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [29, 137, 35, 7, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (132001) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [34, 4, 22, 119, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (12643) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [31, 16, 125, 37, 86], ⟨areaIndex (0, 7, 8), true, ((mkRat (198333) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 7), [139, 53, 15, 18, 137, 20, 47], ⟨areaIndex (0, 4, 6), true, ((mkRat (223547) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [143, 29, 37, 7, 16, 138, 52], ⟨areaIndex (0, 7, 9), true, ((mkRat (255657) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 37, 138, 16, 124, 36, 44], ⟨areaIndex (3, 8, 9), true, ((mkRat (189999) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [24, 2, 140], ⟨areaIndex (0, 1, 6), true, ((mkRat (313669) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [138, 7, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (17421) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [127, 7, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (621557) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [35, 141, 145], ⟨areaIndex (0, 4, 7), true, ((mkRat (612659) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 146, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (375999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [40, 21, 12, 2, 147, 144], ⟨areaIndex (0, 5, 6), true, ((mkRat (2563) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 8, false⟩, [40, 21, 12, 2, 143, 142, 34], ⟨areaIndex (5, 7, 8), true, ((mkRat (126101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [80, 24, 152, 2, 141, 23, 131], ⟨areaIndex (4, 5, 9), true, ((mkRat (116673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [76, 30, 152, 9, 141, 29, 154], ⟨areaIndex (4, 6, 9), true, ((mkRat (117221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [76, 30, 152, 9, 143, 31, 153], ⟨areaIndex (6, 7, 8), true, ((mkRat (110223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 36, 16, 141, 148, 138, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (180339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [45, 36, 16, 141, 15, 139, 156], ⟨areaIndex (6, 7, 9), true, ((mkRat (67889) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [51, 35, 157, 29, 7, 150], ⟨areaIndex (0, 4, 9), true, ((mkRat (264197) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [24, 2, 152], ⟨areaIndex (0, 1, 6), true, ((mkRat (6283) 20000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [35, 159, 145], ⟨areaIndex (0, 4, 7), true, ((mkRat (306427) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 157, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (366339) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [35, 155, 158], ⟨areaIndex (4, 6, 7), true, ((mkRat (345999) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [12, 160, 144, 2, 40], ⟨areaIndex (0, 5, 6), true, ((mkRat (25653) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [29, 161, 35, 7, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (264231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [34, 4, 22, 143, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (63373) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [31, 16, 149, 37, 86], ⟨areaIndex (0, 7, 8), true, ((mkRat (50197) 250000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 7), [163, 53, 15, 18, 161, 20, 47], ⟨areaIndex (0, 4, 6), true, ((mkRat (223957) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [167, 29, 37, 7, 16, 162, 52], ⟨areaIndex (0, 7, 9), true, ((mkRat (128127) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 37, 162, 16, 148, 36, 44], ⟨areaIndex (3, 8, 9), true, ((mkRat (23811) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [24, 2, 164], ⟨areaIndex (0, 1, 6), true, ((mkRat (62853) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [162, 7, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (436493) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [151, 7, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (623279) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [35, 165, 169], ⟨areaIndex (0, 4, 7), true, ((mkRat (122697) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 170, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (47061) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [40, 21, 12, 2, 171, 168], ⟨areaIndex (0, 5, 6), true, ((mkRat (12839) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 8, false⟩, [40, 21, 12, 2, 167, 166, 34], ⟨areaIndex (5, 7, 8), true, ((mkRat (63381) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [80, 24, 176, 2, 165, 23, 155], ⟨areaIndex (4, 5, 9), true, ((mkRat (116717) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [76, 30, 176, 9, 165, 29, 178], ⟨areaIndex (4, 6, 9), true, ((mkRat (23451) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [76, 30, 176, 9, 167, 31, 177], ⟨areaIndex (6, 7, 8), true, ((mkRat (110611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 36, 16, 165, 172, 162, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (90307) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [45, 36, 16, 165, 15, 163, 180], ⟨areaIndex (6, 7, 9), true, ((mkRat (136043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [51, 35, 181, 29, 7, 174], ⟨areaIndex (0, 4, 9), true, ((mkRat (264341) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [24, 2, 176], ⟨areaIndex (0, 1, 6), true, ((mkRat (31439) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [35, 183, 169], ⟨areaIndex (0, 4, 7), true, ((mkRat (122719) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 181, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (183307) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [35, 179, 182], ⟨areaIndex (4, 6, 7), true, ((mkRat (173149) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [12, 184, 168, 2, 40], ⟨areaIndex (0, 5, 6), true, ((mkRat (6421) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [29, 185, 35, 7, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (6609) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [34, 4, 22, 167, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (25419) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [31, 16, 173, 37, 86], ⟨areaIndex (0, 7, 8), true, ((mkRat (201271) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 7), [187, 53, 15, 18, 185, 20, 47], ⟨areaIndex (0, 4, 6), true, ((mkRat (224147) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [191, 29, 37, 7, 16, 186, 52], ⟨areaIndex (0, 7, 9), true, ((mkRat (128193) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 37, 186, 16, 172, 36, 44], ⟨areaIndex (3, 8, 9), true, ((mkRat (190627) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [24, 2, 188], ⟨areaIndex (0, 1, 6), true, ((mkRat (15721) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [186, 7, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (13649) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [175, 7, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (77971) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [35, 189, 193], ⟨areaIndex (0, 4, 7), true, ((mkRat (306873) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 194, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (376627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [40, 21, 12, 2, 195, 192], ⟨areaIndex (0, 5, 6), true, ((mkRat (128473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 8, false⟩, [40, 21, 12, 2, 191, 190, 34], ⟨areaIndex (5, 7, 8), true, ((mkRat (1587) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [80, 24, 200, 2, 189, 23, 179], ⟨areaIndex (4, 5, 9), true, ((mkRat (116737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [76, 30, 200, 9, 189, 29, 202], ⟨areaIndex (4, 6, 9), true, ((mkRat (117273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [76, 30, 200, 9, 191, 31, 201], ⟨areaIndex (6, 7, 8), true, ((mkRat (13837) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 36, 16, 189, 196, 186, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (45173) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [45, 36, 16, 189, 15, 187, 204], ⟨areaIndex (6, 7, 9), true, ((mkRat (136123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [51, 35, 205, 29, 7, 198], ⟨areaIndex (0, 4, 9), true, ((mkRat (132193) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [24, 2, 200], ⟨areaIndex (0, 1, 6), true, ((mkRat (314473) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [35, 207, 193], ⟨areaIndex (0, 4, 7), true, ((mkRat (153443) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 205, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (91673) 250000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [35, 203, 206], ⟨areaIndex (4, 6, 7), true, ((mkRat (86599) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [12, 208, 192, 2, 40], ⟨areaIndex (0, 5, 6), true, ((mkRat (25697) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [29, 209, 35, 7, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (264391) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [34, 4, 22, 191, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (31791) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [31, 16, 197, 37, 86], ⟨areaIndex (0, 7, 8), true, ((mkRat (201409) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 7), [211, 53, 15, 18, 209, 20, 47], ⟨areaIndex (0, 4, 6), true, ((mkRat (224203) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [215, 29, 37, 7, 16, 210, 52], ⟨areaIndex (0, 7, 9), true, ((mkRat (256423) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 37, 210, 16, 196, 36, 44], ⟨areaIndex (3, 8, 9), true, ((mkRat (95333) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [24, 2, 212], ⟨areaIndex (0, 1, 6), true, ((mkRat (62897) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [210, 7, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (218423) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [199, 7, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (623907) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [35, 213, 217], ⟨areaIndex (0, 4, 7), true, ((mkRat (306907) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 218, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (188333) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [40, 21, 12, 2, 219, 216], ⟨areaIndex (0, 5, 6), true, ((mkRat (64251) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 8, false⟩, [40, 21, 12, 2, 215, 214, 34], ⟨areaIndex (5, 7, 8), true, ((mkRat (12701) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [80, 24, 224, 2, 213, 23, 203], ⟨areaIndex (4, 5, 9), true, ((mkRat (116743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [76, 30, 224, 9, 213, 29, 226], ⟨areaIndex (4, 6, 9), true, ((mkRat (58639) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [76, 30, 224, 9, 215, 31, 225], ⟨areaIndex (6, 7, 8), true, ((mkRat (110719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 36, 16, 213, 220, 210, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (90357) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [45, 36, 16, 213, 15, 211, 228], ⟨areaIndex (6, 7, 9), true, ((mkRat (136147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [51, 35, 229, 29, 7, 222], ⟨areaIndex (0, 4, 9), true, ((mkRat (132199) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [24, 2, 224], ⟨areaIndex (0, 1, 6), true, ((mkRat (157251) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [35, 231, 217], ⟨areaIndex (0, 4, 7), true, ((mkRat (613821) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 229, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (183357) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [35, 227, 230], ⟨areaIndex (4, 6, 7), true, ((mkRat (13857) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [12, 232, 216, 2, 40], ⟨areaIndex (0, 5, 6), true, ((mkRat (64253) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [223, 1, 22, 7, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (72157) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [29, 233, 35, 7, 51], ⟨areaIndex (0, 4, 9), true, ((mkRat (661) 2500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [34, 4, 22, 215, 45], ⟨areaIndex (1, 7, 8), true, ((mkRat (127183) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [31, 16, 221, 37, 86], ⟨areaIndex (0, 7, 8), true, ((mkRat (25181) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 7), [235, 53, 15, 18, 233, 20, 47], ⟨areaIndex (0, 4, 6), true, ((mkRat (224219) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [240, 29, 37, 7, 16, 234, 52], ⟨areaIndex (0, 7, 9), true, ((mkRat (128217) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 37, 234, 16, 220, 36, 44], ⟨areaIndex (3, 8, 9), true, ((mkRat (190677) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [24, 2, 236], ⟨areaIndex (0, 1, 6), true, ((mkRat (157253) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [234, 7, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (109217) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [35, 238, 242], ⟨areaIndex (0, 4, 7), true, ((mkRat (306917) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 243, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (376677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [40, 21, 12, 2, 244, 241], ⟨areaIndex (0, 5, 6), true, ((mkRat (12851) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 7, 8, false⟩, [40, 21, 12, 2, 240, 239, 34], ⟨areaIndex (5, 7, 8), true, ((mkRat (7939) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [80, 24, 248, 2, 238, 23, 227], ⟨areaIndex (4, 5, 9), true, ((mkRat (23349) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [76, 30, 248, 9, 238, 29, 250], ⟨areaIndex (4, 6, 9), true, ((mkRat (117279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 7, 8, false⟩, [76, 30, 248, 9, 240, 31, 249], ⟨areaIndex (6, 7, 8), true, ((mkRat (55363) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 36, 16, 238, 245, 234, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (180721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 6, 7, false⟩, [45, 36, 16, 238, 15, 235, 252], ⟨areaIndex (6, 7, 9), true, ((mkRat (68077) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [51, 35, 253, 29, 7, 246], ⟨areaIndex (0, 4, 9), true, ((mkRat (132201) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [24, 2, 248], ⟨areaIndex (0, 1, 6), true, ((mkRat (31451) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [35, 255, 242], ⟨areaIndex (0, 4, 7), true, ((mkRat (153459) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 253, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (366721) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [35, 251, 254], ⟨areaIndex (4, 6, 7), true, ((mkRat (346433) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [12, 256, 241, 2, 40], ⟨areaIndex (0, 5, 6), true, ((mkRat (128511) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [258, 0, 237, 245, 41], ⟨areaIndex (1, 3, 7), true, ((mkRat (214821) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [247, 1, 22, 7, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (36079) 125000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 7), [259, 53, 15, 18, 257, 20, 47], ⟨areaIndex (0, 4, 6), true, ((mkRat (7007) 31250))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 37, 258, 16, 245, 36, 44], ⟨areaIndex (3, 8, 9), true, ((mkRat (190681) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [24, 2, 260], ⟨areaIndex (0, 1, 6), true, ((mkRat (314511) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [258, 7, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (699) 1600))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [247, 7, 45], ⟨areaIndex (0, 3, 8), true, ((mkRat (623957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [40, 21, 12, 2, 265, 263], ⟨areaIndex (0, 5, 6), true, ((mkRat (128513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [40, 21, 12, 2, 266, 261, 258], ⟨areaIndex (3, 5, 7), true, ((mkRat (79693) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [76, 30, 268, 9, 266, 269], ⟨areaIndex (3, 6, 7), true, ((mkRat (103931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [43, 270, 15, 9, 16, 264, 37], ⟨areaIndex (6, 8, 9), true, ((mkRat (13119) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [45, 36, 16, 255, 266, 258, 31], ⟨areaIndex (3, 7, 9), true, ((mkRat (180723) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [24, 2, 268], ⟨areaIndex (0, 1, 6), true, ((mkRat (314513) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [29, 272, 35], ⟨areaIndex (3, 4, 7), true, ((mkRat (366723) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [36, 251, 271], ⟨areaIndex (4, 6, 8), true, ((mkRat (315231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [274, 0, 262, 266, 41], ⟨areaIndex (1, 3, 7), true, ((mkRat (26853) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [31, 16, 267, 37, 86], ⟨areaIndex (0, 7, 8), true, ((mkRat (100731) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [277, 29, 37, 7, 16, 274, 52], ⟨areaIndex (0, 7, 9), true, ((mkRat (128219) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [7, 37, 274, 16, 266, 36, 44], ⟨areaIndex (3, 8, 9), true, ((mkRat (95341) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [274, 7, 44], ⟨areaIndex (0, 3, 7), true, ((mkRat (436877) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [29, 279, 36], ⟨areaIndex (3, 4, 8), true, ((mkRat (188341) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [40, 21, 12, 2, 280, 276, 274], ⟨areaIndex (3, 5, 7), true, ((mkRat (99617) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [76, 30, 268, 9, 280, 282], ⟨areaIndex (3, 6, 7), true, ((mkRat (25983) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 5 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 4 (0, 1, 8) false, [((mkRat (-347) 500), []), (1, [0, 10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-279) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 31 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 274 (3, 4, 7) false, [((mkRat (-1366723) 1000000), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 281 (3, 4, 8) false, [((mkRat (-688341) 500000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 34 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 22 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 2 (0, 1, 5) false, [((mkRat (-93) 1000), []), (1, [0, 4])]⟩,
    ⟨.endpoint 26 (2, 3, 5) true, [((mkRat (-279) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 21 (1, 4, 5) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 4]), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 283 (3, 6, 7) false, [((mkRat (-25983) 250000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 275 (4, 6, 8) true, [((mkRat (-315231) 1000000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 273 (0, 1, 6) false, [((mkRat (-314513) 1000000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 37 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.endpoint 29 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 35 (4, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    ⟨.endpoint 279 (3, 8, 9) true, [((mkRat (-95341) 500000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 9 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 12 (0, 4, 5) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 278 (0, 7, 9) true, [((mkRat (-128219) 500000), []), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 16 (0, 8, 9) true, [((mkRat (-93) 1000), []), (1, [10, 13]), (-1, [11, 12])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 1, true, ((mkRat (187567) 500000))⟩,
    ⟨0, 2, true, ((mkRat (103957) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (31751) 40000))⟩,
    ⟨1, 10, true, ((mkRat (351747) 500000))⟩,
    ⟨2, 3, true, ((mkRat (4419) 15625))⟩,
    ⟨3, 8, true, ((mkRat (50923) 62500))⟩,
    ⟨3, 10, false, ((mkRat (874279) 1000000))⟩,
    ⟨4, 8, true, ((mkRat (163439) 200000))⟩,
    ⟨4, 9, true, ((mkRat (307647) 500000))⟩,
    ⟨5, 11, true, ((mkRat (157251) 200000))⟩,
    ⟨6, 9, false, ((mkRat (842763) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (491099) 500000))⟩,
    ⟨8, 4, true, ((mkRat (18937) 200000))⟩,
    ⟨9, 1, false, ((mkRat (893101) 1000000))⟩,
    ⟨10, 5, false, ((mkRat (378091) 500000))⟩,
    ⟨11, 6, false, ((mkRat (34513) 40000))⟩,
    ⟨12, 7, false, ((mkRat (58379) 125000))⟩,
    ⟨13, 6, true, ((mkRat (320213) 1000000))⟩,
    ⟨14, 11, true, ((mkRat (158671) 200000))⟩,
    ⟨15, 12, true, ((mkRat (533531) 1000000))⟩,
    ⟨16, 13, false, ((mkRat (815359) 1000000))⟩,
    ⟨17, 12, false, ((mkRat (719917) 1000000))⟩,
    ⟨18, 7, true, ((mkRat (7893) 62500))⟩,
    ⟨19, 4, false, ((mkRat (2573) 12500))⟩,
    ⟨19, 5, true, ((mkRat (474917) 1000000))⟩,
    ⟨20, 13, true, ((mkRat (146179) 250000))⟩,
    ⟨21, 13, true, ((mkRat (14763) 25000))⟩,
    ⟨22, 2, false, ((mkRat (244261) 1000000))⟩,
    ⟨22, 3, false, ((mkRat (197557) 500000))⟩,
    ⟨0, 1, true, ((mkRat (19037) 50000))⟩,
    ⟨0, 2, true, ((mkRat (104131) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (198449) 250000))⟩,
    ⟨1, 10, true, ((mkRat (353289) 500000))⟩,
    ⟨2, 3, true, ((mkRat (35507) 125000))⟩,
    ⟨3, 8, true, ((mkRat (820477) 1000000))⟩,
    ⟨3, 10, false, ((mkRat (218523) 250000))⟩,
    ⟨4, 9, true, ((mkRat (308177) 500000))⟩,
    ⟨6, 9, false, ((mkRat (842383) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (976301) 1000000))⟩,
    ⟨8, 4, true, ((mkRat (95257) 1000000))⟩,
    ⟨9, 1, false, ((mkRat (886689) 1000000))⟩,
    ⟨10, 5, false, ((mkRat (753273) 1000000))⟩,
    ⟨11, 6, false, ((mkRat (430823) 500000))⟩,
    ⟨12, 7, false, ((mkRat (465743) 1000000))⟩,
    ⟨13, 6, true, ((mkRat (322147) 1000000))⟩,
    ⟨14, 11, true, ((mkRat (799473) 1000000))⟩,
    ⟨15, 12, true, ((mkRat (535423) 1000000))⟩,
    ⟨16, 13, false, ((mkRat (814763) 1000000))⟩,
    ⟨17, 12, false, ((mkRat (179699) 250000))⟩,
    ⟨18, 7, true, ((mkRat (25309) 200000))⟩,
    ⟨19, 4, false, ((mkRat (204629) 1000000))⟩,
    ⟨19, 5, true, ((mkRat (238231) 500000))⟩,
    ⟨21, 13, true, ((mkRat (596111) 1000000))⟩,
    ⟨22, 2, false, ((mkRat (30369) 125000))⟩,
    ⟨22, 3, false, ((mkRat (394997) 1000000))⟩,
    ⟨0, 1, true, ((mkRat (382791) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (26221) 250000))⟩,
    ⟨1, 0, true, ((mkRat (396983) 500000))⟩,
    ⟨1, 10, true, ((mkRat (355423) 500000))⟩,
    ⟨2, 3, true, ((mkRat (71443) 250000))⟩,
    ⟨3, 8, true, ((mkRat (413437) 500000))⟩,
    ⟨3, 10, false, ((mkRat (873899) 1000000))⟩,
    ⟨4, 9, true, ((mkRat (618337) 1000000))⟩,
    ⟨6, 9, false, ((mkRat (841871) 1000000))⟩,
    ⟨7, 0, false, ((mkRat (607) 625))⟩,
    ⟨8, 4, true, ((mkRat (95757) 1000000))⟩,
    ⟨9, 1, false, ((mkRat (35351) 40000))⟩,
    ⟨10, 5, false, ((mkRat (187669) 250000))⟩,
    ⟨11, 6, false, ((mkRat (860117) 1000000))⟩,
    ⟨12, 7, false, ((mkRat (464009) 1000000))⟩,
    ⟨13, 6, true, ((mkRat (323839) 1000000))⟩,
    ⟨14, 11, true, ((mkRat (160937) 200000))⟩,
    ⟨15, 12, true, ((mkRat (8398) 15625))⟩,
    ⟨16, 13, false, ((mkRat (50879) 62500))⟩,
    ⟨17, 12, false, ((mkRat (717773) 1000000))⟩,
    ⟨18, 7, true, ((mkRat (25393) 200000))⟩,
    ⟨19, 4, false, ((mkRat (40703) 200000))⟩,
    ⟨19, 5, true, ((mkRat (477869) 1000000))⟩,
    ⟨21, 13, true, ((mkRat (601323) 1000000))⟩,
    ⟨22, 2, false, ((mkRat (120567) 500000))⟩,
    ⟨22, 3, false, ((mkRat (49311) 125000))⟩],
    [((mkRat (396983) 500000), (mkRat (607) 625)), ((mkRat (382791) 1000000), (mkRat (35351) 40000)), ((mkRat (26221) 250000), (mkRat (120567) 500000)), ((mkRat (71443) 250000), (mkRat (49311) 125000)), ((mkRat (95757) 1000000), (mkRat (40703) 200000)), ((mkRat (477869) 1000000), (mkRat (187669) 250000)), ((mkRat (323839) 1000000), (mkRat (860117) 1000000)), ((mkRat (25393) 200000), (mkRat (464009) 1000000)), ((mkRat (413437) 500000), 1), ((mkRat (618337) 1000000), (mkRat (841871) 1000000)), ((mkRat (355423) 500000), (mkRat (873899) 1000000)), ((mkRat (160937) 200000), 1), ((mkRat (8398) 15625), (mkRat (717773) 1000000)), ((mkRat (601323) 1000000), (mkRat (50879) 62500))]⟩⟩

def bittt_node_rmppppppppEnd : WeightedLeaf :=
  ⟨[.box (0, 3, 9) true ((mkRat (-214121762709) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-17599127201) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-1690105631) 7812500000)),
    .box (0, 5, 7) false ((mkRat (-223804074941) 1000000000000)),
    .box (0, 5, 8) false ((mkRat (-68088133587) 500000000000)),
    .box (0, 5, 9) false ((mkRat (-5697935763) 62500000000)),
    .box (1, 2, 9) true ((mkRat (-7804190429) 40000000000)),
    .box (1, 3, 9) true ((mkRat (-351766143) 15625000000)),
    .box (1, 5, 7) true ((mkRat (-2089581) 40000000000)),
    .box (1, 5, 8) true ((mkRat (-31798942623) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (3187715453) 200000000000)),
    .box (1, 6, 7) true ((mkRat (-115879585963) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-217312311331) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (45536534457) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (5901229867) 500000000000)),
    .box (2, 4, 5) true ((mkRat (-26611541289) 250000000000)),
    .box (2, 4, 9) false ((mkRat (52083473299) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-323066483139) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-60205604571) 200000000000)),
    .box (2, 5, 9) false ((mkRat (-2329603643) 15625000000)),
    .box (2, 7, 9) true ((mkRat (14974309513) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-120248111217) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-301523810767) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (-51207693489) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (5952166967) 1000000000000)),
    .box (4, 5, 6) true ((mkRat (-10716005679) 200000000000)),
    .box (4, 5, 7) true ((mkRat (-138002576581) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-4447381159) 62500000000)),
    .box (4, 6, 7) true ((mkRat (-54041643499) 1000000000000)),
    .box (5, 6, 7) true ((mkRat (-6385356843) 250000000000)),
    .box (5, 6, 8) true ((mkRat (-11588854011) 250000000000)),
    .box (5, 6, 9) true ((mkRat (2331027187) 1000000000000)),
    .box (6, 7, 9) true ((mkRat (39889470559) 500000000000)),
    .support ⟨(0, 2, 9), [], 8, ((2, 8, 9), true)⟩ 7 8 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(5, 6, 9), [], 3, ((3, 6, 9), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(1, 4, 7), [], 9, ((1, 7, 9), false)⟩ false ((mkRat (34414691619) 125000000000)),
    .plucker ⟨8, 0, 1, 6, 9⟩ ((6, 8, 9), true)], ⟨[(.floor (0, 1, 3) false, ((mkRat (396983) 500000))),
    (.cost (0, 1, 4) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 1, 8) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 9) false, ((mkRat (1666931617) 3906250000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 5) true, ((mkRat (182923952379) 1000000000000))),
    (.floor (0, 2, 7) true, ((mkRat (236693838567) 1000000000000))),
    (.floor (0, 2, 8) true, ((mkRat (61605235167) 200000000000))),
    (.floor (0, 3, 4) true, ((mkRat (56554720663) 62500000000))),
    (.floor (0, 3, 5) true, ((mkRat (42879461399) 100000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 7) true, ((mkRat (377203) 1000000))),
    (.floor (0, 3, 8) true, ((mkRat (296979119267) 500000000000))),
    (.floor (0, 3, 9) true, ((mkRat (214121762709) 500000000000))),
    (.cost (0, 4, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (61845749119) 125000000000))),
    (.floor (0, 4, 9) false, ((mkRat (1690105631) 7812500000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (90176921) 312500000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (1, 2, 7) true, ((mkRat (19648341239) 40000000000))),
    (.floor (1, 2, 8) true, ((mkRat (21728473643) 40000000000))),
    (.floor (1, 3, 4) true, ((mkRat (29679052619) 125000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (21458057) 25000000))),
    (.cap (0, 1, 3) false .box, ((mkRat (607) 625))),
    (.cap (0, 1, 4) false .box, ((mkRat (29931777) 78125000))),
    (.cap (0, 1, 7) false .box, ((mkRat (607) 625))),
    (.cap (0, 1, 8) false .box, ((mkRat (530456693) 625000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (4262164017) 20000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (35351) 40000))),
    (.cap (0, 3, 4) true .box, ((mkRat (60626693097) 62500000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (185158155703) 250000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (94393143423) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (115680453517) 125000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (205824149709) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (32197127909) 50000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (345868652897) 500000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (109491723973) 125000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (736987) 1000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (404111035359) 500000000000))),
    (.cap (2, 5, 7) false .box, ((mkRat (375328409889) 500000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (145888870967) 250000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (131594187759) 250000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (131610471933) 250000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (666415335841) 1000000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (445442274813) 1000000000000)))], #[⟨.relation (.fan (0, 1, 2) 5), [24, 8, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (368923) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [53, 34, 21], ⟨areaIndex (0, 1, 9), false, ((mkRat (662731) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [47, 19, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (402333) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [61, 47, 21], ⟨areaIndex (0, 4, 9), false, ((mkRat (457943) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [69, 41, 47], ⟨areaIndex (3, 8, 9), false, ((mkRat (170221) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 2, 3, 5⟩), [22, 2, 24, 0, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (3633) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [39, 0, 28, 14, 56], ⟨areaIndex (1, 3, 7), true, ((mkRat (20043) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [42, 0, 77, 13, 57], ⟨areaIndex (1, 3, 6), true, ((mkRat (22859) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 5⟩), [35, 11, 67, 54, 57], ⟨areaIndex (2, 3, 4), true, ((mkRat (172959) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [40, 1, 30, 11, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (125783) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [45, 1, 30, 18, 61], ⟨areaIndex (1, 4, 7), true, ((mkRat (111749) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [41, 18, 46, 11, 75], ⟨areaIndex (3, 4, 7), true, ((mkRat (142121) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [43, 18, 45, 14, 68], ⟨areaIndex (0, 7, 8), true, ((mkRat (154059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 3, 4⟩), [40, 5, 30, 15, 61], ⟨areaIndex (1, 3, 8), true, ((mkRat (386469) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [45, 5, 30, 84, 61], ⟨areaIndex (1, 7, 8), true, ((mkRat (122479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [43, 21, 15, 48, 76], ⟨areaIndex (0, 7, 8), true, ((mkRat (187659) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 3 7 8), [43, 3, 86, 13, 85, 20, 64], ⟨areaIndex (0, 6, 8), true, ((mkRat (9943) 100000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 4 9), [81, 21, 41, 5, 31, 15, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (111171) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [83, 21, 46, 15, 41, 87, 61], ⟨areaIndex (3, 7, 9), true, ((mkRat (76967) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 5 6), [12, 25, 42, 72, 13, 24, 62], ⟨areaIndex (0, 5, 6), true, ((mkRat (119751) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 8), [44, 72, 88, 23, 74, 25, 63], ⟨areaIndex (0, 4, 6), true, ((mkRat (192981) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [87, 89, 48, 0, 21, 78, 65], ⟨areaIndex (0, 7, 9), true, ((mkRat (35977) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [7, 29, 80, 2, 11, 24, 55], ⟨areaIndex (1, 3, 5), true, ((mkRat (123207) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [11, 33, 41, 4, 16, 82, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (53339) 200000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [11, 33, 41, 4, 16, 82, 75], ⟨areaIndex (1, 3, 7), true, ((mkRat (107301) 250000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 8 9), [15, 33, 21, 96, 16, 86, 52], ⟨areaIndex (3, 8, 9), true, ((mkRat (75991) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [4, 41, 33, 11, 93, 81, 73], ⟨areaIndex (3, 4, 7), true, ((mkRat (5853) 20000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [87, 41, 48, 11, 21, 98, 69], ⟨areaIndex (0, 7, 9), true, ((mkRat (244703) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [1, 97, 30, 16, 5, 41, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (113963) 500000))⟩⟩,
    ⟨.relation (.six 4 8 0 1 7 9), [33, 74, 99, 30, 6, 45, 52], ⟨areaIndex (4, 8, 9), true, ((mkRat (102821) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [22, 46, 37, 31, 26, 41, 64], ⟨areaIndex (2, 4, 9), true, ((mkRat (108927) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 2 3), [72, 90, 22, 99, 7, 33, 50], ⟨areaIndex (2, 7, 9), true, ((mkRat (5507) 40000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 48, 30, 99, 74, 33, 53], ⟨areaIndex (4, 7, 9), true, ((mkRat (10147) 100000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [11, 48, 98, 21, 14, 101, 60], ⟨areaIndex (3, 8, 9), true, ((mkRat (182381) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [79, 13, 50], ⟨areaIndex (0, 1, 6), false, ((mkRat (152781) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [32, 2, 91], ⟨areaIndex (0, 1, 6), true, ((mkRat (305751) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [41, 11, 75], ⟨areaIndex (0, 3, 9), true, ((mkRat (134983) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [101, 95, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (115629) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [36, 25, 79], ⟨areaIndex (1, 2, 3), true, ((mkRat (60059) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [90, 100, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (23743) 50000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [102, 103, 104], ⟨areaIndex (2, 4, 7), true, ((mkRat (43509) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 90, 104], ⟨areaIndex (3, 4, 7), true, ((mkRat (87101) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 105, 101], ⟨areaIndex (3, 4, 8), true, ((mkRat (189101) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [50, 79, 13, 107, 95, 31, 41], ⟨areaIndex (4, 6, 9), true, ((mkRat (113441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 3, true⟩, [51, 29, 17, 2, 50, 56], ⟨areaIndex (0, 3, 5), false, ((mkRat (735167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [51, 29, 17, 2, 107, 92], ⟨areaIndex (0, 5, 6), true, ((mkRat (121061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 4, false⟩, [51, 29, 17, 2, 11, 81], ⟨areaIndex (3, 4, 5), true, ((mkRat (140357) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [51, 29, 17, 2, 14, 111, 113], ⟨areaIndex (3, 5, 7), true, ((mkRat (38609) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [106, 32, 117, 2, 95, 31, 115], ⟨areaIndex (4, 5, 9), true, ((mkRat (58317) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 33, 99, 6, 109, 30, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (2006) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [116, 42, 117, 13, 0, 94], ⟨areaIndex (1, 3, 6), true, ((mkRat (14503) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [116, 42, 117, 13, 14, 119], ⟨areaIndex (3, 6, 7), true, ((mkRat (96557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [116, 42, 117, 13, 95, 41, 120], ⟨areaIndex (4, 6, 9), true, ((mkRat (58981) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 8, 9, false⟩, [58, 123, 20, 13, 21, 105, 48], ⟨areaIndex (6, 8, 9), true, ((mkRat (104007) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 1, false⟩, [61, 121, 21, 95, 51, 53], ⟨areaIndex (0, 1, 9), false, ((mkRat (306137) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 2, 7, false⟩, [61, 121, 21, 95, 9, 112, 38], ⟨areaIndex (2, 7, 9), true, ((mkRat (79243) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [61, 121, 21, 95, 14, 113, 43], ⟨areaIndex (3, 7, 9), true, ((mkRat (46637) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [64, 128, 33, 100, 30, 114, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (128989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [69, 129, 105, 41, 0, 1, 5], ⟨areaIndex (0, 1, 9), true, ((mkRat (47849) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [69, 129, 105, 41, 11, 109], ⟨areaIndex (0, 4, 9), true, ((mkRat (303419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 2, false⟩, [69, 129, 105, 41, 110, 23, 27], ⟨areaIndex (1, 2, 9), true, ((mkRat (13457) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 8, true⟩, [69, 129, 105, 41, 69], ⟨areaIndex (3, 8, 9), false, ((mkRat (304453) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 6, 7, 4, 1), true, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 6, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (4, 6, 7) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (0, 1, 6) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (0, 4, 6) false .box), ((mkRat (41191697901) 50000000000))⟩, ⟨.seed (.cost (0, 1, 4) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 4, 6) false .box), ((mkRat (220168618233) 500000000000))⟩⟩) ⟨areaIndex (0, 1, 6), areaIndex (0, 1, 4), areaIndex (0, 4, 6), (mkRat (20164) 15625)⟩, [107, 51], ⟨areaIndex (0, 4, 6), true, ((mkRat (107489) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [32, 2, 117], ⟨areaIndex (0, 1, 6), true, ((mkRat (307061) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [33, 130, 99], ⟨areaIndex (0, 1, 7), true, ((mkRat (816193) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [104, 131, 99], ⟨areaIndex (0, 4, 7), true, ((mkRat (81199) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [129, 131, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (16419) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [61, 129, 21], ⟨areaIndex (0, 4, 9), false, ((mkRat (210977) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [36, 25, 122], ⟨areaIndex (1, 2, 3), true, ((mkRat (37753) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [127, 132, 33], ⟨areaIndex (1, 2, 7), true, ((mkRat (587911) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [41, 128, 104], ⟨areaIndex (3, 4, 7), true, ((mkRat (190509) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 105, 129], ⟨areaIndex (3, 4, 8), true, ((mkRat (40437) 100000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [129, 124, 125], ⟨areaIndex (4, 6, 8), true, ((mkRat (175479) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [17, 135, 134, 2, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (126719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 6, 7⟩), [137, 135, 1, 20, 52], ⟨areaIndex (0, 4, 6), true, ((mkRat (46419) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 5, 7⟩), [37, 118, 35, 142, 70], ⟨areaIndex (2, 3, 4), true, ((mkRat (19869) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [143, 1, 30, 11, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (61177) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [45, 1, 30, 137, 61], ⟨areaIndex (1, 4, 7), true, ((mkRat (134109) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [45, 5, 30, 87, 61], ⟨areaIndex (1, 7, 8), true, ((mkRat (127331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [43, 21, 15, 48, 133], ⟨areaIndex (0, 7, 8), true, ((mkRat (104921) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 4 7 8), [45, 13, 43, 146, 143, 20, 68], ⟨areaIndex (0, 6, 8), true, ((mkRat (128881) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 7 9), [141, 21, 33, 10, 132, 151, 53], ⟨areaIndex (2, 7, 9), true, ((mkRat (181351) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 4 6 8), [144, 72, 152, 23, 138, 25, 63], ⟨areaIndex (0, 4, 6), true, ((mkRat (246057) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [7, 29, 147, 2, 11, 24, 55], ⟨areaIndex (1, 3, 5), true, ((mkRat (25183) 200000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [11, 33, 41, 136, 108, 149, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (315431) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 1 7 9), [136, 41, 33, 11, 99, 148, 126], ⟨areaIndex (3, 4, 7), true, ((mkRat (95917) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [151, 41, 48, 11, 21, 157, 69], ⟨areaIndex (0, 7, 9), true, ((mkRat (264701) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [150, 41, 48, 148, 33, 143, 68], ⟨areaIndex (1, 8, 9), true, ((mkRat (9249) 62500))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 48, 30, 158, 138, 33, 53], ⟨areaIndex (4, 7, 9), true, ((mkRat (29287) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 2 7), [72, 48, 141, 21, 9, 159, 52], ⟨areaIndex (2, 8, 9), true, ((mkRat (127689) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [11, 48, 157, 21, 14, 129, 60], ⟨areaIndex (3, 8, 9), true, ((mkRat (51163) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [32, 2, 145], ⟨areaIndex (0, 1, 6), true, ((mkRat (312719) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [33, 130, 158], ⟨areaIndex (0, 1, 7), true, ((mkRat (836191) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [157, 11, 60], ⟨areaIndex (0, 3, 7), true, ((mkRat (232623) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [143, 11, 61], ⟨areaIndex (0, 3, 8), true, ((mkRat (332651) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [41, 11, 139], ⟨areaIndex (0, 3, 9), true, ((mkRat (575921) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [129, 156, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (26871) 50000))⟩⟩,
    ⟨.relation (.affine (1, 2, 7, 9)), [153, 132, 33], ⟨areaIndex (1, 2, 7), true, ((mkRat (76347) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [161, 132, 159], ⟨areaIndex (1, 2, 8), true, ((mkRat (306049) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 128, 160], ⟨areaIndex (3, 4, 7), true, ((mkRat (49587) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [68, 41, 160], ⟨areaIndex (3, 7, 9), false, ((mkRat (316229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 4, false⟩, [49, 24, 8, 2, 11, 148, 147], ⟨areaIndex (3, 4, 5), true, ((mkRat (298051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [51, 29, 17, 2, 163, 154], ⟨areaIndex (0, 5, 6), true, ((mkRat (135637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 7, false⟩, [52, 33, 158, 130, 9, 169], ⟨areaIndex (2, 7, 9), true, ((mkRat (47283) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 33, 158, 130, 168, 30, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (33889) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [116, 42, 174, 13, 0, 155], ⟨areaIndex (1, 3, 6), true, ((mkRat (58183) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [61, 176, 21, 156, 61], ⟨areaIndex (0, 4, 9), false, ((mkRat (415387) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [61, 176, 21, 156, 165, 171, 43], ⟨areaIndex (3, 7, 9), true, ((mkRat (215221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [68, 160, 179, 41, 0, 1, 164], ⟨areaIndex (0, 1, 9), true, ((mkRat (123013) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [69, 176, 162, 41, 56, 59], ⟨areaIndex (0, 3, 9), false, ((mkRat (5699) 8000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [69, 176, 162, 41, 11, 168], ⟨areaIndex (0, 4, 9), true, ((mkRat (16397) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 2, false⟩, [69, 176, 162, 41, 140, 23, 170], ⟨areaIndex (1, 2, 9), true, ((mkRat (69837) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 8, true⟩, [69, 176, 162, 41, 69], ⟨areaIndex (3, 8, 9), false, ((mkRat (148943) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [32, 2, 174], ⟨areaIndex (0, 1, 6), true, ((mkRat (321637) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [33, 180, 158], ⟨areaIndex (0, 1, 7), true, ((mkRat (849753) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [159, 180, 21], ⟨areaIndex (0, 1, 8), true, ((mkRat (183259) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [160, 182, 158], ⟨areaIndex (0, 4, 7), true, ((mkRat (709789) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [176, 182, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (34781) 62500))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [36, 25, 177], ⟨areaIndex (1, 2, 3), true, ((mkRat (151183) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [175, 183, 33], ⟨areaIndex (1, 2, 7), true, ((mkRat (631317) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [41, 179, 160], ⟨areaIndex (3, 4, 7), true, ((mkRat (425369) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 162, 176], ⟨areaIndex (3, 4, 8), true, ((mkRat (54151) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 7⟩), [7, 186, 165, 72, 50], ⟨areaIndex (0, 2, 7), true, ((mkRat (2581) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 8⟩), [7, 187, 166, 72, 50], ⟨areaIndex (0, 2, 8), true, ((mkRat (322917) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 5, 6⟩), [17, 185, 154, 2, 51], ⟨areaIndex (0, 5, 6), true, ((mkRat (137801) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 6, 7⟩), [188, 185, 1, 20, 52], ⟨areaIndex (0, 4, 6), true, ((mkRat (13089) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 4, 5, 7⟩), [37, 173, 35, 192, 70], ⟨areaIndex (2, 3, 4), true, ((mkRat (219677) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [193, 1, 30, 11, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (15919) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [45, 1, 30, 188, 61], ⟨areaIndex (1, 4, 7), true, ((mkRat (142803) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 8, 9⟩), [43, 158, 165, 48, 172], ⟨areaIndex (0, 7, 8), true, ((mkRat (21467) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [45, 187, 30, 201, 61], ⟨areaIndex (1, 7, 8), true, ((mkRat (13687) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [43, 21, 166, 48, 184], ⟨areaIndex (0, 7, 8), true, ((mkRat (236741) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [41, 158, 160, 167, 178], ⟨areaIndex (3, 7, 9), true, ((mkRat (44337) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 8⟩), [41, 21, 176, 167, 178], ⟨areaIndex (3, 8, 9), true, ((mkRat (41753) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 7 9), [191, 21, 33, 195, 183, 203, 53], ⟨areaIndex (2, 7, 9), true, ((mkRat (5049) 25000))⟩⟩,
    ⟨.relation (.six 1 5 0 2 3 4), [7, 29, 198, 2, 11, 24, 55], ⟨areaIndex (1, 3, 5), true, ((mkRat (128123) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [193, 2, 189, 207, 166, 29, 56], ⟨areaIndex (1, 5, 8), true, ((mkRat (178821) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [11, 33, 41, 186, 167, 200, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (333009) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [203, 41, 48, 11, 21, 192, 69], ⟨areaIndex (0, 7, 9), true, ((mkRat (13841) 50000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [202, 41, 48, 199, 33, 193, 68], ⟨areaIndex (1, 8, 9), true, ((mkRat (39243) 250000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [1, 205, 30, 167, 187, 41, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (139747) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 48, 30, 210, 189, 33, 53], ⟨areaIndex (4, 7, 9), true, ((mkRat (60941) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 2 7), [72, 48, 191, 21, 194, 211, 52], ⟨areaIndex (2, 8, 9), true, ((mkRat (17187) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [11, 48, 192, 21, 165, 176, 60], ⟨areaIndex (3, 8, 9), true, ((mkRat (226867) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [32, 2, 196], ⟨areaIndex (0, 1, 6), true, ((mkRat (323801) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [33, 180, 210], ⟨areaIndex (0, 1, 7), true, ((mkRat (53867) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [211, 53, 21], ⟨areaIndex (0, 1, 9), false, ((mkRat (598759) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [192, 11, 60], ⟨areaIndex (0, 3, 7), true, ((mkRat (506947) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [193, 11, 61], ⟨areaIndex (0, 3, 8), true, ((mkRat (34707) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [41, 11, 178], ⟨areaIndex (0, 3, 9), true, ((mkRat (72811) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [184, 181, 21], ⟨areaIndex (0, 3, 8), false, ((mkRat (917261) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [213, 209, 210], ⟨areaIndex (0, 4, 7), true, ((mkRat (731711) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [176, 209, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (112313) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 7, 9)), [206, 183, 33], ⟨areaIndex (1, 2, 7), true, ((mkRat (128829) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [214, 183, 211], ⟨areaIndex (1, 2, 8), true, ((mkRat (643653) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [204, 212, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (594179) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [215, 212, 211], ⟨areaIndex (1, 3, 8), true, ((mkRat (663333) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 204, 213], ⟨areaIndex (3, 4, 7), true, ((mkRat (436567) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [68, 41, 213], ⟨areaIndex (3, 7, 9), false, ((mkRat (62299) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 215, 176], ⟨areaIndex (3, 4, 8), true, ((mkRat (455423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [51, 29, 17, 2, 216, 197], ⟨areaIndex (0, 5, 6), true, ((mkRat (142143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 7, false⟩, [51, 29, 17, 2, 217, 223], ⟨areaIndex (0, 5, 7), true, ((mkRat (15473) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [51, 29, 17, 2, 219, 227, 229], ⟨areaIndex (3, 5, 7), true, ((mkRat (491909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 6, false⟩, [52, 33, 210, 180, 216, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (13941) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 7, false⟩, [52, 33, 210, 180, 194, 225], ⟨areaIndex (2, 7, 9), true, ((mkRat (104157) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 33, 210, 180, 224, 30, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (34467) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [116, 42, 232, 13, 0, 207], ⟨areaIndex (1, 3, 6), true, ((mkRat (23329) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [116, 42, 232, 13, 219, 234], ⟨areaIndex (3, 6, 7), true, ((mkRat (126357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [61, 237, 21, 209, 219, 229, 43], ⟨areaIndex (3, 7, 9), true, ((mkRat (57811) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [64, 240, 33, 212, 30, 231, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (138733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [68, 213, 240, 41, 0, 1, 217], ⟨areaIndex (0, 1, 9), true, ((mkRat (501221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [68, 213, 240, 41, 11, 223], ⟨areaIndex (0, 4, 9), true, ((mkRat (338801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 5, true⟩, [68, 213, 240, 41, 12, 17, 233], ⟨areaIndex (0, 5, 9), true, ((mkRat (44533) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [69, 241, 215, 41, 56, 222], ⟨areaIndex (0, 3, 9), false, ((mkRat (28203) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 2, false⟩, [69, 241, 215, 41, 190, 23, 226], ⟨areaIndex (1, 2, 9), true, ((mkRat (354931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 8, true⟩, [69, 241, 215, 41, 69], ⟨areaIndex (3, 8, 9), false, ((mkRat (294709) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [32, 2, 232], ⟨areaIndex (0, 1, 6), true, ((mkRat (328143) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [33, 242, 210], ⟨areaIndex (0, 1, 7), true, ((mkRat (871041) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [211, 242, 21], ⟨areaIndex (0, 1, 8), true, ((mkRat (751193) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [213, 243, 210], ⟨areaIndex (0, 4, 7), true, ((mkRat (737503) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [241, 243, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (285267) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [61, 241, 21], ⟨areaIndex (0, 4, 9), false, ((mkRat (41221) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [36, 25, 238], ⟨areaIndex (1, 2, 3), true, ((mkRat (60529) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [236, 246, 33], ⟨areaIndex (1, 2, 7), true, ((mkRat (131249) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [41, 240, 213], ⟨areaIndex (3, 4, 7), true, ((mkRat (223063) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 215, 241], ⟨areaIndex (3, 4, 8), true, ((mkRat (2293) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 7⟩), [7, 249, 219, 72, 50], ⟨areaIndex (0, 2, 7), true, ((mkRat (275979) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 4, 6, 7⟩), [251, 248, 1, 20, 52], ⟨areaIndex (0, 4, 6), true, ((mkRat (275899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 9⟩), [2, 235, 248, 244, 218], ⟨areaIndex (0, 5, 6), true, ((mkRat (71841) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 5, 8⟩), [254, 208, 24, 228, 63], ⟨areaIndex (1, 3, 5), true, ((mkRat (33053) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [257, 1, 30, 11, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (329381) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [45, 1, 30, 251, 61], ⟨areaIndex (1, 4, 7), true, ((mkRat (73403) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 2, 9⟩), [255, 210, 33, 258, 52], ⟨areaIndex (2, 7, 9), true, ((mkRat (8539) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [45, 250, 30, 203, 61], ⟨areaIndex (1, 7, 8), true, ((mkRat (3567) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [43, 21, 220, 48, 247], ⟨areaIndex (0, 7, 8), true, ((mkRat (124197) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 7⟩), [41, 210, 213, 221, 253], ⟨areaIndex (3, 7, 9), true, ((mkRat (234683) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [256, 2, 251, 261, 219, 29, 56], ⟨areaIndex (1, 5, 7), true, ((mkRat (95947) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [257, 2, 252, 261, 220, 29, 56], ⟨areaIndex (1, 5, 8), true, ((mkRat (188279) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [11, 33, 41, 249, 221, 263, 64], ⟨areaIndex (0, 4, 9), true, ((mkRat (85033) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [266, 41, 48, 11, 21, 256, 69], ⟨areaIndex (0, 7, 9), true, ((mkRat (56509) 200000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [265, 41, 48, 262, 33, 257, 68], ⟨areaIndex (1, 8, 9), true, ((mkRat (41107) 250000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 5 7), [24, 239, 268, 36, 255, 42, 66], ⟨areaIndex (1, 3, 6), true, ((mkRat (120731) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [1, 215, 30, 221, 250, 41, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (72727) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 48, 30, 271, 252, 33, 53], ⟨areaIndex (4, 7, 9), true, ((mkRat (7753) 62500))⟩⟩,
    ⟨.relation (.six 8 9 0 1 2 7), [72, 48, 255, 21, 258, 272, 52], ⟨areaIndex (2, 8, 9), true, ((mkRat (36223) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [11, 48, 256, 21, 219, 241, 60], ⟨areaIndex (3, 8, 9), true, ((mkRat (47607) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [32, 2, 260], ⟨areaIndex (0, 1, 6), true, ((mkRat (164841) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [33, 242, 271], ⟨areaIndex (0, 1, 7), true, ((mkRat (438383) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [272, 53, 21], ⟨areaIndex (0, 1, 9), false, ((mkRat (591303) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [256, 11, 60], ⟨areaIndex (0, 3, 7), true, ((mkRat (65963) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [257, 11, 61], ⟨areaIndex (0, 3, 8), true, ((mkRat (179883) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [41, 11, 253], ⟨areaIndex (0, 3, 9), true, ((mkRat (117133) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [230, 245, 271], ⟨areaIndex (0, 3, 7), false, ((mkRat (29361) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [275, 270, 271], ⟨areaIndex (0, 4, 7), true, ((mkRat (29869) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [241, 270, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (114373) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [36, 25, 273], ⟨areaIndex (1, 2, 3), true, ((mkRat (306731) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 7, 9)), [264, 246, 33], ⟨areaIndex (1, 2, 7), true, ((mkRat (330703) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [276, 246, 272], ⟨areaIndex (1, 2, 8), true, ((mkRat (664251) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [267, 274, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (618591) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [277, 274, 272], ⟨areaIndex (1, 3, 8), true, ((mkRat (693371) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 267, 275], ⟨areaIndex (3, 4, 7), true, ((mkRat (451731) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [68, 41, 275], ⟨areaIndex (3, 7, 9), false, ((mkRat (309329) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 277, 241], ⟨areaIndex (3, 4, 8), true, ((mkRat (58721) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 6, false⟩, [51, 29, 17, 2, 278, 259], ⟨areaIndex (0, 5, 6), true, ((mkRat (73499) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 0, 7, false⟩, [51, 29, 17, 2, 279, 285], ⟨areaIndex (0, 5, 7), true, ((mkRat (78817) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [51, 29, 17, 2, 281, 290, 292], ⟨areaIndex (3, 5, 7), true, ((mkRat (127669) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 6, false⟩, [52, 33, 271, 242, 278, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (35977) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 7, false⟩, [52, 33, 271, 242, 258, 288], ⟨areaIndex (2, 7, 9), true, ((mkRat (43769) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 33, 271, 242, 286, 30, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (27771) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [116, 42, 295, 13, 281, 297], ⟨areaIndex (3, 6, 7), true, ((mkRat (131357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [61, 300, 21, 270, 281, 292, 43], ⟨areaIndex (3, 7, 9), true, ((mkRat (47709) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [64, 302, 33, 274, 30, 294, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (2196) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [68, 275, 302, 41, 0, 1, 279], ⟨areaIndex (0, 1, 9), true, ((mkRat (505971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [68, 275, 302, 41, 56, 284], ⟨areaIndex (0, 3, 9), false, ((mkRat (69973) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [68, 275, 302, 41, 11, 285], ⟨areaIndex (0, 4, 9), true, ((mkRat (345177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 5, true⟩, [68, 275, 302, 41, 12, 17, 296], ⟨areaIndex (0, 5, 9), true, ((mkRat (22533) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 2, false⟩, [69, 303, 277, 41, 287, 23, 289], ⟨areaIndex (1, 2, 9), true, ((mkRat (359783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [69, 303, 277, 41, 261, 29, 269], ⟨areaIndex (1, 5, 9), true, ((mkRat (1203) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 3, 8, true⟩, [69, 303, 277, 41, 69], ⟨areaIndex (3, 8, 9), false, ((mkRat (146449) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [32, 2, 295], ⟨areaIndex (0, 1, 6), true, ((mkRat (166499) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [33, 304, 271], ⟨areaIndex (0, 1, 7), true, ((mkRat (220379) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [272, 304, 21], ⟨areaIndex (0, 1, 8), true, ((mkRat (763399) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [275, 306, 271], ⟨areaIndex (0, 4, 7), true, ((mkRat (75177) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [303, 306, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (578721) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [61, 303, 21], ⟨areaIndex (0, 4, 9), false, ((mkRat (410399) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [299, 308, 33], ⟨areaIndex (1, 2, 7), true, ((mkRat (167907) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [41, 302, 275], ⟨areaIndex (3, 4, 7), true, ((mkRat (455593) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 277, 303], ⟨areaIndex (3, 4, 8), true, ((mkRat (471579) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 7⟩), [7, 312, 281, 72, 50], ⟨areaIndex (0, 2, 7), true, ((mkRat (284867) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 9⟩), [7, 304, 283, 72, 50], ⟨areaIndex (0, 2, 9), true, ((mkRat (270923) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 5, 9⟩), [321, 2, 72, 307, 280], ⟨areaIndex (0, 2, 5), true, ((mkRat (183197) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 9⟩), [2, 298, 311, 307, 280], ⟨areaIndex (0, 5, 6), true, ((mkRat (14953) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 5, 8⟩), [287, 269, 24, 291, 63], ⟨areaIndex (1, 3, 5), true, ((mkRat (139547) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [319, 1, 30, 11, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (83751) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [41, 314, 275, 11, 68], ⟨areaIndex (0, 4, 9), true, ((mkRat (86517) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 2, 9⟩), [317, 271, 33, 320, 52], ⟨areaIndex (2, 7, 9), true, ((mkRat (22267) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [45, 313, 30, 266, 61], ⟨areaIndex (1, 7, 8), true, ((mkRat (1169) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [43, 21, 282, 48, 310], ⟨areaIndex (0, 7, 8), true, ((mkRat (32249) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [318, 21, 275, 282, 41, 329, 61], ⟨areaIndex (3, 7, 9), true, ((mkRat (241667) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [318, 2, 314, 324, 281, 29, 56], ⟨areaIndex (1, 5, 7), true, ((mkRat (202421) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [319, 2, 315, 324, 282, 29, 56], ⟨areaIndex (1, 5, 8), true, ((mkRat (3949) 20000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [329, 41, 48, 11, 21, 318, 69], ⟨areaIndex (0, 7, 9), true, ((mkRat (285913) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [328, 41, 48, 325, 33, 319, 68], ⟨areaIndex (1, 8, 9), true, ((mkRat (42081) 250000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 5 7), [24, 301, 331, 36, 317, 42, 66], ⟨areaIndex (1, 3, 6), true, ((mkRat (124561) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [1, 277, 30, 283, 313, 41, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (18623) 62500))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 48, 30, 333, 315, 33, 53], ⟨areaIndex (4, 7, 9), true, ((mkRat (62657) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 2 7), [72, 48, 317, 21, 320, 334, 52], ⟨areaIndex (2, 8, 9), true, ((mkRat (37253) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [11, 48, 318, 21, 281, 303, 60], ⟨areaIndex (3, 8, 9), true, ((mkRat (121881) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [24, 322, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (369197) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [32, 2, 323], ⟨areaIndex (0, 1, 6), true, ((mkRat (33553) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [33, 304, 333], ⟨areaIndex (0, 1, 7), true, ((mkRat (221221) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [334, 53, 21], ⟨areaIndex (0, 1, 9), false, ((mkRat (587407) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [318, 11, 60], ⟨areaIndex (0, 3, 7), true, ((mkRat (537171) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [319, 11, 61], ⟨areaIndex (0, 3, 8), true, ((mkRat (732511) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [41, 11, 316], ⟨areaIndex (0, 3, 9), true, ((mkRat (146869) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [293, 305, 333], ⟨areaIndex (0, 3, 7), false, ((mkRat (361573) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [71, 314, 17], ⟨areaIndex (0, 5, 7), true, ((mkRat (399327) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [337, 326, 333], ⟨areaIndex (0, 4, 7), true, ((mkRat (151459) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [36, 25, 335], ⟨areaIndex (1, 2, 3), true, ((mkRat (310561) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 7, 9)), [327, 308, 33], ⟨areaIndex (1, 2, 7), true, ((mkRat (675453) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [338, 308, 334], ⟨areaIndex (1, 2, 8), true, ((mkRat (677119) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [330, 336, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (126527) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [339, 336, 334], ⟨areaIndex (1, 3, 8), true, ((mkRat (355027) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 330, 337], ⟨areaIndex (3, 4, 7), true, ((mkRat (459981) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [68, 41, 337], ⟨areaIndex (3, 7, 9), false, ((mkRat (308063) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 339, 303], ⟨areaIndex (3, 4, 8), true, ((mkRat (238653) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [51, 29, 17, 2, 344, 353, 355], ⟨areaIndex (3, 5, 7), true, ((mkRat (130157) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 6, false⟩, [52, 33, 333, 304, 341, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (147227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 7, false⟩, [52, 33, 333, 304, 320, 351], ⟨areaIndex (2, 7, 9), true, ((mkRat (1809) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 2, false⟩, [343, 309, 307, 2, 340, 321], ⟨areaIndex (0, 2, 5), true, ((mkRat (184517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 3, true⟩, [343, 309, 307, 2, 50, 305], ⟨areaIndex (0, 3, 5), false, ((mkRat (18233) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 6, false⟩, [343, 309, 307, 2, 341, 359], ⟨areaIndex (0, 5, 6), true, ((mkRat (152019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [362, 42, 363, 13, 344, 358], ⟨areaIndex (3, 6, 7), true, ((mkRat (67443) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 3, 7, false⟩, [61, 303, 21, 326, 344, 355, 43], ⟨areaIndex (3, 7, 9), true, ((mkRat (242943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [64, 365, 33, 336, 30, 357, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (28299) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [68, 337, 365, 41, 0, 1, 342], ⟨areaIndex (0, 1, 9), true, ((mkRat (127161) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [68, 337, 365, 41, 56, 347], ⟨areaIndex (0, 3, 9), false, ((mkRat (27819) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [68, 337, 365, 41, 11, 349], ⟨areaIndex (0, 4, 9), true, ((mkRat (349221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 5, true⟩, [68, 337, 365, 41, 12, 17, 348], ⟨areaIndex (0, 5, 9), true, ((mkRat (28383) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 8, true⟩, [68, 337, 365, 41, 69, 43], ⟨areaIndex (3, 8, 9), false, ((mkRat (29167) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 2, false⟩, [69, 366, 339, 41, 350, 23, 352], ⟨areaIndex (1, 2, 9), true, ((mkRat (181559) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [69, 366, 339, 41, 324, 29, 332], ⟨areaIndex (1, 5, 9), true, ((mkRat (61981) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [24, 361, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (370517) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [32, 2, 363], ⟨areaIndex (0, 1, 6), true, ((mkRat (338019) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [33, 367, 333], ⟨areaIndex (0, 1, 7), true, ((mkRat (887557) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [334, 367, 21], ⟨areaIndex (0, 1, 8), true, ((mkRat (48123) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [337, 369, 333], ⟨areaIndex (0, 4, 7), true, ((mkRat (11882) 15625))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [366, 369, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (145929) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [61, 366, 21], ⟨areaIndex (0, 4, 9), false, ((mkRat (51181) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [360, 372, 33], ⟨areaIndex (1, 2, 7), true, ((mkRat (682243) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [41, 365, 337], ⟨areaIndex (3, 4, 7), true, ((mkRat (461257) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 339, 366], ⟨areaIndex (3, 4, 8), true, ((mkRat (478257) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 7⟩), [7, 376, 344, 374, 50], ⟨areaIndex (0, 2, 7), true, ((mkRat (289923) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 8⟩), [7, 377, 345, 374, 50], ⟨areaIndex (0, 2, 8), true, ((mkRat (176593) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 9⟩), [7, 367, 346, 374, 50], ⟨areaIndex (0, 2, 9), true, ((mkRat (272831) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 5, 9⟩), [386, 2, 374, 370, 343], ⟨areaIndex (0, 2, 5), true, ((mkRat (186419) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 9⟩), [2, 359, 375, 370, 343], ⟨areaIndex (0, 5, 6), true, ((mkRat (153971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 5, 8⟩), [350, 332, 24, 354, 63], ⟨areaIndex (1, 3, 5), true, ((mkRat (145393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [383, 1, 30, 11, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (168949) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [41, 378, 337, 11, 68], ⟨areaIndex (0, 4, 9), true, ((mkRat (174889) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 2, 9⟩), [381, 333, 33, 384, 52], ⟨areaIndex (2, 7, 9), true, ((mkRat (3572) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [45, 377, 30, 329, 61], ⟨areaIndex (1, 7, 8), true, ((mkRat (7423) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [43, 21, 345, 48, 371], ⟨areaIndex (0, 7, 8), true, ((mkRat (263217) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [382, 21, 337, 345, 41, 394, 61], ⟨areaIndex (3, 7, 9), true, ((mkRat (12359) 50000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [382, 2, 378, 389, 344, 29, 56], ⟨areaIndex (1, 5, 7), true, ((mkRat (209703) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [383, 2, 379, 389, 345, 29, 56], ⟨areaIndex (1, 5, 8), true, ((mkRat (203571) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [394, 41, 48, 11, 21, 382, 69], ⟨areaIndex (0, 7, 9), true, ((mkRat (287837) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [393, 41, 48, 390, 33, 383, 68], ⟨areaIndex (1, 8, 9), true, ((mkRat (170427) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 5 7), [24, 364, 396, 36, 381, 42, 66], ⟨areaIndex (1, 3, 6), true, ((mkRat (25443) 200000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [1, 339, 30, 346, 377, 41, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (15083) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 48, 30, 398, 379, 33, 53], ⟨areaIndex (4, 7, 9), true, ((mkRat (15759) 125000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 2 7), [374, 48, 381, 21, 384, 399, 52], ⟨areaIndex (2, 8, 9), true, ((mkRat (30337) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [11, 48, 382, 21, 344, 366, 60], ⟨areaIndex (3, 8, 9), true, ((mkRat (246639) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [24, 387, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (372419) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [32, 2, 388], ⟨areaIndex (0, 1, 6), true, ((mkRat (339971) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [33, 367, 398], ⟨areaIndex (0, 1, 7), true, ((mkRat (889481) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [399, 53, 21], ⟨areaIndex (0, 1, 9), false, ((mkRat (73163) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [382, 11, 60], ⟨areaIndex (0, 3, 7), true, ((mkRat (108567) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [383, 11, 61], ⟨areaIndex (0, 3, 8), true, ((mkRat (739189) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [41, 11, 380], ⟨areaIndex (0, 3, 9), true, ((mkRat (588427) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [356, 368, 398], ⟨areaIndex (0, 3, 7), false, ((mkRat (715701) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [71, 378, 17], ⟨areaIndex (0, 5, 7), true, ((mkRat (81601) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [402, 391, 398], ⟨areaIndex (0, 4, 7), true, ((mkRat (763687) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [36, 25, 400], ⟨areaIndex (1, 2, 3), true, ((mkRat (62643) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 7, 9)), [392, 372, 33], ⟨areaIndex (1, 2, 7), true, ((mkRat (342363) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [403, 372, 399], ⟨areaIndex (1, 2, 8), true, ((mkRat (68523) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [395, 401, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (8023) 12500))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [404, 401, 399], ⟨areaIndex (1, 3, 8), true, ((mkRat (359363) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 395, 402], ⟨areaIndex (3, 4, 7), true, ((mkRat (116563) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [68, 41, 402], ⟨areaIndex (3, 7, 9), false, ((mkRat (61461) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 404, 366], ⟨areaIndex (3, 4, 8), true, ((mkRat (240567) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [51, 29, 17, 2, 409, 418, 420], ⟨areaIndex (3, 5, 7), true, ((mkRat (527463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 6, false⟩, [52, 33, 398, 367, 406, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (18683) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 7, false⟩, [52, 33, 398, 367, 384, 416], ⟨areaIndex (2, 7, 9), true, ((mkRat (28837) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 2, false⟩, [408, 373, 370, 2, 405, 386], ⟨areaIndex (0, 2, 5), true, ((mkRat (187827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 3, true⟩, [408, 373, 370, 2, 50, 368], ⟨areaIndex (0, 3, 5), false, ((mkRat (721699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 6, false⟩, [408, 373, 370, 2, 406, 424], ⟨areaIndex (0, 5, 6), true, ((mkRat (155637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [427, 42, 428, 13, 409, 423], ⟨areaIndex (3, 6, 7), true, ((mkRat (137921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [64, 395, 33, 401, 30, 422, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (70989) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 2, false⟩, [65, 404, 399, 401, 405, 7, 385], ⟨areaIndex (0, 2, 9), true, ((mkRat (275379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [68, 402, 395, 41, 0, 1, 407], ⟨areaIndex (0, 1, 9), true, ((mkRat (255099) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [68, 402, 395, 41, 56, 412], ⟨areaIndex (0, 3, 9), false, ((mkRat (692763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [68, 402, 395, 41, 11, 414], ⟨areaIndex (0, 4, 9), true, ((mkRat (351653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 5, true⟩, [68, 402, 395, 41, 12, 17, 413], ⟨areaIndex (0, 5, 9), true, ((mkRat (5727) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 8, true⟩, [68, 402, 395, 41, 69, 43], ⟨areaIndex (3, 8, 9), false, ((mkRat (9091) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 2, false⟩, [69, 430, 404, 41, 415, 23, 417], ⟨areaIndex (1, 2, 9), true, ((mkRat (365287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [69, 430, 404, 41, 389, 29, 397], ⟨areaIndex (1, 5, 9), true, ((mkRat (126663) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [24, 426, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (373827) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [32, 2, 428], ⟨areaIndex (0, 1, 6), true, ((mkRat (341637) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [33, 432, 398], ⟨areaIndex (0, 1, 7), true, ((mkRat (178207) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [399, 432, 21], ⟨areaIndex (0, 1, 8), true, ((mkRat (6189) 8000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [402, 434, 398], ⟨areaIndex (0, 4, 7), true, ((mkRat (382781) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [430, 434, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (586631) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [61, 430, 21], ⟨areaIndex (0, 4, 9), false, ((mkRat (81793) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [425, 437, 33], ⟨areaIndex (1, 2, 7), true, ((mkRat (688983) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 404, 430], ⟨areaIndex (3, 4, 8), true, ((mkRat (481617) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 7⟩), [7, 441, 409, 439, 50], ⟨areaIndex (0, 2, 7), true, ((mkRat (294267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 5, 9⟩), [431, 2, 439, 435, 408], ⟨areaIndex (0, 2, 5), true, ((mkRat (95033) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 9⟩), [2, 424, 440, 435, 408], ⟨areaIndex (0, 5, 6), true, ((mkRat (7873) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 5, 8⟩), [415, 397, 24, 419, 63], ⟨areaIndex (1, 3, 5), true, ((mkRat (149101) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [447, 1, 30, 11, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (169677) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [41, 443, 402, 11, 68], ⟨areaIndex (0, 4, 9), true, ((mkRat (70397) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 2, 9⟩), [446, 398, 33, 448, 52], ⟨areaIndex (2, 7, 9), true, ((mkRat (116187) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [45, 442, 30, 394, 61], ⟨areaIndex (1, 7, 8), true, ((mkRat (149743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [43, 21, 410, 48, 436], ⟨areaIndex (0, 7, 8), true, ((mkRat (266037) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [420, 21, 402, 410, 41, 456, 61], ⟨areaIndex (3, 7, 9), true, ((mkRat (125239) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [420, 2, 443, 451, 409, 29, 56], ⟨areaIndex (1, 5, 7), true, ((mkRat (214417) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [447, 2, 444, 451, 410, 29, 56], ⟨areaIndex (1, 5, 8), true, ((mkRat (207213) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [456, 41, 48, 11, 21, 420, 69], ⟨areaIndex (0, 7, 9), true, ((mkRat (289217) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [455, 41, 48, 452, 33, 447, 68], ⟨areaIndex (1, 8, 9), true, ((mkRat (34301) 200000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 5 7), [24, 429, 458, 36, 446, 42, 66], ⟨areaIndex (1, 3, 6), true, ((mkRat (12901) 100000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [1, 404, 30, 411, 442, 41, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (75893) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 48, 30, 460, 444, 33, 53], ⟨areaIndex (4, 7, 9), true, ((mkRat (63271) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 2 7), [439, 48, 446, 21, 448, 461, 52], ⟨areaIndex (2, 8, 9), true, ((mkRat (153737) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [11, 48, 420, 21, 409, 430, 60], ⟨areaIndex (3, 8, 9), true, ((mkRat (49699) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [24, 449, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (188033) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [32, 2, 450], ⟨areaIndex (0, 1, 6), true, ((mkRat (17173) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [33, 432, 460], ⟨areaIndex (0, 1, 7), true, ((mkRat (178483) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [461, 53, 21], ⟨areaIndex (0, 1, 9), false, ((mkRat (292113) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [420, 11, 60], ⟨areaIndex (0, 3, 7), true, ((mkRat (54783) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [447, 11, 61], ⟨areaIndex (0, 3, 8), true, ((mkRat (742549) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [41, 11, 445], ⟨areaIndex (0, 3, 9), true, ((mkRat (58891) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [421, 433, 460], ⟨areaIndex (0, 3, 7), false, ((mkRat (710851) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [71, 443, 17], ⟨areaIndex (0, 5, 7), true, ((mkRat (413119) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [464, 453, 460], ⟨areaIndex (0, 4, 7), true, ((mkRat (11996) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [464, 60, 460], ⟨areaIndex (0, 4, 9), false, ((mkRat (203769) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [36, 25, 462], ⟨areaIndex (1, 2, 3), true, ((mkRat (31501) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 7, 9)), [454, 437, 33], ⟨areaIndex (1, 2, 7), true, ((mkRat (690661) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [465, 437, 461], ⟨areaIndex (1, 2, 8), true, ((mkRat (690529) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [457, 463, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (12941) 20000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [466, 463, 461], ⟨areaIndex (1, 3, 8), true, ((mkRat (180893) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 457, 464], ⟨areaIndex (3, 4, 7), true, ((mkRat (23501) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [68, 41, 464], ⟨areaIndex (3, 7, 9), false, ((mkRat (61367) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 466, 430], ⟨areaIndex (3, 4, 8), true, ((mkRat (483473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [51, 29, 17, 2, 471, 481, 483], ⟨areaIndex (3, 5, 7), true, ((mkRat (531879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 6, false⟩, [52, 33, 460, 432, 468, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (30227) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 7, false⟩, [52, 33, 460, 432, 448, 479], ⟨areaIndex (2, 7, 9), true, ((mkRat (58463) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 2, false⟩, [470, 438, 435, 2, 467, 431], ⟨areaIndex (0, 2, 5), true, ((mkRat (95647) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 3, true⟩, [470, 438, 435, 2, 50, 433], ⟨areaIndex (0, 3, 5), false, ((mkRat (716317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 6, false⟩, [470, 438, 435, 2, 468, 487], ⟨areaIndex (0, 5, 6), true, ((mkRat (39683) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [490, 42, 491, 13, 471, 486], ⟨areaIndex (3, 6, 7), true, ((mkRat (140179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [64, 457, 33, 463, 30, 485, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (142273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [68, 464, 457, 41, 0, 1, 469], ⟨areaIndex (0, 1, 9), true, ((mkRat (63897) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [68, 464, 457, 41, 56, 474], ⟨areaIndex (0, 3, 9), false, ((mkRat (4319) 6250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [68, 464, 457, 41, 11, 476], ⟨areaIndex (0, 4, 9), true, ((mkRat (176589) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 5, true⟩, [68, 464, 457, 41, 12, 17, 475], ⟨areaIndex (0, 5, 9), true, ((mkRat (57571) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 8, true⟩, [68, 464, 457, 41, 69, 43], ⟨areaIndex (3, 8, 9), false, ((mkRat (145221) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 2, false⟩, [69, 493, 466, 41, 478, 23, 480], ⟨areaIndex (1, 2, 9), true, ((mkRat (183361) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [69, 493, 466, 41, 451, 29, 459], ⟨areaIndex (1, 5, 9), true, ((mkRat (64169) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 2) 5), [24, 489, 2], ⟨areaIndex (0, 1, 2), true, ((mkRat (188647) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [32, 2, 491], ⟨areaIndex (0, 1, 6), true, ((mkRat (86183) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [33, 494, 460], ⟨areaIndex (0, 1, 7), true, ((mkRat (893393) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [461, 494, 21], ⟨areaIndex (0, 1, 8), true, ((mkRat (775681) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [464, 496, 460], ⟨areaIndex (0, 4, 7), true, ((mkRat (768937) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [493, 496, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (588451) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [488, 499, 33], ⟨areaIndex (1, 2, 7), true, ((mkRat (346787) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 466, 493], ⟨areaIndex (3, 4, 8), true, ((mkRat (60471) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 7⟩), [7, 503, 471, 501, 50], ⟨areaIndex (0, 2, 7), true, ((mkRat (298371) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 6, 9⟩), [2, 487, 502, 497, 470], ⟨areaIndex (0, 5, 6), true, ((mkRat (159941) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 5, 8⟩), [478, 459, 24, 482, 63], ⟨areaIndex (1, 3, 5), true, ((mkRat (75671) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [508, 1, 30, 11, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (170143) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [41, 505, 464, 11, 68], ⟨areaIndex (0, 4, 9), true, ((mkRat (353389) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 2, 9⟩), [507, 460, 33, 509, 52], ⟨areaIndex (2, 7, 9), true, ((mkRat (235113) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [45, 504, 30, 456, 61], ⟨areaIndex (1, 7, 8), true, ((mkRat (150447) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [43, 21, 472, 48, 498], ⟨areaIndex (0, 7, 8), true, ((mkRat (33443) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [483, 21, 464, 472, 41, 516, 61], ⟨areaIndex (3, 7, 9), true, ((mkRat (6311) 25000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [483, 2, 505, 511, 471, 29, 56], ⟨areaIndex (1, 5, 7), true, ((mkRat (217553) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [508, 2, 506, 511, 472, 29, 56], ⟨areaIndex (1, 5, 8), true, ((mkRat (10469) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [516, 41, 48, 11, 21, 483, 69], ⟨areaIndex (0, 7, 9), true, ((mkRat (290149) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [515, 41, 48, 512, 33, 508, 68], ⟨areaIndex (1, 8, 9), true, ((mkRat (86087) 500000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 5 7), [24, 492, 518, 36, 507, 42, 66], ⟨areaIndex (1, 3, 6), true, ((mkRat (130247) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [1, 466, 30, 473, 504, 41, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (304743) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 48, 30, 520, 506, 33, 53], ⟨areaIndex (4, 7, 9), true, ((mkRat (31711) 250000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 2 7), [501, 48, 507, 21, 509, 521, 52], ⟨areaIndex (2, 8, 9), true, ((mkRat (155439) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [11, 48, 483, 21, 471, 493, 60], ⟨areaIndex (3, 8, 9), true, ((mkRat (124989) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 9)), [523, 495, 470], ⟨areaIndex (0, 1, 3), false, ((mkRat (970523) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [32, 2, 510], ⟨areaIndex (0, 1, 6), true, ((mkRat (345941) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [33, 494, 520], ⟨areaIndex (0, 1, 7), true, ((mkRat (35773) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [521, 53, 21], ⟨areaIndex (0, 1, 9), false, ((mkRat (583557) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [483, 11, 60], ⟨areaIndex (0, 3, 7), true, ((mkRat (275799) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [508, 11, 61], ⟨areaIndex (0, 3, 8), true, ((mkRat (7447) 10000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [41, 11, 477], ⟨areaIndex (0, 3, 9), true, ((mkRat (590337) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [484, 495, 520], ⟨areaIndex (0, 3, 7), false, ((mkRat (353863) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [524, 513, 520], ⟨areaIndex (0, 4, 7), true, ((mkRat (385191) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [524, 60, 520], ⟨areaIndex (0, 4, 9), false, ((mkRat (12697) 31250))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [36, 25, 522], ⟨areaIndex (1, 2, 3), true, ((mkRat (316247) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 7, 9)), [514, 499, 33], ⟨areaIndex (1, 2, 7), true, ((mkRat (138967) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [525, 499, 521], ⟨areaIndex (1, 2, 8), true, ((mkRat (138867) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [517, 523, 33], ⟨areaIndex (1, 3, 7), true, ((mkRat (650183) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [526, 523, 521], ⟨areaIndex (1, 3, 8), true, ((mkRat (145379) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 517, 524], ⟨areaIndex (3, 4, 7), true, ((mkRat (118071) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [68, 41, 524], ⟨areaIndex (3, 7, 9), false, ((mkRat (306533) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 526, 493], ⟨areaIndex (3, 4, 8), true, ((mkRat (485251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 4, 1), 5, 3, 7, false⟩, [51, 29, 17, 2, 531, 540, 542], ⟨areaIndex (3, 5, 7), true, ((mkRat (534719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 0, 6, false⟩, [52, 33, 520, 494, 528, 20], ⟨areaIndex (0, 6, 9), true, ((mkRat (1523) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 7, false⟩, [52, 33, 520, 494, 509, 538], ⟨areaIndex (2, 7, 9), true, ((mkRat (47231) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 3, true⟩, [530, 500, 497, 2, 527, 495], ⟨areaIndex (0, 3, 5), false, ((mkRat (356271) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 0, 6, false⟩, [530, 500, 497, 2, 528, 546], ⟨areaIndex (0, 5, 6), true, ((mkRat (160787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 7, false⟩, [548, 42, 549, 13, 531, 545], ⟨areaIndex (3, 6, 7), true, ((mkRat (17723) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [64, 517, 33, 523, 30, 544, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (142497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [68, 524, 517, 41, 0, 1, 529], ⟨areaIndex (0, 1, 9), true, ((mkRat (511809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [68, 524, 517, 41, 56, 534], ⟨areaIndex (0, 3, 9), false, ((mkRat (689931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [68, 524, 517, 41, 11, 535], ⟨areaIndex (0, 4, 9), true, ((mkRat (354163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 8, true⟩, [68, 524, 517, 41, 69, 43], ⟨areaIndex (3, 8, 9), false, ((mkRat (14507) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 2, false⟩, [69, 551, 526, 41, 537, 23, 539], ⟨areaIndex (1, 2, 9), true, ((mkRat (18387) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 9), [33, 552, 520], ⟨areaIndex (0, 1, 7), true, ((mkRat (447479) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [521, 552, 21], ⟨areaIndex (0, 1, 8), true, ((mkRat (776983) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [524, 554, 520], ⟨areaIndex (0, 4, 7), true, ((mkRat (192789) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [551, 554, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (29483) 50000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 9), [547, 556, 33], ⟨areaIndex (1, 2, 7), true, ((mkRat (139379) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 526, 551], ⟨areaIndex (3, 4, 8), true, ((mkRat (19419) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 5, 8⟩), [537, 519, 24, 541, 63], ⟨areaIndex (1, 3, 5), true, ((mkRat (15277) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [562, 1, 30, 11, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (13641) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [41, 559, 524, 11, 68], ⟨areaIndex (0, 4, 9), true, ((mkRat (3543) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [45, 558, 30, 516, 61], ⟨areaIndex (1, 7, 8), true, ((mkRat (150853) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [43, 21, 532, 48, 555], ⟨areaIndex (0, 7, 8), true, ((mkRat (8391) 31250))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [542, 21, 524, 532, 41, 567, 61], ⟨areaIndex (3, 7, 9), true, ((mkRat (253679) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [542, 2, 559, 563, 531, 29, 56], ⟨areaIndex (1, 5, 7), true, ((mkRat (54903) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [562, 2, 560, 563, 532, 29, 56], ⟨areaIndex (1, 5, 8), true, ((mkRat (210807) 1000000))⟩⟩,
    ⟨.relation (.six 1 7 0 3 4 9), [536, 64, 11, 33, 41, 557, 533], ⟨areaIndex (1, 4, 7), false, ((mkRat (223697) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [567, 41, 48, 11, 21, 542, 69], ⟨areaIndex (0, 7, 9), true, ((mkRat (1817) 6250))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [566, 41, 48, 564, 33, 562, 68], ⟨areaIndex (1, 8, 9), true, ((mkRat (86339) 500000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 5 7), [24, 550, 569, 36, 561, 42, 66], ⟨areaIndex (1, 3, 6), true, ((mkRat (131113) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [1, 526, 30, 533, 558, 41, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (305779) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 48, 30, 572, 560, 33, 53], ⟨areaIndex (4, 7, 9), true, ((mkRat (127039) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 7), [11, 48, 542, 21, 531, 551, 60], ⟨areaIndex (3, 8, 9), true, ((mkRat (50207) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [33, 552, 572], ⟨areaIndex (0, 1, 7), true, ((mkRat (895529) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [573, 53, 21], ⟨areaIndex (0, 1, 9), false, ((mkRat (583053) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [562, 11, 61], ⟨areaIndex (0, 3, 8), true, ((mkRat (746407) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [41, 11, 536], ⟨areaIndex (0, 3, 9), true, ((mkRat (591571) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [543, 553, 572], ⟨areaIndex (0, 3, 7), false, ((mkRat (44109) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [576, 565, 572], ⟨areaIndex (0, 4, 7), true, ((mkRat (772059) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [576, 60, 572], ⟨areaIndex (0, 4, 9), false, ((mkRat (202769) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [36, 25, 574], ⟨areaIndex (1, 2, 3), true, ((mkRat (317113) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [577, 575, 573], ⟨areaIndex (1, 3, 8), true, ((mkRat (182373) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [41, 568, 576], ⟨areaIndex (3, 4, 7), true, ((mkRat (236859) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [41, 577, 551], ⟨areaIndex (3, 4, 8), true, ((mkRat (121633) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [64, 568, 33, 575, 30, 588, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (142659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 1, true⟩, [68, 576, 568, 41, 0, 1, 578], ⟨areaIndex (0, 1, 9), true, ((mkRat (512213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 3, true⟩, [68, 576, 568, 41, 56, 582], ⟨areaIndex (0, 3, 9), false, ((mkRat (344611) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 0, 4, true⟩, [68, 576, 568, 41, 11, 583], ⟨areaIndex (0, 4, 9), true, ((mkRat (70959) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 3, 8, true⟩, [68, 576, 568, 41, 69, 43], ⟨areaIndex (3, 8, 9), false, ((mkRat (57989) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 9), [573, 590, 21], ⟨areaIndex (0, 1, 8), true, ((mkRat (777891) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [576, 592, 572], ⟨areaIndex (0, 4, 7), true, ((mkRat (386277) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [60, 576, 592], ⟨areaIndex (0, 7, 9), false, ((mkRat (341463) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [589, 592, 21], ⟨areaIndex (0, 4, 8), true, ((mkRat (295227) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [41, 577, 589], ⟨areaIndex (3, 4, 8), true, ((mkRat (243347) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 3, 5, 8⟩), [585, 570, 24, 586, 63], ⟨areaIndex (1, 3, 5), true, ((mkRat (15377) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [598, 1, 30, 11, 61], ⟨areaIndex (1, 3, 4), true, ((mkRat (341553) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [571, 61, 45, 1, 595], ⟨areaIndex (1, 4, 8), false, ((mkRat (152871) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [41, 595, 576, 11, 68], ⟨areaIndex (0, 4, 9), true, ((mkRat (177441) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [68, 584, 41, 595, 11], ⟨areaIndex (4, 7, 9), false, ((mkRat (78253) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 4, 7⟩), [45, 594, 30, 567, 61], ⟨areaIndex (1, 7, 8), true, ((mkRat (37781) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 7, 9⟩), [43, 21, 580, 48, 593], ⟨areaIndex (0, 7, 8), true, ((mkRat (6731) 25000))⟩⟩,
    ⟨.relation (.six 1 8 0 3 4 9), [584, 65, 41, 594, 581, 30, 11], ⟨areaIndex (1, 8, 9), false, ((mkRat (221473) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [596, 69, 605, 41, 21, 587, 11], ⟨areaIndex (7, 8, 9), false, ((mkRat (122299) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [605, 41, 48, 11, 21, 587, 69], ⟨areaIndex (0, 7, 9), true, ((mkRat (145551) 500000))⟩⟩,
    ⟨.relation (.six 3 4 1 7 8 9), [604, 41, 48, 600, 33, 598, 68], ⟨areaIndex (1, 8, 9), true, ((mkRat (86517) 500000))⟩⟩,
    ⟨.relation (.six 3 9 0 1 4 8), [1, 577, 30, 581, 594, 41, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (306547) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 4 8), [1, 48, 30, 608, 597, 33, 53], ⟨areaIndex (4, 7, 9), true, ((mkRat (1987) 15625))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 9)), [610, 591, 579], ⟨areaIndex (0, 1, 3), false, ((mkRat (30179) 31250))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [33, 590, 608], ⟨areaIndex (0, 1, 7), true, ((mkRat (179263) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [609, 590, 21], ⟨areaIndex (0, 1, 8), true, ((mkRat (778247) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [611, 60, 602], ⟨areaIndex (0, 7, 9), false, ((mkRat (341247) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [589, 61, 602], ⟨areaIndex (0, 8, 9), false, ((mkRat (73201) 500000))⟩⟩,
    ⟨.relation (.anchorQuad false), [600], ⟨areaIndex (1, 2, 3), false, ((mkRat (658447) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 2, 3, true⟩, [612, 599, 12, 2, 54, 617], ⟨areaIndex (2, 3, 5), false, ((mkRat (524129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 3, 4, false⟩, [60, 611, 608, 602, 11, 68], ⟨areaIndex (3, 4, 9), false, ((mkRat (59593) 500000))⟩⟩]⟩, .lift ⟨[.rectangle 1 2 false true,
    .rectangle 2 3 true false,
    .rectangle 2 12 true true,
    .rectangle 1 5 false false,
    .rectangle 3 9 true true,
    .rectangle 3 11 true true,
    .rectangle 8 11 false true,
    .rectangle 9 10 false false,
    .rectangle 8 13 false false,
    .rectangle 9 12 false true,
    .rectangle 0 3 false true,
    .rectangle 0 8 true false,
    .rectangle 0 12 true true,
    .identity [(1, [.coordinate 1, .coordinate 2]), (-1, [.coordinate 1, .coordinate 5]), (-1, [.coordinate 2, .coordinate 4]), (1, [.coordinate 5]), (-1, [.area (2, 3, 5) true])],
    .identity [(-1, []), (1, [.coordinate 2, .coordinate 3]), (-1, [.coordinate 2, .coordinate 12]), (-1, [.coordinate 3, .coordinate 13]), (1, [.coordinate 12]), (1, [.coordinate 13]), (-1, [.area (3, 4, 9) false])],
    .identity [(-1, [.coordinate 3, .coordinate 9]), (1, [.coordinate 3, .coordinate 13]), (1, [.coordinate 8]), (-1, [.coordinate 8, .coordinate 13]), (1, [.coordinate 9, .coordinate 12]), (-1, [.coordinate 12]), (-1, [.area (4, 7, 9) false])],
    .identity [(1, [.coordinate 0, .coordinate 3]), (-1, [.coordinate 0, .coordinate 10]), (-1, [.coordinate 3, .coordinate 11]), (1, [.coordinate 10]), (-1, [.area (1, 4, 8) false])],
    .identity [(1, [.coordinate 0, .coordinate 10]), (-1, [.coordinate 0, .coordinate 12]), (-1, [.coordinate 10, .coordinate 13]), (1, [.coordinate 11, .coordinate 12]), (-1, [.area (1, 8, 9) false])],
    .identity [(1, [.coordinate 1, .coordinate 2]), (-1, [.area (0, 2, 3) true])],
    .identity [(1, [.coordinate 0, .coordinate 3]), (-1, [.area (0, 1, 4) false])],
    .identity [(1, [.coordinate 0, .coordinate 8]), (-1, [.area (0, 1, 7) false])],
    .identity [(1, [.coordinate 0, .coordinate 10]), (-1, [.area (0, 1, 8) false])],
    .identity [(1, [.coordinate 8, .coordinate 13]), (-1, [.coordinate 9, .coordinate 12]), (-1, [.area (0, 7, 9) true])],
    .identity [(1, [.coordinate 10, .coordinate 13]), (-1, [.coordinate 11, .coordinate 12]), (-1, [.area (0, 8, 9) true])],
    .identity [(1, [.coordinate 8, .coordinate 11]), (-1, [.coordinate 8, .coordinate 13]), (-1, [.coordinate 9, .coordinate 10]), (1, [.coordinate 9, .coordinate 12]), (1, [.coordinate 10, .coordinate 13]), (-1, [.coordinate 11, .coordinate 12]), (-1, [.area (7, 8, 9) true])]], [12, 73, 73, 2, 73, 74, 21, 21, 73, 73, 100, 8, 68, 1, 73, 73, 74, 68, 10, 26, 8, 6, 21, 47, 21], [((mkRat (-21915532274091) 1000000000000), []), ((mkRat (1819) 62500), [0]), ((mkRat (-30343) 125000), [1]), (-1, [1, 2]), (1, [1, 5]), ((mkRat (41867) 250000), [2]), (-1, [2, 4]), ((mkRat (91241) 1000000), [3]), ((mkRat (-15351) 20000), [5]), ((mkRat (36823441) 1000000), [8]), ((mkRat (22221) 1000000), [9]), ((mkRat (56320709) 1000000), [10]), ((mkRat (-18391) 125000), [11]), ((mkRat (-189637) 1000000), [12]), (-26, [28]), (-8, [31]), (-6, [32]), (-10, [37]), (-21, [93]), (-47, [103]), (-74, [162]), (-68, [203]), (-1, [249]), (-73, [363]), (-73, [493]), (-21, [803])], [1, 7, 21, 30, 35, 41, 48, 51, 52, 53, 54, 601, 603, 606, 607, 608, 609, 611, 613, 614, 615, 616, 618, 619]⟩⟩

def bittt_node_rmppppppppStage0Input : Box := [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (309263) 1000000), (mkRat (442399) 500000)), ((mkRat (125107) 1000000), (mkRat (578173) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (188449) 250000), 1), ((mkRat (265179) 500000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (816557) 1000000))]

def bittt_node_rmppppppppStage0Facts0 : List SFact := (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmppppppppStage0SignData1 : List SignStep := (bittt_node_rmppppppppStage0.signs.drop 0).take 8
def bittt_node_rmppppppppStage0Facts1 : List SFact := bittt_node_rmppppppppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppppStage0Facts0
theorem bittt_node_rmppppppppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts0 bittt_node_rmppppppppStage0SignData1 = some bittt_node_rmppppppppStage0Facts1 := by
  decide +kernel

def bittt_node_rmppppppppStage0SignData2 : List SignStep := (bittt_node_rmppppppppStage0.signs.drop 8).take 8
def bittt_node_rmppppppppStage0Facts2 : List SFact := bittt_node_rmppppppppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppppStage0Facts1
theorem bittt_node_rmppppppppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts1 bittt_node_rmppppppppStage0SignData2 = some bittt_node_rmppppppppStage0Facts2 := by
  decide +kernel

def bittt_node_rmppppppppStage0SignData3 : List SignStep := (bittt_node_rmppppppppStage0.signs.drop 16).take 8
def bittt_node_rmppppppppStage0Facts3 : List SFact := bittt_node_rmppppppppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppppStage0Facts2
theorem bittt_node_rmppppppppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts2 bittt_node_rmppppppppStage0SignData3 = some bittt_node_rmppppppppStage0Facts3 := by
  decide +kernel

def bittt_node_rmppppppppStage0SignData4 : List SignStep := (bittt_node_rmppppppppStage0.signs.drop 24).take 8
def bittt_node_rmppppppppStage0Facts4 : List SFact := bittt_node_rmppppppppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppppStage0Facts3
theorem bittt_node_rmppppppppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts3 bittt_node_rmppppppppStage0SignData4 = some bittt_node_rmppppppppStage0Facts4 := by
  decide +kernel

def bittt_node_rmppppppppStage0SignData5 : List SignStep := (bittt_node_rmppppppppStage0.signs.drop 32).take 8
def bittt_node_rmppppppppStage0Facts5 : List SFact := bittt_node_rmppppppppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppppStage0Facts4
theorem bittt_node_rmppppppppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts4 bittt_node_rmppppppppStage0SignData5 = some bittt_node_rmppppppppStage0Facts5 := by
  decide +kernel

def bittt_node_rmppppppppStage0SignData6 : List SignStep := (bittt_node_rmppppppppStage0.signs.drop 40).take 2
def bittt_node_rmppppppppStage0Facts6 : List SFact := bittt_node_rmppppppppStage0SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppppStage0Facts5
theorem bittt_node_rmppppppppStage0Signs6_checked :
    replaySigns .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts5 bittt_node_rmppppppppStage0SignData6 = some bittt_node_rmppppppppStage0Facts6 := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Signs_checked :
    replaySigns .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts0 bittt_node_rmppppppppStage0.signs = some bittt_node_rmppppppppStage0Facts6 := by
  let chunks := bittt_node_rmppppppppStage0SignData1 ++ (bittt_node_rmppppppppStage0SignData2 ++ (bittt_node_rmppppppppStage0SignData3 ++ (bittt_node_rmppppppppStage0SignData4 ++ (bittt_node_rmppppppppStage0SignData5 ++ (bittt_node_rmppppppppStage0SignData6)))))
  have hSteps : chunks = bittt_node_rmppppppppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts0 steps = some bittt_node_rmppppppppStage0Facts6)
    hSteps (replaySigns_compose bittt_node_rmppppppppStage0Signs1_checked (replaySigns_compose bittt_node_rmppppppppStage0Signs2_checked (replaySigns_compose bittt_node_rmppppppppStage0Signs3_checked (replaySigns_compose bittt_node_rmppppppppStage0Signs4_checked (replaySigns_compose bittt_node_rmppppppppStage0Signs5_checked (bittt_node_rmppppppppStage0Signs6_checked))))))

theorem bittt_node_rmppppppppStage0Seeds0_checked :
    (listSlice bittt_node_rmppppppppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Seeds1_checked :
    (listSlice bittt_node_rmppppppppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Seeds2_checked :
    (listSlice bittt_node_rmppppppppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Seeds3_checked :
    (listSlice bittt_node_rmppppppppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Seeds4_checked :
    (listSlice bittt_node_rmppppppppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Seeds5_checked :
    (listSlice bittt_node_rmppppppppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Seeds6_checked :
    (listSlice bittt_node_rmppppppppStage0.area.seeds (48,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Seeds_checked : bittt_node_rmppppppppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppppppStage0Seeds0_checked, bittt_node_rmppppppppStage0Seeds1_checked, bittt_node_rmppppppppStage0Seeds2_checked, bittt_node_rmppppppppStage0Seeds3_checked, bittt_node_rmppppppppStage0Seeds4_checked, bittt_node_rmppppppppStage0Seeds5_checked, bittt_node_rmppppppppStage0Seeds6_checked]

def bittt_node_rmppppppppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (705959) 1000000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (35260744519) 200000000000))⟩,
    ⟨34, true, ((mkRat (901885514973) 1000000000000))⟩,
    ⟨35, true, ((mkRat (52337601589) 125000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (536736690741) 1000000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (468451471091) 1000000000000))⟩,
    ⟨49, true, ((mkRat (207648957701) 1000000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (895777) 1000000))⟩,
    ⟨13, false, (1)⟩,
    ⟨14, false, ((mkRat (395207) 1000000))⟩,
    ⟨34, false, ((mkRat (48551711) 50000000))⟩,
    ⟨35, false, ((mkRat (37751287) 50000000))⟩,
    ⟨37, false, ((mkRat (19013286449) 25000000000))⟩,
    ⟨47, false, ((mkRat (431535911) 500000000))⟩,
    ⟨48, false, ((mkRat (166002479) 250000000))⟩,
    ⟨123, false, ((mkRat (143678962381) 200000000000))⟩,
    ⟨127, false, ((mkRat (188296365827) 200000000000))⟩,
    ⟨128, false, ((mkRat (440314265889) 500000000000))⟩,
    ⟨137, false, ((mkRat (739967) 1000000))⟩,
    ⟨138, false, ((mkRat (820502568341) 1000000000000))⟩,
    ⟨347, false, ((mkRat (533516207) 1000000000))⟩,
    ⟨348, false, ((mkRat (26675649071) 50000000000))⟩,
    ⟨12, true, ((mkRat (362303) 1000000))⟩,
    ⟨15, false, ((mkRat (209207) 1000000))⟩,
    ⟨48, true, ((mkRat (24603) 62500))⟩,
    ⟨49, false, ((mkRat (47801) 100000))⟩,
    ⟨389, false, ((mkRat (347513) 1000000))⟩,
    ⟨135, true, ((mkRat (51129) 500000))⟩,
    ⟨136, true, ((mkRat (99551) 1000000))⟩,
    ⟨49, true, ((mkRat (23887) 100000))⟩,
    ⟨138, true, ((mkRat (14671) 40000))⟩,
    ⟨78, true, ((mkRat (69749) 500000))⟩,
    ⟨178, true, ((mkRat (58369) 500000))⟩,
    ⟨78, true, ((mkRat (168527) 1000000))⟩,
    ⟨68, true, ((mkRat (95833) 1000000))⟩,
    ⟨379, true, ((mkRat (68927) 500000))⟩,
    ⟨56, true, ((mkRat (14143) 125000))⟩,
    ⟨46, true, ((mkRat (93359) 500000))⟩,
    ⟨79, true, ((mkRat (29403) 125000))⟩,
    ⟨389, true, ((mkRat (157309) 1000000))⟩,
    ⟨16, false, ((mkRat (807449) 1000000))⟩,
    ⟨16, true, ((mkRat (37393) 125000))⟩,
    ⟨37, true, ((mkRat (317813) 1000000))⟩,
    ⟨39, true, ((mkRat (827) 1600))⟩,
    ⟨47, true, ((mkRat (283547) 500000))⟩,
    ⟨347, true, ((mkRat (161927) 500000))⟩,
    ⟨348, true, ((mkRat (343309) 1000000))⟩,
    ⟨469, true, ((mkRat (107521) 1000000))⟩,
    ⟨56, true, ((mkRat (28583) 250000))⟩,
    ⟨578, true, ((mkRat (116359) 1000000))⟩,
    ⟨459, true, ((mkRat (111473) 1000000))⟩,
    ⟨16, false, ((mkRat (38971) 50000))⟩,
    ⟨469, true, ((mkRat (56621) 500000))⟩,
    ⟨678, true, ((mkRat (5259) 50000))⟩,
    ⟨379, true, ((mkRat (156819) 1000000))⟩,
    ⟨679, true, ((mkRat (15429) 125000))⟩,
    ⟨49, true, ((mkRat (51213) 200000))⟩,
    ⟨389, false, ((mkRat (331303) 1000000))⟩,
    ⟨46, true, ((mkRat (51883) 250000))⟩,
    ⟨16, true, ((mkRat (75083) 250000))⟩,
    ⟨47, true, ((mkRat (584289) 1000000))⟩,
    ⟨347, true, ((mkRat (342819) 1000000))⟩,
    ⟨467, true, ((mkRat (164837) 500000))⟩,
    ⟨56, true, ((mkRat (11951) 100000))⟩,
    ⟨49, true, ((mkRat (129531) 500000))⟩,
    ⟨178, true, ((mkRat (120803) 1000000))⟩,
    ⟨78, true, ((mkRat (176773) 1000000))⟩,
    ⟨46, true, ((mkRat (212141) 1000000))⟩,
    ⟨79, true, ((mkRat (123893) 500000))⟩,
    ⟨389, true, ((mkRat (10523) 62500))⟩,
    ⟨16, true, ((mkRat (30551) 100000))⟩,
    ⟨37, true, ((mkRat (5963) 15625))⟩,
    ⟨38, true, ((mkRat (9081) 15625))⟩,
    ⟨47, true, ((mkRat (74981) 125000))⟩,
    ⟨348, true, ((mkRat (5537) 15625))⟩,
    ⟨56, true, ((mkRat (121813) 1000000))⟩,
    ⟨578, true, ((mkRat (14907) 125000))⟩,
    ⟨459, true, ((mkRat (115229) 1000000))⟩,
    ⟨469, true, ((mkRat (3631) 31250))⟩,
    ⟨678, true, ((mkRat (13319) 125000))⟩,
    ⟨379, true, ((mkRat (84207) 500000))⟩,
    ⟨679, true, ((mkRat (26287) 200000))⟩,
    ⟨49, true, ((mkRat (10471) 40000))⟩,
    ⟨16, true, ((mkRat (307813) 1000000))⟩,
    ⟨47, true, ((mkRat (602561) 1000000))⟩,
    ⟨347, true, ((mkRat (177207) 500000))⟩,
    ⟨467, true, ((mkRat (340627) 1000000))⟩,
    ⟨56, true, ((mkRat (24471) 200000))⟩,
    ⟨49, true, ((mkRat (262247) 1000000))⟩,
    ⟨178, true, ((mkRat (60979) 500000))⟩,
    ⟨78, true, ((mkRat (757) 4000))⟩,
    ⟨46, true, ((mkRat (218161) 1000000))⟩,
    ⟨79, true, ((mkRat (125991) 500000))⟩,
    ⟨389, true, ((mkRat (88247) 500000))⟩,
    ⟨16, true, ((mkRat (61671) 200000))⟩,
    ⟨37, true, ((mkRat (393227) 1000000))⟩,
    ⟨38, true, ((mkRat (592243) 1000000))⟩,
    ⟨47, true, ((mkRat (607229) 1000000))⟩,
    ⟨348, true, ((mkRat (181247) 500000))⟩,
    ⟨56, true, ((mkRat (123899) 1000000))⟩,
    ⟨578, true, ((mkRat (122463) 1000000))⟩,
    ⟨459, true, ((mkRat (115961) 1000000))⟩,
    ⟨469, true, ((mkRat (4667) 40000))⟩,
    ⟨678, true, ((mkRat (27121) 250000))⟩,
    ⟨379, true, ((mkRat (85831) 500000))⟩,
    ⟨679, true, ((mkRat (133797) 1000000))⟩,
    ⟨49, true, ((mkRat (263061) 1000000))⟩,
    ⟨16, true, ((mkRat (309899) 1000000))⟩,
    ⟨47, true, ((mkRat (608043) 1000000))⟩,
    ⟨347, true, ((mkRat (178831) 500000))⟩,
    ⟨467, true, ((mkRat (21467) 62500))⟩,
    ⟨56, true, ((mkRat (62131) 500000))⟩,
    ⟨49, true, ((mkRat (263203) 1000000))⟩,
    ⟨178, true, ((mkRat (61853) 500000))⟩,
    ⟨78, true, ((mkRat (96177) 500000))⟩,
    ⟨46, true, ((mkRat (109899) 500000))⟩,
    ⟨79, true, ((mkRat (25309) 100000))⟩,
    ⟨389, true, ((mkRat (89047) 500000))⟩,
    ⟨16, true, ((mkRat (155131) 500000))⟩,
    ⟨37, true, ((mkRat (15859) 40000))⟩,
    ⟨38, true, ((mkRat (600369) 1000000))⟩,
    ⟨47, true, ((mkRat (609293) 1000000))⟩,
    ⟨348, true, ((mkRat (182047) 500000))⟩,
    ⟨56, true, ((mkRat (124733) 1000000))⟩,
    ⟨578, true, ((mkRat (24721) 200000))⟩,
    ⟨459, true, ((mkRat (116133) 1000000))⟩,
    ⟨469, true, ((mkRat (58407) 500000))⟩,
    ⟨678, true, ((mkRat (109007) 1000000))⟩,
    ⟨379, true, ((mkRat (43143) 250000))⟩,
    ⟨679, true, ((mkRat (5377) 40000))⟩,
    ⟨49, true, ((mkRat (263421) 1000000))⟩,
    ⟨16, true, ((mkRat (310733) 1000000))⟩,
    ⟨47, true, ((mkRat (609511) 1000000))⟩,
    ⟨347, true, ((mkRat (89643) 250000))⟩,
    ⟨467, true, ((mkRat (344239) 1000000))⟩,
    ⟨56, true, ((mkRat (31211) 250000))⟩,
    ⟨49, true, ((mkRat (263459) 1000000))⟩,
    ⟨178, true, ((mkRat (124141) 1000000))⟩,
    ⟨78, true, ((mkRat (38927) 200000))⟩,
    ⟨46, true, ((mkRat (110119) 500000))⟩,
    ⟨79, true, ((mkRat (126823) 500000))⟩,
    ⟨389, true, ((mkRat (89271) 500000))⟩,
    ⟨16, true, ((mkRat (77711) 250000))⟩,
    ⟨37, true, ((mkRat (79477) 200000))⟩,
    ⟨38, true, ((mkRat (601969) 1000000))⟩,
    ⟨47, true, ((mkRat (122021) 200000))⟩,
    ⟨348, true, ((mkRat (182271) 500000))⟩,
    ⟨56, true, ((mkRat (62487) 500000))⟩,
    ⟨578, true, ((mkRat (31061) 250000))⟩,
    ⟨459, true, ((mkRat (5809) 50000))⟩,
    ⟨469, true, ((mkRat (116851) 1000000))⟩,
    ⟨678, true, ((mkRat (109367) 1000000))⟩,
    ⟨379, true, ((mkRat (172827) 1000000))⟩,
    ⟨679, true, ((mkRat (134681) 1000000))⟩,
    ⟨49, true, ((mkRat (131781) 500000))⟩,
    ⟨16, true, ((mkRat (155487) 500000))⟩,
    ⟨47, true, ((mkRat (19069) 31250))⟩,
    ⟨347, true, ((mkRat (358827) 1000000))⟩,
    ⟨467, true, ((mkRat (86133) 250000))⟩,
    ⟨56, true, ((mkRat (31251) 250000))⟩,
    ⟨49, true, ((mkRat (13179) 50000))⟩,
    ⟨178, true, ((mkRat (6223) 50000))⟩,
    ⟨78, true, ((mkRat (48771) 250000))⟩,
    ⟨46, true, ((mkRat (220419) 1000000))⟩,
    ⟨79, true, ((mkRat (253769) 1000000))⟩,
    ⟨389, true, ((mkRat (178667) 1000000))⟩,
    ⟨16, true, ((mkRat (77751) 250000))⟩,
    ⟨37, true, ((mkRat (9941) 25000))⟩,
    ⟨38, true, ((mkRat (602417) 1000000))⟩,
    ⟨47, true, ((mkRat (610349) 1000000))⟩,
    ⟨348, true, ((mkRat (364667) 1000000))⟩,
    ⟨56, true, ((mkRat (62527) 500000))⟩,
    ⟨578, true, ((mkRat (4977) 40000))⟩,
    ⟨459, true, ((mkRat (116199) 1000000))⟩,
    ⟨469, true, ((mkRat (29217) 250000))⟩,
    ⟨678, true, ((mkRat (27361) 250000))⟩,
    ⟨379, true, ((mkRat (86449) 500000))⟩,
    ⟨679, true, ((mkRat (33689) 250000))⟩,
    ⟨49, true, ((mkRat (52721) 200000))⟩,
    ⟨16, true, ((mkRat (155527) 500000))⟩,
    ⟨47, true, ((mkRat (305187) 500000))⟩,
    ⟨347, true, ((mkRat (179449) 500000))⟩,
    ⟨467, true, ((mkRat (21539) 62500))⟩,
    ⟨56, true, ((mkRat (62533) 500000))⟩,
    ⟨134, true, ((mkRat (13977) 50000))⟩,
    ⟨49, true, ((mkRat (263609) 1000000))⟩,
    ⟨178, true, ((mkRat (124523) 1000000))⟩,
    ⟨78, true, ((mkRat (19521) 100000))⟩,
    ⟨46, true, ((mkRat (220471) 1000000))⟩,
    ⟨79, true, ((mkRat (253803) 1000000))⟩,
    ⟨389, true, ((mkRat (89351) 500000))⟩,
    ⟨16, true, ((mkRat (155533) 500000))⟩,
    ⟨37, true, ((mkRat (397711) 1000000))⟩,
    ⟨38, true, ((mkRat (301271) 500000))⟩,
    ⟨47, true, ((mkRat (152603) 250000))⟩,
    ⟨348, true, ((mkRat (182351) 500000))⟩,
    ⟨56, true, ((mkRat (125081) 1000000))⟩,
    ⟨578, true, ((mkRat (12447) 100000))⟩,
    ⟨459, true, ((mkRat (29051) 250000))⟩,
    ⟨469, true, ((mkRat (14609) 125000))⟩,
    ⟨678, true, ((mkRat (21893) 200000))⟩,
    ⟨379, true, ((mkRat (86459) 500000))⟩,
    ⟨679, true, ((mkRat (67389) 500000))⟩,
    ⟨49, true, ((mkRat (4119) 15625))⟩,
    ⟨16, true, ((mkRat (311081) 1000000))⟩,
    ⟨47, true, ((mkRat (610419) 1000000))⟩,
    ⟨347, true, ((mkRat (179459) 500000))⟩,
    ⟨467, true, ((mkRat (6893) 20000))⟩,
    ⟨56, true, ((mkRat (31271) 250000))⟩,
    ⟨137, true, ((mkRat (46929) 125000))⟩,
    ⟨134, true, ((mkRat (139777) 500000))⟩,
    ⟨49, true, ((mkRat (263617) 1000000))⟩,
    ⟨178, true, ((mkRat (124541) 1000000))⟩,
    ⟨78, true, ((mkRat (39049) 200000))⟩,
    ⟨46, true, ((mkRat (110243) 500000))⟩,
    ⟨79, true, ((mkRat (63453) 250000))⟩,
    ⟨389, true, ((mkRat (22339) 125000))⟩,
    ⟨16, true, ((mkRat (77771) 250000))⟩,
    ⟨37, true, ((mkRat (397731) 1000000))⟩,
    ⟨38, true, ((mkRat (602577) 1000000))⟩,
    ⟨47, true, ((mkRat (610429) 1000000))⟩,
    ⟨348, true, ((mkRat (45589) 125000))⟩,
    ⟨56, true, ((mkRat (3909) 31250))⟩,
    ⟨357, true, ((mkRat (371937) 1000000))⟩,
    ⟨578, true, ((mkRat (62241) 500000))⟩,
    ⟨459, true, ((mkRat (58103) 500000))⟩,
    ⟨367, true, ((mkRat (94803) 1000000))⟩,
    ⟨469, true, ((mkRat (58437) 500000))⟩,
    ⟨678, true, ((mkRat (109471) 1000000))⟩,
    ⟨689, true, ((mkRat (103481) 1000000))⟩,
    ⟨379, true, ((mkRat (43231) 250000))⟩,
    ⟨679, true, ((mkRat (2106) 15625))⟩,
    ⟨49, true, ((mkRat (263619) 1000000))⟩,
    ⟨16, true, ((mkRat (19443) 62500))⟩,
    ⟨47, true, ((mkRat (610431) 1000000))⟩,
    ⟨347, true, ((mkRat (89731) 250000))⟩,
    ⟨467, true, ((mkRat (172329) 500000))⟩,
    ⟨468, true, ((mkRat (62671) 200000))⟩,
    ⟨56, true, ((mkRat (125089) 1000000))⟩,
    ⟨137, true, ((mkRat (46931) 125000))⟩,
    ⟨78, true, ((mkRat (39051) 200000))⟩,
    ⟨46, true, ((mkRat (22049) 100000))⟩,
    ⟨79, true, ((mkRat (50763) 200000))⟩,
    ⟨139, true, ((mkRat (244683) 1000000))⟩,
    ⟨389, true, ((mkRat (35743) 200000))⟩,
    ⟨16, true, ((mkRat (311089) 1000000))⟩,
    ⟨37, true, ((mkRat (397737) 1000000))⟩,
    ⟨38, true, ((mkRat (602587) 1000000))⟩,
    ⟨47, true, ((mkRat (305217) 500000))⟩,
    ⟨138, true, ((mkRat (258199) 500000))⟩,
    ⟨348, true, ((mkRat (72943) 200000))⟩,
    ⟨56, true, ((mkRat (125091) 1000000))⟩,
    ⟨357, true, ((mkRat (74389) 200000))⟩,
    ⟨358, true, ((mkRat (7131) 15625))⟩,
    ⟨367, true, ((mkRat (18961) 200000))⟩,
    ⟨368, true, ((mkRat (65219) 500000))⟩,
    ⟨379, true, ((mkRat (6917) 40000))⟩,
    ⟨49, true, ((mkRat (13181) 50000))⟩,
    ⟨16, true, ((mkRat (311091) 1000000))⟩,
    ⟨48, true, ((mkRat (22481) 50000))⟩,
    ⟨347, true, ((mkRat (14357) 40000))⟩,
    ⟨78, true, ((mkRat (97629) 500000))⟩,
    ⟨79, true, ((mkRat (31727) 125000))⟩,
    ⟨389, true, ((mkRat (44679) 250000))⟩,
    ⟨37, true, ((mkRat (198869) 500000))⟩,
    ⟨348, true, ((mkRat (91179) 250000))⟩,
    ⟨379, true, ((mkRat (86463) 500000))⟩]
theorem bittt_node_rmppppppppStage0Records_eq : bittt_node_rmppppppppStage0Records = bittt_node_rmppppppppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmppppppppStage0Area0_checked :
    bittt_node_rmppppppppStage0.area.checkSlice .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 bittt_node_rmppppppppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Area1_checked :
    bittt_node_rmppppppppStage0.area.checkSlice .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 bittt_node_rmppppppppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Area2_checked :
    bittt_node_rmppppppppStage0.area.checkSlice .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 bittt_node_rmppppppppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Area3_checked :
    bittt_node_rmppppppppStage0.area.checkSlice .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 bittt_node_rmppppppppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Area4_checked :
    bittt_node_rmppppppppStage0.area.checkSlice .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 bittt_node_rmppppppppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Area5_checked :
    bittt_node_rmppppppppStage0.area.checkSlice .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 bittt_node_rmppppppppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Area6_checked :
    bittt_node_rmppppppppStage0.area.checkSlice .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 bittt_node_rmppppppppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Area7_checked :
    bittt_node_rmppppppppStage0.area.checkSlice .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 bittt_node_rmppppppppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Area8_checked :
    bittt_node_rmppppppppStage0.area.checkSlice .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 bittt_node_rmppppppppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Area9_checked :
    bittt_node_rmppppppppStage0.area.checkSlice .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 bittt_node_rmppppppppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Area10_checked :
    bittt_node_rmppppppppStage0.area.checkSlice .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 bittt_node_rmppppppppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Area11_checked :
    bittt_node_rmppppppppStage0.area.checkSlice .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 bittt_node_rmppppppppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Area12_checked :
    bittt_node_rmppppppppStage0.area.checkSlice .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 bittt_node_rmppppppppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Area13_checked :
    bittt_node_rmppppppppStage0.area.checkSlice .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 bittt_node_rmppppppppStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Area14_checked :
    bittt_node_rmppppppppStage0.area.checkSlice .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 bittt_node_rmppppppppStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Area15_checked :
    bittt_node_rmppppppppStage0.area.checkSlice .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 bittt_node_rmppppppppStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Area16_checked :
    bittt_node_rmppppppppStage0.area.checkSlice .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 bittt_node_rmppppppppStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Area17_checked :
    bittt_node_rmppppppppStage0.area.checkSlice .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 bittt_node_rmppppppppStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Area18_checked :
    bittt_node_rmppppppppStage0.area.checkSlice .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 bittt_node_rmppppppppStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Area19_checked :
    bittt_node_rmppppppppStage0.area.checkSlice .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 bittt_node_rmppppppppStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Area20_checked :
    bittt_node_rmppppppppStage0.area.checkSlice .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 bittt_node_rmppppppppStage0Records (240,5) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Area_checked :
    bittt_node_rmppppppppStage0.area.check .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmppppppppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 5)] bittt_node_rmppppppppStage0Records_eq (by decide +kernel) bittt_node_rmppppppppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppppppStage0Area0_checked, bittt_node_rmppppppppStage0Area1_checked, bittt_node_rmppppppppStage0Area2_checked, bittt_node_rmppppppppStage0Area3_checked, bittt_node_rmppppppppStage0Area4_checked, bittt_node_rmppppppppStage0Area5_checked, bittt_node_rmppppppppStage0Area6_checked, bittt_node_rmppppppppStage0Area7_checked, bittt_node_rmppppppppStage0Area8_checked, bittt_node_rmppppppppStage0Area9_checked, bittt_node_rmppppppppStage0Area10_checked, bittt_node_rmppppppppStage0Area11_checked, bittt_node_rmppppppppStage0Area12_checked, bittt_node_rmppppppppStage0Area13_checked, bittt_node_rmppppppppStage0Area14_checked, bittt_node_rmppppppppStage0Area15_checked, bittt_node_rmppppppppStage0Area16_checked, bittt_node_rmppppppppStage0Area17_checked, bittt_node_rmppppppppStage0Area18_checked, bittt_node_rmppppppppStage0Area19_checked, bittt_node_rmppppppppStage0Area20_checked]

theorem bittt_node_rmppppppppStage0Factors0_checked :
    (listSlice bittt_node_rmppppppppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 bittt_node_rmppppppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Factors1_checked :
    (listSlice bittt_node_rmppppppppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 bittt_node_rmppppppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Factors2_checked :
    (listSlice bittt_node_rmppppppppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 bittt_node_rmppppppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Factors3_checked :
    (listSlice bittt_node_rmppppppppStage0.coordinate.factors (24,2)).all (CoordinateFactor.check .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 bittt_node_rmppppppppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Factors_checked : bittt_node_rmppppppppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 bittt_node_rmppppppppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppppppStage0Factors0_checked, bittt_node_rmppppppppStage0Factors1_checked, bittt_node_rmppppppppStage0Factors2_checked, bittt_node_rmppppppppStage0Factors3_checked]

def bittt_node_rmppppppppStage0CutData1 : List Cut := (bittt_node_rmppppppppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmppppppppStage0CutBox1 : Box := [((mkRat (4961) 6250), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (309263) 1000000), (mkRat (442399) 500000)), ((mkRat (125107) 1000000), (mkRat (578173) 1000000)), ((mkRat (402591) 500000), 1), ((mkRat (120327) 200000), (mkRat (843787) 1000000)), ((mkRat (347) 500), (mkRat (874319) 1000000)), ((mkRat (188449) 250000), 1), ((mkRat (265179) 500000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (816557) 1000000))]
theorem bittt_node_rmppppppppStage0Cut1_checked : fastRefineBox (bittt_node_rmppppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0CutData1 = some bittt_node_rmppppppppStage0CutBox1 := by
  decide +kernel

def bittt_node_rmppppppppStage0CutData2 : List Cut := (bittt_node_rmppppppppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmppppppppStage0CutBox2 : Box := [((mkRat (4961) 6250), (mkRat (31219) 31250)), ((mkRat (74921) 200000), (mkRat (35829) 40000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (23273) 250000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (382107) 500000)), ((mkRat (309263) 1000000), (mkRat (442399) 500000)), ((mkRat (125107) 1000000), (mkRat (578173) 1000000)), ((mkRat (402591) 500000), 1), ((mkRat (120327) 200000), (mkRat (843787) 1000000)), ((mkRat (347) 500), (mkRat (874319) 1000000)), ((mkRat (191471) 250000), 1), ((mkRat (265179) 500000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (816557) 1000000))]
theorem bittt_node_rmppppppppStage0Cut2_checked : fastRefineBox (bittt_node_rmppppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage0CutBox1 bittt_node_rmppppppppStage0CutData2 = some bittt_node_rmppppppppStage0CutBox2 := by
  decide +kernel

def bittt_node_rmppppppppStage0CutData3 : List Cut := (bittt_node_rmppppppppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmppppppppStage0CutBox3 : Box := [((mkRat (4961) 6250), (mkRat (31219) 31250)), ((mkRat (74921) 200000), (mkRat (35829) 40000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (23273) 250000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (382107) 500000)), ((mkRat (311399) 1000000), (mkRat (881093) 1000000)), ((mkRat (125107) 1000000), (mkRat (118409) 250000)), ((mkRat (402591) 500000), 1), ((mkRat (120327) 200000), (mkRat (843787) 1000000)), ((mkRat (347) 500), (mkRat (874319) 1000000)), ((mkRat (191471) 250000), 1), ((mkRat (265179) 500000), (mkRat (383153) 500000)), ((mkRat (523281) 1000000), (mkRat (816557) 1000000))]
theorem bittt_node_rmppppppppStage0Cut3_checked : fastRefineBox (bittt_node_rmppppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage0CutBox2 bittt_node_rmppppppppStage0CutData3 = some bittt_node_rmppppppppStage0CutBox3 := by
  decide +kernel

def bittt_node_rmppppppppStage0CutData4 : List Cut := (bittt_node_rmppppppppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmppppppppStage0CutBox4 : Box := [((mkRat (4961) 6250), (mkRat (31219) 31250)), ((mkRat (74921) 200000), (mkRat (35829) 40000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (23273) 250000), (mkRat (209023) 1000000)), ((mkRat (58859) 125000), (mkRat (382107) 500000)), ((mkRat (311399) 1000000), (mkRat (881093) 1000000)), ((mkRat (125329) 1000000), (mkRat (118409) 250000)), ((mkRat (402591) 500000), 1), ((mkRat (120327) 200000), (mkRat (843787) 1000000)), ((mkRat (347) 500), (mkRat (874319) 1000000)), ((mkRat (191471) 250000), 1), ((mkRat (265179) 500000), (mkRat (148351) 200000)), ((mkRat (572897) 1000000), (mkRat (816557) 1000000))]
theorem bittt_node_rmppppppppStage0Cut4_checked : fastRefineBox (bittt_node_rmppppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage0CutBox3 bittt_node_rmppppppppStage0CutData4 = some bittt_node_rmppppppppStage0CutBox4 := by
  decide +kernel

def bittt_node_rmppppppppStage0CutData5 : List Cut := (bittt_node_rmppppppppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmppppppppStage0CutBox5 : Box := [((mkRat (4961) 6250), (mkRat (31219) 31250)), ((mkRat (74921) 200000), (mkRat (35829) 40000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279277) 1000000), (mkRat (395207) 1000000)), ((mkRat (23273) 250000), (mkRat (209023) 1000000)), ((mkRat (58859) 125000), (mkRat (382107) 500000)), ((mkRat (311399) 1000000), (mkRat (438263) 500000)), ((mkRat (125329) 1000000), (mkRat (118409) 250000)), ((mkRat (805411) 1000000), 1), ((mkRat (300913) 500000), (mkRat (843787) 1000000)), ((mkRat (694689) 1000000), (mkRat (874319) 1000000)), ((mkRat (191471) 250000), 1), ((mkRat (265179) 500000), (mkRat (148351) 200000)), ((mkRat (572897) 1000000), (mkRat (816557) 1000000))]
theorem bittt_node_rmppppppppStage0Cut5_checked : fastRefineBox (bittt_node_rmppppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage0CutBox4 bittt_node_rmppppppppStage0CutData5 = some bittt_node_rmppppppppStage0CutBox5 := by
  decide +kernel

def bittt_node_rmppppppppStage0CutData6 : List Cut := (bittt_node_rmppppppppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmppppppppStage0CutBox6 : Box := [((mkRat (4961) 6250), (mkRat (998797) 1000000)), ((mkRat (74921) 200000), (mkRat (895621) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279277) 1000000), (mkRat (395207) 1000000)), ((mkRat (11639) 125000), (mkRat (209023) 1000000)), ((mkRat (58859) 125000), (mkRat (382107) 500000)), ((mkRat (311399) 1000000), (mkRat (438263) 500000)), ((mkRat (125329) 1000000), (mkRat (118409) 250000)), ((mkRat (805411) 1000000), 1), ((mkRat (300913) 500000), (mkRat (843709) 1000000)), ((mkRat (694689) 1000000), (mkRat (874319) 1000000)), ((mkRat (766139) 1000000), 1), ((mkRat (265179) 500000), (mkRat (148351) 200000)), ((mkRat (572897) 1000000), (mkRat (816557) 1000000))]
theorem bittt_node_rmppppppppStage0Cut6_checked : fastRefineBox (bittt_node_rmppppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage0CutBox5 bittt_node_rmppppppppStage0CutData6 = some bittt_node_rmppppppppStage0CutBox6 := by
  decide +kernel

def bittt_node_rmppppppppStage0CutData7 : List Cut := (bittt_node_rmppppppppStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmppppppppStage0CutBox7 : Box := [((mkRat (4961) 6250), (mkRat (998797) 1000000)), ((mkRat (74921) 200000), (mkRat (895621) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279277) 1000000), (mkRat (395207) 1000000)), ((mkRat (11639) 125000), (mkRat (209023) 1000000)), ((mkRat (58859) 125000), (mkRat (382057) 500000)), ((mkRat (62293) 200000), (mkRat (438263) 500000)), ((mkRat (125329) 1000000), (mkRat (473391) 1000000)), ((mkRat (805411) 1000000), 1), ((mkRat (300913) 500000), (mkRat (843709) 1000000)), ((mkRat (694689) 1000000), (mkRat (874319) 1000000)), ((mkRat (390521) 500000), 1), ((mkRat (265289) 500000), (mkRat (148351) 200000)), ((mkRat (572897) 1000000), (mkRat (816557) 1000000))]
theorem bittt_node_rmppppppppStage0Cut7_checked : fastRefineBox (bittt_node_rmppppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage0CutBox6 bittt_node_rmppppppppStage0CutData7 = some bittt_node_rmppppppppStage0CutBox7 := by
  decide +kernel

def bittt_node_rmppppppppStage0CutData8 : List Cut := (bittt_node_rmppppppppStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmppppppppStage0CutBox8 : Box := [((mkRat (4961) 6250), (mkRat (998797) 1000000)), ((mkRat (74921) 200000), (mkRat (895621) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279277) 1000000), (mkRat (395207) 1000000)), ((mkRat (11639) 125000), (mkRat (26123) 125000)), ((mkRat (235461) 500000), (mkRat (382057) 500000)), ((mkRat (62293) 200000), (mkRat (438263) 500000)), ((mkRat (125329) 1000000), (mkRat (473391) 1000000)), ((mkRat (805411) 1000000), 1), ((mkRat (300913) 500000), (mkRat (843709) 1000000)), ((mkRat (694689) 1000000), (mkRat (874319) 1000000)), ((mkRat (390521) 500000), 1), ((mkRat (265289) 500000), (mkRat (734797) 1000000)), ((mkRat (573131) 1000000), (mkRat (204117) 250000))]
theorem bittt_node_rmppppppppStage0Cut8_checked : fastRefineBox (bittt_node_rmppppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage0CutBox7 bittt_node_rmppppppppStage0CutData8 = some bittt_node_rmppppppppStage0CutBox8 := by
  decide +kernel

def bittt_node_rmppppppppStage0CutData9 : List Cut := (bittt_node_rmppppppppStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmppppppppStage0CutBox9 : Box := [((mkRat (4961) 6250), (mkRat (998797) 1000000)), ((mkRat (187521) 500000), (mkRat (895621) 1000000)), ((mkRat (51919) 500000), (mkRat (61993) 250000)), ((mkRat (279277) 1000000), (mkRat (395207) 1000000)), ((mkRat (11639) 125000), (mkRat (26123) 125000)), ((mkRat (235461) 500000), (mkRat (382057) 500000)), ((mkRat (62293) 200000), (mkRat (876413) 1000000)), ((mkRat (125329) 1000000), (mkRat (473391) 1000000)), ((mkRat (805411) 1000000), 1), ((mkRat (300913) 500000), (mkRat (843709) 1000000)), ((mkRat (694689) 1000000), (mkRat (874319) 1000000)), ((mkRat (390521) 500000), 1), ((mkRat (265289) 500000), (mkRat (734797) 1000000)), ((mkRat (580341) 1000000), (mkRat (204117) 250000))]
theorem bittt_node_rmppppppppStage0Cut9_checked : fastRefineBox (bittt_node_rmppppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage0CutBox8 bittt_node_rmppppppppStage0CutData9 = some bittt_node_rmppppppppStage0CutBox9 := by
  decide +kernel

def bittt_node_rmppppppppStage0CutData10 : List Cut := (bittt_node_rmppppppppStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmppppppppStage0CutBox10 : Box := [((mkRat (4961) 6250), (mkRat (998797) 1000000)), ((mkRat (187521) 500000), (mkRat (895621) 1000000)), ((mkRat (51919) 500000), (mkRat (61993) 250000)), ((mkRat (34917) 125000), (mkRat (395207) 1000000)), ((mkRat (11639) 125000), (mkRat (26123) 125000)), ((mkRat (235461) 500000), (mkRat (382057) 500000)), ((mkRat (62293) 200000), (mkRat (876413) 1000000)), ((mkRat (125329) 1000000), (mkRat (473391) 1000000)), ((mkRat (805533) 1000000), 1), ((mkRat (120377) 200000), (mkRat (843709) 1000000)), ((mkRat (138967) 200000), (mkRat (874303) 1000000)), ((mkRat (390521) 500000), 1), ((mkRat (265289) 500000), (mkRat (734797) 1000000)), ((mkRat (580341) 1000000), (mkRat (204117) 250000))]
theorem bittt_node_rmppppppppStage0Cut10_checked : fastRefineBox (bittt_node_rmppppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage0CutBox9 bittt_node_rmppppppppStage0CutData10 = some bittt_node_rmppppppppStage0CutBox10 := by
  decide +kernel

def bittt_node_rmppppppppStage0CutData11 : List Cut := (bittt_node_rmppppppppStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmppppppppStage0CutBox11 : Box := [((mkRat (4961) 6250), (mkRat (123313) 125000)), ((mkRat (187521) 500000), (mkRat (447297) 500000)), ((mkRat (51919) 500000), (mkRat (61993) 250000)), ((mkRat (34917) 125000), (mkRat (395207) 1000000)), ((mkRat (1473) 15625), (mkRat (26123) 125000)), ((mkRat (235461) 500000), (mkRat (758321) 1000000)), ((mkRat (62293) 200000), (mkRat (876413) 1000000)), ((mkRat (125329) 1000000), (mkRat (473391) 1000000)), ((mkRat (805533) 1000000), 1), ((mkRat (120377) 200000), (mkRat (843689) 1000000)), ((mkRat (138967) 200000), (mkRat (874303) 1000000)), ((mkRat (390521) 500000), 1), ((mkRat (265289) 500000), (mkRat (734797) 1000000)), ((mkRat (580341) 1000000), (mkRat (204117) 250000))]
theorem bittt_node_rmppppppppStage0Cut11_checked : fastRefineBox (bittt_node_rmppppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage0CutBox10 bittt_node_rmppppppppStage0CutData11 = some bittt_node_rmppppppppStage0CutBox11 := by
  decide +kernel

def bittt_node_rmppppppppStage0CutData12 : List Cut := (bittt_node_rmppppppppStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmppppppppStage0CutBox12 : Box := [((mkRat (4961) 6250), (mkRat (123313) 125000)), ((mkRat (187521) 500000), (mkRat (447297) 500000)), ((mkRat (51919) 500000), (mkRat (61993) 250000)), ((mkRat (34917) 125000), (mkRat (395207) 1000000)), ((mkRat (1473) 15625), (mkRat (26123) 125000)), ((mkRat (235461) 500000), (mkRat (758321) 1000000)), ((mkRat (157673) 500000), (mkRat (876413) 1000000)), ((mkRat (125329) 1000000), (mkRat (118331) 250000)), ((mkRat (805533) 1000000), 1), ((mkRat (120377) 200000), (mkRat (843689) 1000000)), ((mkRat (138967) 200000), (mkRat (874303) 1000000)), ((mkRat (157199) 200000), 1), ((mkRat (265351) 500000), (mkRat (734797) 1000000)), ((mkRat (580341) 1000000), (mkRat (51027) 62500))]
theorem bittt_node_rmppppppppStage0Cut12_checked : fastRefineBox (bittt_node_rmppppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage0CutBox11 bittt_node_rmppppppppStage0CutData12 = some bittt_node_rmppppppppStage0CutBox12 := by
  decide +kernel

def bittt_node_rmppppppppStage0CutData13 : List Cut := (bittt_node_rmppppppppStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmppppppppStage0CutBox13 : Box := [((mkRat (4961) 6250), (mkRat (123313) 125000)), ((mkRat (187521) 500000), (mkRat (447297) 500000)), ((mkRat (51919) 500000), (mkRat (61993) 250000)), ((mkRat (34917) 125000), (mkRat (395207) 1000000)), ((mkRat (1473) 15625), (mkRat (103347) 500000)), ((mkRat (236929) 500000), (mkRat (758321) 1000000)), ((mkRat (157673) 500000), (mkRat (876413) 1000000)), ((mkRat (7859) 62500), (mkRat (118331) 250000)), ((mkRat (805533) 1000000), 1), ((mkRat (120377) 200000), (mkRat (843689) 1000000)), ((mkRat (138967) 200000), (mkRat (874303) 1000000)), ((mkRat (157199) 200000), 1), ((mkRat (265351) 500000), (mkRat (366871) 500000)), ((mkRat (583469) 1000000), (mkRat (51027) 62500))]
theorem bittt_node_rmppppppppStage0Cut13_checked : fastRefineBox (bittt_node_rmppppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage0CutBox12 bittt_node_rmppppppppStage0CutData13 = some bittt_node_rmppppppppStage0CutBox13 := by
  decide +kernel

def bittt_node_rmppppppppStage0CutData14 : List Cut := (bittt_node_rmppppppppStage0.coordinate.updates.drop 65).take 3
def bittt_node_rmppppppppStage0CutBox14 : Box := [((mkRat (4961) 6250), (mkRat (123313) 125000)), ((mkRat (187521) 500000), (mkRat (447297) 500000)), ((mkRat (51919) 500000), (mkRat (247911) 1000000)), ((mkRat (34917) 125000), (mkRat (79039) 200000)), ((mkRat (1473) 15625), (mkRat (103347) 500000)), ((mkRat (236929) 500000), (mkRat (758321) 1000000)), ((mkRat (157673) 500000), (mkRat (876151) 1000000)), ((mkRat (7859) 62500), (mkRat (118331) 250000)), ((mkRat (805533) 1000000), 1), ((mkRat (120377) 200000), (mkRat (843689) 1000000)), ((mkRat (138967) 200000), (mkRat (874303) 1000000)), ((mkRat (157199) 200000), 1), ((mkRat (265351) 500000), (mkRat (366871) 500000)), ((mkRat (583469) 1000000), (mkRat (51027) 62500))]
theorem bittt_node_rmppppppppStage0Cut14_checked : fastRefineBox (bittt_node_rmppppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage0CutBox13 bittt_node_rmppppppppStage0CutData14 = some bittt_node_rmppppppppStage0CutBox14 := by
  decide +kernel

theorem bittt_node_rmppppppppStage0Cuts_checked :
    fastRefineBox (bittt_node_rmppppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0.coordinate.updates = some bittt_node_rmppppppppStage0.coordinate.final := by
  let chunks := bittt_node_rmppppppppStage0CutData1 ++ (bittt_node_rmppppppppStage0CutData2 ++ (bittt_node_rmppppppppStage0CutData3 ++ (bittt_node_rmppppppppStage0CutData4 ++ (bittt_node_rmppppppppStage0CutData5 ++ (bittt_node_rmppppppppStage0CutData6 ++ (bittt_node_rmppppppppStage0CutData7 ++ (bittt_node_rmppppppppStage0CutData8 ++ (bittt_node_rmppppppppStage0CutData9 ++ (bittt_node_rmppppppppStage0CutData10 ++ (bittt_node_rmppppppppStage0CutData11 ++ (bittt_node_rmppppppppStage0CutData12 ++ (bittt_node_rmppppppppStage0CutData13 ++ (bittt_node_rmppppppppStage0CutData14)))))))))))))
  have hUpdates : chunks = bittt_node_rmppppppppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmppppppppStage0CutBox14 = bittt_node_rmppppppppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmppppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage0Input updates = some bittt_node_rmppppppppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmppppppppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmppppppppStage0Cut1_checked (fastRefineBox_compose bittt_node_rmppppppppStage0Cut2_checked (fastRefineBox_compose bittt_node_rmppppppppStage0Cut3_checked (fastRefineBox_compose bittt_node_rmppppppppStage0Cut4_checked (fastRefineBox_compose bittt_node_rmppppppppStage0Cut5_checked (fastRefineBox_compose bittt_node_rmppppppppStage0Cut6_checked (fastRefineBox_compose bittt_node_rmppppppppStage0Cut7_checked (fastRefineBox_compose bittt_node_rmppppppppStage0Cut8_checked (fastRefineBox_compose bittt_node_rmppppppppStage0Cut9_checked (fastRefineBox_compose bittt_node_rmppppppppStage0Cut10_checked (fastRefineBox_compose bittt_node_rmppppppppStage0Cut11_checked (fastRefineBox_compose bittt_node_rmppppppppStage0Cut12_checked (fastRefineBox_compose bittt_node_rmppppppppStage0Cut13_checked (bittt_node_rmppppppppStage0Cut14_checked)))))))))))))))

theorem bittt_node_rmppppppppStage0Coordinate_checked :
    bittt_node_rmppppppppStage0.coordinate.check .bittt bittt_node_rmppppppppStage0Input bittt_node_rmppppppppStage0Facts6 bittt_node_rmppppppppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmppppppppStage0Factors_checked bittt_node_rmppppppppStage0Cuts_checked

theorem bittt_node_rmppppppppStage0_checked : bittt_node_rmppppppppStage0.check .bittt bittt_node_rmppppppppStage0Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmppppppppStage0Signs_checked bittt_node_rmppppppppStage0Area_checked (bittt_node_rmppppppppStage0Records_eq ▸ bittt_node_rmppppppppStage0Coordinate_checked)

def bittt_node_rmppppppppStage1Input : Box := [((mkRat (4961) 6250), (mkRat (123313) 125000)), ((mkRat (187521) 500000), (mkRat (447297) 500000)), ((mkRat (51919) 500000), (mkRat (247911) 1000000)), ((mkRat (34917) 125000), (mkRat (79039) 200000)), ((mkRat (1473) 15625), (mkRat (103347) 500000)), ((mkRat (236929) 500000), (mkRat (758321) 1000000)), ((mkRat (157673) 500000), (mkRat (876151) 1000000)), ((mkRat (7859) 62500), (mkRat (118331) 250000)), ((mkRat (805533) 1000000), 1), ((mkRat (120377) 200000), (mkRat (843689) 1000000)), ((mkRat (138967) 200000), (mkRat (874303) 1000000)), ((mkRat (157199) 200000), 1), ((mkRat (265351) 500000), (mkRat (366871) 500000)), ((mkRat (583469) 1000000), (mkRat (51027) 62500))]

def bittt_node_rmppppppppStage1Facts0 : List SFact := (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmppppppppStage1SignData1 : List SignStep := (bittt_node_rmppppppppStage1.signs.drop 0).take 8
def bittt_node_rmppppppppStage1Facts1 : List SFact := bittt_node_rmppppppppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppppStage1Facts0
theorem bittt_node_rmppppppppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts0 bittt_node_rmppppppppStage1SignData1 = some bittt_node_rmppppppppStage1Facts1 := by
  decide +kernel

def bittt_node_rmppppppppStage1SignData2 : List SignStep := (bittt_node_rmppppppppStage1.signs.drop 8).take 8
def bittt_node_rmppppppppStage1Facts2 : List SFact := bittt_node_rmppppppppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppppStage1Facts1
theorem bittt_node_rmppppppppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts1 bittt_node_rmppppppppStage1SignData2 = some bittt_node_rmppppppppStage1Facts2 := by
  decide +kernel

def bittt_node_rmppppppppStage1SignData3 : List SignStep := (bittt_node_rmppppppppStage1.signs.drop 16).take 8
def bittt_node_rmppppppppStage1Facts3 : List SFact := bittt_node_rmppppppppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppppStage1Facts2
theorem bittt_node_rmppppppppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts2 bittt_node_rmppppppppStage1SignData3 = some bittt_node_rmppppppppStage1Facts3 := by
  decide +kernel

def bittt_node_rmppppppppStage1SignData4 : List SignStep := (bittt_node_rmppppppppStage1.signs.drop 24).take 8
def bittt_node_rmppppppppStage1Facts4 : List SFact := bittt_node_rmppppppppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppppStage1Facts3
theorem bittt_node_rmppppppppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts3 bittt_node_rmppppppppStage1SignData4 = some bittt_node_rmppppppppStage1Facts4 := by
  decide +kernel

def bittt_node_rmppppppppStage1SignData5 : List SignStep := (bittt_node_rmppppppppStage1.signs.drop 32).take 8
def bittt_node_rmppppppppStage1Facts5 : List SFact := bittt_node_rmppppppppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppppStage1Facts4
theorem bittt_node_rmppppppppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts4 bittt_node_rmppppppppStage1SignData5 = some bittt_node_rmppppppppStage1Facts5 := by
  decide +kernel

def bittt_node_rmppppppppStage1SignData6 : List SignStep := (bittt_node_rmppppppppStage1.signs.drop 40).take 2
def bittt_node_rmppppppppStage1Facts6 : List SFact := bittt_node_rmppppppppStage1SignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppppStage1Facts5
theorem bittt_node_rmppppppppStage1Signs6_checked :
    replaySigns .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts5 bittt_node_rmppppppppStage1SignData6 = some bittt_node_rmppppppppStage1Facts6 := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Signs_checked :
    replaySigns .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts0 bittt_node_rmppppppppStage1.signs = some bittt_node_rmppppppppStage1Facts6 := by
  let chunks := bittt_node_rmppppppppStage1SignData1 ++ (bittt_node_rmppppppppStage1SignData2 ++ (bittt_node_rmppppppppStage1SignData3 ++ (bittt_node_rmppppppppStage1SignData4 ++ (bittt_node_rmppppppppStage1SignData5 ++ (bittt_node_rmppppppppStage1SignData6)))))
  have hSteps : chunks = bittt_node_rmppppppppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts0 steps = some bittt_node_rmppppppppStage1Facts6)
    hSteps (replaySigns_compose bittt_node_rmppppppppStage1Signs1_checked (replaySigns_compose bittt_node_rmppppppppStage1Signs2_checked (replaySigns_compose bittt_node_rmppppppppStage1Signs3_checked (replaySigns_compose bittt_node_rmppppppppStage1Signs4_checked (replaySigns_compose bittt_node_rmppppppppStage1Signs5_checked (bittt_node_rmppppppppStage1Signs6_checked))))))

theorem bittt_node_rmppppppppStage1Seeds0_checked :
    (listSlice bittt_node_rmppppppppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Seeds1_checked :
    (listSlice bittt_node_rmppppppppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Seeds2_checked :
    (listSlice bittt_node_rmppppppppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Seeds3_checked :
    (listSlice bittt_node_rmppppppppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Seeds4_checked :
    (listSlice bittt_node_rmppppppppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Seeds5_checked :
    (listSlice bittt_node_rmppppppppStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Seeds6_checked :
    (listSlice bittt_node_rmppppppppStage1.area.seeds (48,5)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Seeds_checked : bittt_node_rmppppppppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppppppStage1Seeds0_checked, bittt_node_rmppppppppStage1Seeds1_checked, bittt_node_rmppppppppStage1Seeds2_checked, bittt_node_rmppppppppStage1Seeds3_checked, bittt_node_rmppppppppStage1Seeds4_checked, bittt_node_rmppppppppStage1Seeds5_checked, bittt_node_rmppppppppStage1Seeds6_checked]

def bittt_node_rmppppppppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (4961) 6250))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (44429163009) 250000000000))⟩,
    ⟨34, true, ((mkRat (180405362471) 200000000000))⟩,
    ⟨35, true, ((mkRat (211308141883) 500000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (176987) 500000))⟩,
    ⟨38, true, ((mkRat (569245668967) 1000000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (94422265129) 200000000000))⟩,
    ⟨49, true, ((mkRat (2600651947) 12500000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (17539228011) 62500000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (55157534961) 62500000000))⟩,
    ⟨13, false, ((mkRat (123313) 125000))⟩,
    ⟨14, false, ((mkRat (9746536207) 25000000000))⟩,
    ⟨34, false, ((mkRat (60687144277) 62500000000))⟩,
    ⟨35, false, ((mkRat (11695812251) 15625000000))⟩,
    ⟨37, false, ((mkRat (380022032173) 500000000000))⟩,
    ⟨47, false, ((mkRat (20796796291) 25000000000))⟩,
    ⟨48, false, ((mkRat (16368657517) 25000000000))⟩,
    ⟨123, false, ((mkRat (354750302047) 500000000000))⟩,
    ⟨127, false, ((mkRat (93294237677) 100000000000))⟩,
    ⟨128, false, ((mkRat (5490548849) 6250000000))⟩,
    ⟨137, false, ((mkRat (739851) 1000000))⟩,
    ⟨138, false, ((mkRat (404720437183) 500000000000))⟩,
    ⟨347, false, ((mkRat (66647997633) 125000000000))⟩,
    ⟨348, false, ((mkRat (266593408327) 500000000000))⟩,
    ⟨12, true, ((mkRat (90929) 250000))⟩,
    ⟨15, false, ((mkRat (101931) 500000))⟩,
    ⟨48, true, ((mkRat (98513) 250000))⟩,
    ⟨389, false, ((mkRat (347187) 1000000))⟩,
    ⟨135, true, ((mkRat (113047) 1000000))⟩,
    ⟨136, true, ((mkRat (14083) 125000))⟩,
    ⟨49, true, ((mkRat (119841) 500000))⟩,
    ⟨138, true, ((mkRat (188291) 500000))⟩,
    ⟨78, true, ((mkRat (145139) 1000000))⟩,
    ⟨178, true, ((mkRat (119191) 1000000))⟩,
    ⟨78, true, ((mkRat (177393) 1000000))⟩,
    ⟨68, true, ((mkRat (97389) 1000000))⟩,
    ⟨379, true, ((mkRat (145681) 1000000))⟩,
    ⟨56, true, ((mkRat (115261) 1000000))⟩,
    ⟨46, true, ((mkRat (188339) 1000000))⟩,
    ⟨79, true, ((mkRat (236939) 1000000))⟩,
    ⟨389, true, ((mkRat (171607) 1000000))⟩,
    ⟨16, false, ((mkRat (19521) 25000))⟩,
    ⟨16, true, ((mkRat (301261) 1000000))⟩,
    ⟨47, true, ((mkRat (569621) 1000000))⟩,
    ⟨347, true, ((mkRat (331681) 1000000))⟩,
    ⟨348, true, ((mkRat (357607) 1000000))⟩,
    ⟨469, true, ((mkRat (109751) 1000000))⟩,
    ⟨35, false, ((mkRat (373739) 500000))⟩,
    ⟨56, true, ((mkRat (14599) 125000))⟩,
    ⟨578, true, ((mkRat (119379) 1000000))⟩,
    ⟨459, true, ((mkRat (22493) 200000))⟩,
    ⟨16, false, ((mkRat (76639) 100000))⟩,
    ⟨469, true, ((mkRat (113671) 1000000))⟩,
    ⟨678, true, ((mkRat (53391) 500000))⟩,
    ⟨379, true, ((mkRat (16397) 100000))⟩,
    ⟨679, true, ((mkRat (7779) 62500))⟩,
    ⟨49, true, ((mkRat (25669) 100000))⟩,
    ⟨389, false, ((mkRat (66193) 200000))⟩,
    ⟨46, true, ((mkRat (210249) 1000000))⟩,
    ⟨16, true, ((mkRat (37849) 125000))⟩,
    ⟨47, true, ((mkRat (586629) 1000000))⟩,
    ⟨347, true, ((mkRat (34997) 100000))⟩,
    ⟨467, true, ((mkRat (66227) 200000))⟩,
    ⟨56, true, ((mkRat (7649) 62500))⟩,
    ⟨49, true, ((mkRat (259657) 1000000))⟩,
    ⟨178, true, ((mkRat (30943) 250000))⟩,
    ⟨78, true, ((mkRat (23261) 125000))⟩,
    ⟨46, true, ((mkRat (53887) 250000))⟩,
    ⟨79, true, ((mkRat (125417) 500000))⟩,
    ⟨389, true, ((mkRat (179541) 1000000))⟩,
    ⟨16, true, ((mkRat (9637) 31250))⟩,
    ⟨37, true, ((mkRat (105031) 250000))⟩,
    ⟨38, true, ((mkRat (604887) 1000000))⟩,
    ⟨47, true, ((mkRat (603491) 1000000))⟩,
    ⟨348, true, ((mkRat (365541) 1000000))⟩,
    ⟨56, true, ((mkRat (62491) 500000))⟩,
    ⟨578, true, ((mkRat (61273) 500000))⟩,
    ⟨459, true, ((mkRat (115731) 1000000))⟩,
    ⟨469, true, ((mkRat (116563) 1000000))⟩,
    ⟨678, true, ((mkRat (108257) 1000000))⟩,
    ⟨379, true, ((mkRat (43991) 250000))⟩,
    ⟨679, true, ((mkRat (1063) 8000))⟩,
    ⟨49, true, ((mkRat (131299) 500000))⟩,
    ⟨16, true, ((mkRat (155491) 500000))⟩,
    ⟨47, true, ((mkRat (18951) 31250))⟩,
    ⟨347, true, ((mkRat (90491) 250000))⟩,
    ⟨467, true, ((mkRat (171219) 500000))⟩,
    ⟨56, true, ((mkRat (125601) 1000000))⟩,
    ⟨49, true, ((mkRat (263111) 1000000))⟩,
    ⟨178, true, ((mkRat (125007) 1000000))⟩,
    ⟨78, true, ((mkRat (196103) 1000000))⟩,
    ⟨46, true, ((mkRat (27741) 125000))⟩,
    ⟨79, true, ((mkRat (254673) 1000000))⟩,
    ⟨389, true, ((mkRat (188277) 1000000))⟩,
    ⟨16, true, ((mkRat (311601) 1000000))⟩,
    ⟨37, true, ((mkRat (216059) 500000))⟩,
    ⟨38, true, ((mkRat (612821) 1000000))⟩,
    ⟨47, true, ((mkRat (19087) 31250))⟩,
    ⟨348, true, ((mkRat (374277) 1000000))⟩,
    ⟨56, true, ((mkRat (127271) 1000000))⟩,
    ⟨578, true, ((mkRat (125229) 1000000))⟩,
    ⟨459, true, ((mkRat (116501) 1000000))⟩,
    ⟨469, true, ((mkRat (3659) 31250))⟩,
    ⟨678, true, ((mkRat (109837) 1000000))⟩,
    ⟨379, true, ((mkRat (179371) 1000000))⟩,
    ⟨679, true, ((mkRat (33799) 250000))⟩,
    ⟨49, true, ((mkRat (26387) 100000))⟩,
    ⟨16, true, ((mkRat (313271) 1000000))⟩,
    ⟨47, true, ((mkRat (611543) 1000000))⟩,
    ⟨347, true, ((mkRat (365371) 1000000))⟩,
    ⟨467, true, ((mkRat (86321) 250000))⟩,
    ⟨56, true, ((mkRat (127669) 1000000))⟩,
    ⟨49, true, ((mkRat (132001) 500000))⟩,
    ⟨178, true, ((mkRat (12643) 100000))⟩,
    ⟨78, true, ((mkRat (198333) 1000000))⟩,
    ⟨46, true, ((mkRat (223547) 1000000))⟩,
    ⟨79, true, ((mkRat (255657) 1000000))⟩,
    ⟨389, true, ((mkRat (189999) 1000000))⟩,
    ⟨16, true, ((mkRat (313669) 1000000))⟩,
    ⟨37, true, ((mkRat (17421) 40000))⟩,
    ⟨38, true, ((mkRat (621557) 1000000))⟩,
    ⟨47, true, ((mkRat (612659) 1000000))⟩,
    ⟨348, true, ((mkRat (375999) 1000000))⟩,
    ⟨56, true, ((mkRat (2563) 20000))⟩,
    ⟨578, true, ((mkRat (126101) 1000000))⟩,
    ⟨459, true, ((mkRat (116673) 1000000))⟩,
    ⟨469, true, ((mkRat (117221) 1000000))⟩,
    ⟨678, true, ((mkRat (110223) 1000000))⟩,
    ⟨379, true, ((mkRat (180339) 1000000))⟩,
    ⟨679, true, ((mkRat (67889) 500000))⟩,
    ⟨49, true, ((mkRat (264197) 1000000))⟩,
    ⟨16, true, ((mkRat (6283) 20000))⟩,
    ⟨47, true, ((mkRat (306427) 500000))⟩,
    ⟨347, true, ((mkRat (366339) 1000000))⟩,
    ⟨467, true, ((mkRat (345999) 1000000))⟩,
    ⟨56, true, ((mkRat (25653) 200000))⟩,
    ⟨49, true, ((mkRat (264231) 1000000))⟩,
    ⟨178, true, ((mkRat (63373) 500000))⟩,
    ⟨78, true, ((mkRat (50197) 250000))⟩,
    ⟨46, true, ((mkRat (223957) 1000000))⟩,
    ⟨79, true, ((mkRat (128127) 500000))⟩,
    ⟨389, true, ((mkRat (23811) 125000))⟩,
    ⟨16, true, ((mkRat (62853) 200000))⟩,
    ⟨37, true, ((mkRat (436493) 1000000))⟩,
    ⟨38, true, ((mkRat (623279) 1000000))⟩,
    ⟨47, true, ((mkRat (122697) 200000))⟩,
    ⟨348, true, ((mkRat (47061) 125000))⟩,
    ⟨56, true, ((mkRat (12839) 100000))⟩,
    ⟨578, true, ((mkRat (63381) 500000))⟩,
    ⟨459, true, ((mkRat (116717) 1000000))⟩,
    ⟨469, true, ((mkRat (23451) 200000))⟩,
    ⟨678, true, ((mkRat (110611) 1000000))⟩,
    ⟨379, true, ((mkRat (90307) 500000))⟩,
    ⟨679, true, ((mkRat (136043) 1000000))⟩,
    ⟨49, true, ((mkRat (264341) 1000000))⟩,
    ⟨16, true, ((mkRat (31439) 100000))⟩,
    ⟨47, true, ((mkRat (122719) 200000))⟩,
    ⟨347, true, ((mkRat (183307) 500000))⟩,
    ⟨467, true, ((mkRat (173149) 500000))⟩,
    ⟨56, true, ((mkRat (6421) 50000))⟩,
    ⟨49, true, ((mkRat (6609) 25000))⟩,
    ⟨178, true, ((mkRat (25419) 200000))⟩,
    ⟨78, true, ((mkRat (201271) 1000000))⟩,
    ⟨46, true, ((mkRat (224147) 1000000))⟩,
    ⟨79, true, ((mkRat (128193) 500000))⟩,
    ⟨389, true, ((mkRat (190627) 1000000))⟩,
    ⟨16, true, ((mkRat (15721) 50000))⟩,
    ⟨37, true, ((mkRat (13649) 31250))⟩,
    ⟨38, true, ((mkRat (77971) 125000))⟩,
    ⟨47, true, ((mkRat (306873) 500000))⟩,
    ⟨348, true, ((mkRat (376627) 1000000))⟩,
    ⟨56, true, ((mkRat (128473) 1000000))⟩,
    ⟨578, true, ((mkRat (1587) 12500))⟩,
    ⟨459, true, ((mkRat (116737) 1000000))⟩,
    ⟨469, true, ((mkRat (117273) 1000000))⟩,
    ⟨678, true, ((mkRat (13837) 125000))⟩,
    ⟨379, true, ((mkRat (45173) 250000))⟩,
    ⟨679, true, ((mkRat (136123) 1000000))⟩,
    ⟨49, true, ((mkRat (132193) 500000))⟩,
    ⟨16, true, ((mkRat (314473) 1000000))⟩,
    ⟨47, true, ((mkRat (153443) 250000))⟩,
    ⟨347, true, ((mkRat (91673) 250000))⟩,
    ⟨467, true, ((mkRat (86599) 250000))⟩,
    ⟨56, true, ((mkRat (25697) 200000))⟩,
    ⟨49, true, ((mkRat (264391) 1000000))⟩,
    ⟨178, true, ((mkRat (31791) 250000))⟩,
    ⟨78, true, ((mkRat (201409) 1000000))⟩,
    ⟨46, true, ((mkRat (224203) 1000000))⟩,
    ⟨79, true, ((mkRat (256423) 1000000))⟩,
    ⟨389, true, ((mkRat (95333) 500000))⟩,
    ⟨16, true, ((mkRat (62897) 200000))⟩,
    ⟨37, true, ((mkRat (218423) 500000))⟩,
    ⟨38, true, ((mkRat (623907) 1000000))⟩,
    ⟨47, true, ((mkRat (306907) 500000))⟩,
    ⟨348, true, ((mkRat (188333) 500000))⟩,
    ⟨56, true, ((mkRat (64251) 500000))⟩,
    ⟨578, true, ((mkRat (12701) 100000))⟩,
    ⟨459, true, ((mkRat (116743) 1000000))⟩,
    ⟨469, true, ((mkRat (58639) 500000))⟩,
    ⟨678, true, ((mkRat (110719) 1000000))⟩,
    ⟨379, true, ((mkRat (90357) 500000))⟩,
    ⟨679, true, ((mkRat (136147) 1000000))⟩,
    ⟨49, true, ((mkRat (132199) 500000))⟩,
    ⟨16, true, ((mkRat (157251) 500000))⟩,
    ⟨47, true, ((mkRat (613821) 1000000))⟩,
    ⟨347, true, ((mkRat (183357) 500000))⟩,
    ⟨467, true, ((mkRat (13857) 40000))⟩,
    ⟨56, true, ((mkRat (64253) 500000))⟩,
    ⟨134, true, ((mkRat (72157) 250000))⟩,
    ⟨49, true, ((mkRat (661) 2500))⟩,
    ⟨178, true, ((mkRat (127183) 1000000))⟩,
    ⟨78, true, ((mkRat (25181) 125000))⟩,
    ⟨46, true, ((mkRat (224219) 1000000))⟩,
    ⟨79, true, ((mkRat (128217) 500000))⟩,
    ⟨389, true, ((mkRat (190677) 1000000))⟩,
    ⟨16, true, ((mkRat (157253) 500000))⟩,
    ⟨37, true, ((mkRat (109217) 250000))⟩,
    ⟨47, true, ((mkRat (306917) 500000))⟩,
    ⟨348, true, ((mkRat (376677) 1000000))⟩,
    ⟨56, true, ((mkRat (12851) 100000))⟩,
    ⟨578, true, ((mkRat (7939) 62500))⟩,
    ⟨459, true, ((mkRat (23349) 200000))⟩,
    ⟨469, true, ((mkRat (117279) 1000000))⟩,
    ⟨678, true, ((mkRat (55363) 500000))⟩,
    ⟨379, true, ((mkRat (180721) 1000000))⟩,
    ⟨679, true, ((mkRat (68077) 500000))⟩,
    ⟨49, true, ((mkRat (132201) 500000))⟩,
    ⟨16, true, ((mkRat (31451) 100000))⟩,
    ⟨47, true, ((mkRat (153459) 250000))⟩,
    ⟨347, true, ((mkRat (366721) 1000000))⟩,
    ⟨467, true, ((mkRat (346433) 1000000))⟩,
    ⟨56, true, ((mkRat (128511) 1000000))⟩,
    ⟨137, true, ((mkRat (214821) 500000))⟩,
    ⟨134, true, ((mkRat (36079) 125000))⟩,
    ⟨46, true, ((mkRat (7007) 31250))⟩,
    ⟨389, true, ((mkRat (190681) 1000000))⟩,
    ⟨16, true, ((mkRat (314511) 1000000))⟩,
    ⟨37, true, ((mkRat (699) 1600))⟩,
    ⟨38, true, ((mkRat (623957) 1000000))⟩,
    ⟨56, true, ((mkRat (128513) 1000000))⟩,
    ⟨357, true, ((mkRat (79693) 200000))⟩,
    ⟨367, true, ((mkRat (103931) 1000000))⟩,
    ⟨689, true, ((mkRat (13119) 125000))⟩,
    ⟨379, true, ((mkRat (180723) 1000000))⟩,
    ⟨16, true, ((mkRat (314513) 1000000))⟩,
    ⟨347, true, ((mkRat (366723) 1000000))⟩,
    ⟨468, true, ((mkRat (315231) 1000000))⟩,
    ⟨137, true, ((mkRat (26853) 62500))⟩,
    ⟨78, true, ((mkRat (100731) 500000))⟩,
    ⟨79, true, ((mkRat (128219) 500000))⟩,
    ⟨389, true, ((mkRat (95341) 500000))⟩,
    ⟨37, true, ((mkRat (436877) 1000000))⟩,
    ⟨348, true, ((mkRat (188341) 500000))⟩,
    ⟨357, true, ((mkRat (99617) 250000))⟩,
    ⟨367, true, ((mkRat (25983) 250000))⟩]
theorem bittt_node_rmppppppppStage1Records_eq : bittt_node_rmppppppppStage1Records = bittt_node_rmppppppppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmppppppppStage1Area0_checked :
    bittt_node_rmppppppppStage1.area.checkSlice .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 bittt_node_rmppppppppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Area1_checked :
    bittt_node_rmppppppppStage1.area.checkSlice .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 bittt_node_rmppppppppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Area2_checked :
    bittt_node_rmppppppppStage1.area.checkSlice .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 bittt_node_rmppppppppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Area3_checked :
    bittt_node_rmppppppppStage1.area.checkSlice .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 bittt_node_rmppppppppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Area4_checked :
    bittt_node_rmppppppppStage1.area.checkSlice .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 bittt_node_rmppppppppStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Area5_checked :
    bittt_node_rmppppppppStage1.area.checkSlice .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 bittt_node_rmppppppppStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Area6_checked :
    bittt_node_rmppppppppStage1.area.checkSlice .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 bittt_node_rmppppppppStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Area7_checked :
    bittt_node_rmppppppppStage1.area.checkSlice .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 bittt_node_rmppppppppStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Area8_checked :
    bittt_node_rmppppppppStage1.area.checkSlice .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 bittt_node_rmppppppppStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Area9_checked :
    bittt_node_rmppppppppStage1.area.checkSlice .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 bittt_node_rmppppppppStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Area10_checked :
    bittt_node_rmppppppppStage1.area.checkSlice .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 bittt_node_rmppppppppStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Area11_checked :
    bittt_node_rmppppppppStage1.area.checkSlice .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 bittt_node_rmppppppppStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Area12_checked :
    bittt_node_rmppppppppStage1.area.checkSlice .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 bittt_node_rmppppppppStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Area13_checked :
    bittt_node_rmppppppppStage1.area.checkSlice .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 bittt_node_rmppppppppStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Area14_checked :
    bittt_node_rmppppppppStage1.area.checkSlice .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 bittt_node_rmppppppppStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Area15_checked :
    bittt_node_rmppppppppStage1.area.checkSlice .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 bittt_node_rmppppppppStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Area16_checked :
    bittt_node_rmppppppppStage1.area.checkSlice .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 bittt_node_rmppppppppStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Area17_checked :
    bittt_node_rmppppppppStage1.area.checkSlice .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 bittt_node_rmppppppppStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Area18_checked :
    bittt_node_rmppppppppStage1.area.checkSlice .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 bittt_node_rmppppppppStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Area19_checked :
    bittt_node_rmppppppppStage1.area.checkSlice .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 bittt_node_rmppppppppStage1Records (228,3) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Area_checked :
    bittt_node_rmppppppppStage1.area.check .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmppppppppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 3)] bittt_node_rmppppppppStage1Records_eq (by decide +kernel) bittt_node_rmppppppppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppppppStage1Area0_checked, bittt_node_rmppppppppStage1Area1_checked, bittt_node_rmppppppppStage1Area2_checked, bittt_node_rmppppppppStage1Area3_checked, bittt_node_rmppppppppStage1Area4_checked, bittt_node_rmppppppppStage1Area5_checked, bittt_node_rmppppppppStage1Area6_checked, bittt_node_rmppppppppStage1Area7_checked, bittt_node_rmppppppppStage1Area8_checked, bittt_node_rmppppppppStage1Area9_checked, bittt_node_rmppppppppStage1Area10_checked, bittt_node_rmppppppppStage1Area11_checked, bittt_node_rmppppppppStage1Area12_checked, bittt_node_rmppppppppStage1Area13_checked, bittt_node_rmppppppppStage1Area14_checked, bittt_node_rmppppppppStage1Area15_checked, bittt_node_rmppppppppStage1Area16_checked, bittt_node_rmppppppppStage1Area17_checked, bittt_node_rmppppppppStage1Area18_checked, bittt_node_rmppppppppStage1Area19_checked]

theorem bittt_node_rmppppppppStage1Factors0_checked :
    (listSlice bittt_node_rmppppppppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 bittt_node_rmppppppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Factors1_checked :
    (listSlice bittt_node_rmppppppppStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 bittt_node_rmppppppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Factors2_checked :
    (listSlice bittt_node_rmppppppppStage1.coordinate.factors (16,7)).all (CoordinateFactor.check .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 bittt_node_rmppppppppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Factors_checked : bittt_node_rmppppppppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 bittt_node_rmppppppppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppppppStage1Factors0_checked, bittt_node_rmppppppppStage1Factors1_checked, bittt_node_rmppppppppStage1Factors2_checked]

def bittt_node_rmppppppppStage1CutData1 : List Cut := (bittt_node_rmppppppppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmppppppppStage1CutBox1 : Box := [((mkRat (31751) 40000), (mkRat (123313) 125000)), ((mkRat (187567) 500000), (mkRat (447297) 500000)), ((mkRat (103957) 1000000), (mkRat (247911) 1000000)), ((mkRat (4419) 15625), (mkRat (79039) 200000)), ((mkRat (1473) 15625), (mkRat (103347) 500000)), ((mkRat (236929) 500000), (mkRat (758321) 1000000)), ((mkRat (157673) 500000), (mkRat (876151) 1000000)), ((mkRat (7859) 62500), (mkRat (118331) 250000)), ((mkRat (805533) 1000000), 1), ((mkRat (120377) 200000), (mkRat (843689) 1000000)), ((mkRat (351747) 500000), (mkRat (874303) 1000000)), ((mkRat (157199) 200000), 1), ((mkRat (265351) 500000), (mkRat (366871) 500000)), ((mkRat (583469) 1000000), (mkRat (51027) 62500))]
theorem bittt_node_rmppppppppStage1Cut1_checked : fastRefineBox (bittt_node_rmppppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1CutData1 = some bittt_node_rmppppppppStage1CutBox1 := by
  decide +kernel

def bittt_node_rmppppppppStage1CutData2 : List Cut := (bittt_node_rmppppppppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmppppppppStage1CutBox2 : Box := [((mkRat (31751) 40000), (mkRat (123313) 125000)), ((mkRat (187567) 500000), (mkRat (447297) 500000)), ((mkRat (103957) 1000000), (mkRat (247911) 1000000)), ((mkRat (4419) 15625), (mkRat (79039) 200000)), ((mkRat (1473) 15625), (mkRat (103347) 500000)), ((mkRat (236929) 500000), (mkRat (758321) 1000000)), ((mkRat (157673) 500000), (mkRat (876151) 1000000)), ((mkRat (7859) 62500), (mkRat (118331) 250000)), ((mkRat (163439) 200000), 1), ((mkRat (307647) 500000), (mkRat (843689) 1000000)), ((mkRat (351747) 500000), (mkRat (874279) 1000000)), ((mkRat (157251) 200000), 1), ((mkRat (265351) 500000), (mkRat (366871) 500000)), ((mkRat (583469) 1000000), (mkRat (51027) 62500))]
theorem bittt_node_rmppppppppStage1Cut2_checked : fastRefineBox (bittt_node_rmppppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage1CutBox1 bittt_node_rmppppppppStage1CutData2 = some bittt_node_rmppppppppStage1CutBox2 := by
  decide +kernel

def bittt_node_rmppppppppStage1CutData3 : List Cut := (bittt_node_rmppppppppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmppppppppStage1CutBox3 : Box := [((mkRat (31751) 40000), (mkRat (491099) 500000)), ((mkRat (187567) 500000), (mkRat (893101) 1000000)), ((mkRat (103957) 1000000), (mkRat (247911) 1000000)), ((mkRat (4419) 15625), (mkRat (79039) 200000)), ((mkRat (18937) 200000), (mkRat (103347) 500000)), ((mkRat (236929) 500000), (mkRat (378091) 500000)), ((mkRat (157673) 500000), (mkRat (876151) 1000000)), ((mkRat (7859) 62500), (mkRat (118331) 250000)), ((mkRat (163439) 200000), 1), ((mkRat (307647) 500000), (mkRat (842763) 1000000)), ((mkRat (351747) 500000), (mkRat (874279) 1000000)), ((mkRat (157251) 200000), 1), ((mkRat (265351) 500000), (mkRat (366871) 500000)), ((mkRat (583469) 1000000), (mkRat (51027) 62500))]
theorem bittt_node_rmppppppppStage1Cut3_checked : fastRefineBox (bittt_node_rmppppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage1CutBox2 bittt_node_rmppppppppStage1CutData3 = some bittt_node_rmppppppppStage1CutBox3 := by
  decide +kernel

def bittt_node_rmppppppppStage1CutData4 : List Cut := (bittt_node_rmppppppppStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmppppppppStage1CutBox4 : Box := [((mkRat (31751) 40000), (mkRat (491099) 500000)), ((mkRat (187567) 500000), (mkRat (893101) 1000000)), ((mkRat (103957) 1000000), (mkRat (247911) 1000000)), ((mkRat (4419) 15625), (mkRat (79039) 200000)), ((mkRat (18937) 200000), (mkRat (103347) 500000)), ((mkRat (236929) 500000), (mkRat (378091) 500000)), ((mkRat (320213) 1000000), (mkRat (34513) 40000)), ((mkRat (7859) 62500), (mkRat (58379) 125000)), ((mkRat (163439) 200000), 1), ((mkRat (307647) 500000), (mkRat (842763) 1000000)), ((mkRat (351747) 500000), (mkRat (874279) 1000000)), ((mkRat (158671) 200000), 1), ((mkRat (533531) 1000000), (mkRat (366871) 500000)), ((mkRat (583469) 1000000), (mkRat (51027) 62500))]
theorem bittt_node_rmppppppppStage1Cut4_checked : fastRefineBox (bittt_node_rmppppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage1CutBox3 bittt_node_rmppppppppStage1CutData4 = some bittt_node_rmppppppppStage1CutBox4 := by
  decide +kernel

def bittt_node_rmppppppppStage1CutData5 : List Cut := (bittt_node_rmppppppppStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmppppppppStage1CutBox5 : Box := [((mkRat (31751) 40000), (mkRat (491099) 500000)), ((mkRat (187567) 500000), (mkRat (893101) 1000000)), ((mkRat (103957) 1000000), (mkRat (247911) 1000000)), ((mkRat (4419) 15625), (mkRat (79039) 200000)), ((mkRat (18937) 200000), (mkRat (2573) 12500)), ((mkRat (474917) 1000000), (mkRat (378091) 500000)), ((mkRat (320213) 1000000), (mkRat (34513) 40000)), ((mkRat (7893) 62500), (mkRat (58379) 125000)), ((mkRat (163439) 200000), 1), ((mkRat (307647) 500000), (mkRat (842763) 1000000)), ((mkRat (351747) 500000), (mkRat (874279) 1000000)), ((mkRat (158671) 200000), 1), ((mkRat (533531) 1000000), (mkRat (719917) 1000000)), ((mkRat (583469) 1000000), (mkRat (815359) 1000000))]
theorem bittt_node_rmppppppppStage1Cut5_checked : fastRefineBox (bittt_node_rmppppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage1CutBox4 bittt_node_rmppppppppStage1CutData5 = some bittt_node_rmppppppppStage1CutBox5 := by
  decide +kernel

def bittt_node_rmppppppppStage1CutData6 : List Cut := (bittt_node_rmppppppppStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmppppppppStage1CutBox6 : Box := [((mkRat (31751) 40000), (mkRat (491099) 500000)), ((mkRat (19037) 50000), (mkRat (893101) 1000000)), ((mkRat (103957) 1000000), (mkRat (244261) 1000000)), ((mkRat (4419) 15625), (mkRat (197557) 500000)), ((mkRat (18937) 200000), (mkRat (2573) 12500)), ((mkRat (474917) 1000000), (mkRat (378091) 500000)), ((mkRat (320213) 1000000), (mkRat (34513) 40000)), ((mkRat (7893) 62500), (mkRat (58379) 125000)), ((mkRat (163439) 200000), 1), ((mkRat (307647) 500000), (mkRat (842763) 1000000)), ((mkRat (351747) 500000), (mkRat (874279) 1000000)), ((mkRat (158671) 200000), 1), ((mkRat (533531) 1000000), (mkRat (719917) 1000000)), ((mkRat (14763) 25000), (mkRat (815359) 1000000))]
theorem bittt_node_rmppppppppStage1Cut6_checked : fastRefineBox (bittt_node_rmppppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage1CutBox5 bittt_node_rmppppppppStage1CutData6 = some bittt_node_rmppppppppStage1CutBox6 := by
  decide +kernel

def bittt_node_rmppppppppStage1CutData7 : List Cut := (bittt_node_rmppppppppStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmppppppppStage1CutBox7 : Box := [((mkRat (198449) 250000), (mkRat (491099) 500000)), ((mkRat (19037) 50000), (mkRat (893101) 1000000)), ((mkRat (104131) 1000000), (mkRat (244261) 1000000)), ((mkRat (35507) 125000), (mkRat (197557) 500000)), ((mkRat (18937) 200000), (mkRat (2573) 12500)), ((mkRat (474917) 1000000), (mkRat (378091) 500000)), ((mkRat (320213) 1000000), (mkRat (34513) 40000)), ((mkRat (7893) 62500), (mkRat (58379) 125000)), ((mkRat (820477) 1000000), 1), ((mkRat (307647) 500000), (mkRat (842763) 1000000)), ((mkRat (353289) 500000), (mkRat (874279) 1000000)), ((mkRat (158671) 200000), 1), ((mkRat (533531) 1000000), (mkRat (719917) 1000000)), ((mkRat (14763) 25000), (mkRat (815359) 1000000))]
theorem bittt_node_rmppppppppStage1Cut7_checked : fastRefineBox (bittt_node_rmppppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage1CutBox6 bittt_node_rmppppppppStage1CutData7 = some bittt_node_rmppppppppStage1CutBox7 := by
  decide +kernel

def bittt_node_rmppppppppStage1CutData8 : List Cut := (bittt_node_rmppppppppStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmppppppppStage1CutBox8 : Box := [((mkRat (198449) 250000), (mkRat (976301) 1000000)), ((mkRat (19037) 50000), (mkRat (893101) 1000000)), ((mkRat (104131) 1000000), (mkRat (244261) 1000000)), ((mkRat (35507) 125000), (mkRat (197557) 500000)), ((mkRat (95257) 1000000), (mkRat (2573) 12500)), ((mkRat (474917) 1000000), (mkRat (378091) 500000)), ((mkRat (320213) 1000000), (mkRat (34513) 40000)), ((mkRat (7893) 62500), (mkRat (58379) 125000)), ((mkRat (820477) 1000000), 1), ((mkRat (308177) 500000), (mkRat (842383) 1000000)), ((mkRat (353289) 500000), (mkRat (218523) 250000)), ((mkRat (158671) 200000), 1), ((mkRat (533531) 1000000), (mkRat (719917) 1000000)), ((mkRat (14763) 25000), (mkRat (815359) 1000000))]
theorem bittt_node_rmppppppppStage1Cut8_checked : fastRefineBox (bittt_node_rmppppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage1CutBox7 bittt_node_rmppppppppStage1CutData8 = some bittt_node_rmppppppppStage1CutBox8 := by
  decide +kernel

def bittt_node_rmppppppppStage1CutData9 : List Cut := (bittt_node_rmppppppppStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmppppppppStage1CutBox9 : Box := [((mkRat (198449) 250000), (mkRat (976301) 1000000)), ((mkRat (19037) 50000), (mkRat (886689) 1000000)), ((mkRat (104131) 1000000), (mkRat (244261) 1000000)), ((mkRat (35507) 125000), (mkRat (197557) 500000)), ((mkRat (95257) 1000000), (mkRat (2573) 12500)), ((mkRat (474917) 1000000), (mkRat (753273) 1000000)), ((mkRat (322147) 1000000), (mkRat (430823) 500000)), ((mkRat (7893) 62500), (mkRat (465743) 1000000)), ((mkRat (820477) 1000000), 1), ((mkRat (308177) 500000), (mkRat (842383) 1000000)), ((mkRat (353289) 500000), (mkRat (218523) 250000)), ((mkRat (158671) 200000), 1), ((mkRat (533531) 1000000), (mkRat (719917) 1000000)), ((mkRat (14763) 25000), (mkRat (815359) 1000000))]
theorem bittt_node_rmppppppppStage1Cut9_checked : fastRefineBox (bittt_node_rmppppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage1CutBox8 bittt_node_rmppppppppStage1CutData9 = some bittt_node_rmppppppppStage1CutBox9 := by
  decide +kernel

def bittt_node_rmppppppppStage1CutData10 : List Cut := (bittt_node_rmppppppppStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmppppppppStage1CutBox10 : Box := [((mkRat (198449) 250000), (mkRat (976301) 1000000)), ((mkRat (19037) 50000), (mkRat (886689) 1000000)), ((mkRat (104131) 1000000), (mkRat (244261) 1000000)), ((mkRat (35507) 125000), (mkRat (197557) 500000)), ((mkRat (95257) 1000000), (mkRat (2573) 12500)), ((mkRat (474917) 1000000), (mkRat (753273) 1000000)), ((mkRat (322147) 1000000), (mkRat (430823) 500000)), ((mkRat (25309) 200000), (mkRat (465743) 1000000)), ((mkRat (820477) 1000000), 1), ((mkRat (308177) 500000), (mkRat (842383) 1000000)), ((mkRat (353289) 500000), (mkRat (218523) 250000)), ((mkRat (799473) 1000000), 1), ((mkRat (535423) 1000000), (mkRat (179699) 250000)), ((mkRat (14763) 25000), (mkRat (814763) 1000000))]
theorem bittt_node_rmppppppppStage1Cut10_checked : fastRefineBox (bittt_node_rmppppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage1CutBox9 bittt_node_rmppppppppStage1CutData10 = some bittt_node_rmppppppppStage1CutBox10 := by
  decide +kernel

def bittt_node_rmppppppppStage1CutData11 : List Cut := (bittt_node_rmppppppppStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmppppppppStage1CutBox11 : Box := [((mkRat (198449) 250000), (mkRat (976301) 1000000)), ((mkRat (19037) 50000), (mkRat (886689) 1000000)), ((mkRat (104131) 1000000), (mkRat (30369) 125000)), ((mkRat (35507) 125000), (mkRat (394997) 1000000)), ((mkRat (95257) 1000000), (mkRat (204629) 1000000)), ((mkRat (238231) 500000), (mkRat (753273) 1000000)), ((mkRat (322147) 1000000), (mkRat (430823) 500000)), ((mkRat (25309) 200000), (mkRat (465743) 1000000)), ((mkRat (820477) 1000000), 1), ((mkRat (308177) 500000), (mkRat (842383) 1000000)), ((mkRat (353289) 500000), (mkRat (218523) 250000)), ((mkRat (799473) 1000000), 1), ((mkRat (535423) 1000000), (mkRat (179699) 250000)), ((mkRat (596111) 1000000), (mkRat (814763) 1000000))]
theorem bittt_node_rmppppppppStage1Cut11_checked : fastRefineBox (bittt_node_rmppppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage1CutBox10 bittt_node_rmppppppppStage1CutData11 = some bittt_node_rmppppppppStage1CutBox11 := by
  decide +kernel

def bittt_node_rmppppppppStage1CutData12 : List Cut := (bittt_node_rmppppppppStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmppppppppStage1CutBox12 : Box := [((mkRat (396983) 500000), (mkRat (976301) 1000000)), ((mkRat (382791) 1000000), (mkRat (886689) 1000000)), ((mkRat (26221) 250000), (mkRat (30369) 125000)), ((mkRat (71443) 250000), (mkRat (394997) 1000000)), ((mkRat (95257) 1000000), (mkRat (204629) 1000000)), ((mkRat (238231) 500000), (mkRat (753273) 1000000)), ((mkRat (322147) 1000000), (mkRat (430823) 500000)), ((mkRat (25309) 200000), (mkRat (465743) 1000000)), ((mkRat (820477) 1000000), 1), ((mkRat (308177) 500000), (mkRat (842383) 1000000)), ((mkRat (355423) 500000), (mkRat (218523) 250000)), ((mkRat (799473) 1000000), 1), ((mkRat (535423) 1000000), (mkRat (179699) 250000)), ((mkRat (596111) 1000000), (mkRat (814763) 1000000))]
theorem bittt_node_rmppppppppStage1Cut12_checked : fastRefineBox (bittt_node_rmppppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage1CutBox11 bittt_node_rmppppppppStage1CutData12 = some bittt_node_rmppppppppStage1CutBox12 := by
  decide +kernel

def bittt_node_rmppppppppStage1CutData13 : List Cut := (bittt_node_rmppppppppStage1.coordinate.updates.drop 60).take 5
def bittt_node_rmppppppppStage1CutBox13 : Box := [((mkRat (396983) 500000), (mkRat (607) 625)), ((mkRat (382791) 1000000), (mkRat (886689) 1000000)), ((mkRat (26221) 250000), (mkRat (30369) 125000)), ((mkRat (71443) 250000), (mkRat (394997) 1000000)), ((mkRat (95257) 1000000), (mkRat (204629) 1000000)), ((mkRat (238231) 500000), (mkRat (753273) 1000000)), ((mkRat (322147) 1000000), (mkRat (430823) 500000)), ((mkRat (25309) 200000), (mkRat (465743) 1000000)), ((mkRat (413437) 500000), 1), ((mkRat (618337) 1000000), (mkRat (841871) 1000000)), ((mkRat (355423) 500000), (mkRat (873899) 1000000)), ((mkRat (799473) 1000000), 1), ((mkRat (535423) 1000000), (mkRat (179699) 250000)), ((mkRat (596111) 1000000), (mkRat (814763) 1000000))]
theorem bittt_node_rmppppppppStage1Cut13_checked : fastRefineBox (bittt_node_rmppppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage1CutBox12 bittt_node_rmppppppppStage1CutData13 = some bittt_node_rmppppppppStage1CutBox13 := by
  decide +kernel

def bittt_node_rmppppppppStage1CutData14 : List Cut := (bittt_node_rmppppppppStage1.coordinate.updates.drop 65).take 5
def bittt_node_rmppppppppStage1CutBox14 : Box := [((mkRat (396983) 500000), (mkRat (607) 625)), ((mkRat (382791) 1000000), (mkRat (35351) 40000)), ((mkRat (26221) 250000), (mkRat (30369) 125000)), ((mkRat (71443) 250000), (mkRat (394997) 1000000)), ((mkRat (95757) 1000000), (mkRat (204629) 1000000)), ((mkRat (238231) 500000), (mkRat (187669) 250000)), ((mkRat (322147) 1000000), (mkRat (860117) 1000000)), ((mkRat (25309) 200000), (mkRat (464009) 1000000)), ((mkRat (413437) 500000), 1), ((mkRat (618337) 1000000), (mkRat (841871) 1000000)), ((mkRat (355423) 500000), (mkRat (873899) 1000000)), ((mkRat (799473) 1000000), 1), ((mkRat (535423) 1000000), (mkRat (179699) 250000)), ((mkRat (596111) 1000000), (mkRat (814763) 1000000))]
theorem bittt_node_rmppppppppStage1Cut14_checked : fastRefineBox (bittt_node_rmppppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage1CutBox13 bittt_node_rmppppppppStage1CutData14 = some bittt_node_rmppppppppStage1CutBox14 := by
  decide +kernel

def bittt_node_rmppppppppStage1CutData15 : List Cut := (bittt_node_rmppppppppStage1.coordinate.updates.drop 70).take 5
def bittt_node_rmppppppppStage1CutBox15 : Box := [((mkRat (396983) 500000), (mkRat (607) 625)), ((mkRat (382791) 1000000), (mkRat (35351) 40000)), ((mkRat (26221) 250000), (mkRat (30369) 125000)), ((mkRat (71443) 250000), (mkRat (394997) 1000000)), ((mkRat (95757) 1000000), (mkRat (204629) 1000000)), ((mkRat (238231) 500000), (mkRat (187669) 250000)), ((mkRat (323839) 1000000), (mkRat (860117) 1000000)), ((mkRat (25309) 200000), (mkRat (464009) 1000000)), ((mkRat (413437) 500000), 1), ((mkRat (618337) 1000000), (mkRat (841871) 1000000)), ((mkRat (355423) 500000), (mkRat (873899) 1000000)), ((mkRat (160937) 200000), 1), ((mkRat (8398) 15625), (mkRat (717773) 1000000)), ((mkRat (596111) 1000000), (mkRat (50879) 62500))]
theorem bittt_node_rmppppppppStage1Cut15_checked : fastRefineBox (bittt_node_rmppppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage1CutBox14 bittt_node_rmppppppppStage1CutData15 = some bittt_node_rmppppppppStage1CutBox15 := by
  decide +kernel

def bittt_node_rmppppppppStage1CutData16 : List Cut := (bittt_node_rmppppppppStage1.coordinate.updates.drop 75).take 5
def bittt_node_rmppppppppStage1CutBox16 : Box := [((mkRat (396983) 500000), (mkRat (607) 625)), ((mkRat (382791) 1000000), (mkRat (35351) 40000)), ((mkRat (26221) 250000), (mkRat (120567) 500000)), ((mkRat (71443) 250000), (mkRat (394997) 1000000)), ((mkRat (95757) 1000000), (mkRat (40703) 200000)), ((mkRat (477869) 1000000), (mkRat (187669) 250000)), ((mkRat (323839) 1000000), (mkRat (860117) 1000000)), ((mkRat (25393) 200000), (mkRat (464009) 1000000)), ((mkRat (413437) 500000), 1), ((mkRat (618337) 1000000), (mkRat (841871) 1000000)), ((mkRat (355423) 500000), (mkRat (873899) 1000000)), ((mkRat (160937) 200000), 1), ((mkRat (8398) 15625), (mkRat (717773) 1000000)), ((mkRat (601323) 1000000), (mkRat (50879) 62500))]
theorem bittt_node_rmppppppppStage1Cut16_checked : fastRefineBox (bittt_node_rmppppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage1CutBox15 bittt_node_rmppppppppStage1CutData16 = some bittt_node_rmppppppppStage1CutBox16 := by
  decide +kernel

def bittt_node_rmppppppppStage1CutData17 : List Cut := (bittt_node_rmppppppppStage1.coordinate.updates.drop 80).take 1
def bittt_node_rmppppppppStage1CutBox17 : Box := [((mkRat (396983) 500000), (mkRat (607) 625)), ((mkRat (382791) 1000000), (mkRat (35351) 40000)), ((mkRat (26221) 250000), (mkRat (120567) 500000)), ((mkRat (71443) 250000), (mkRat (49311) 125000)), ((mkRat (95757) 1000000), (mkRat (40703) 200000)), ((mkRat (477869) 1000000), (mkRat (187669) 250000)), ((mkRat (323839) 1000000), (mkRat (860117) 1000000)), ((mkRat (25393) 200000), (mkRat (464009) 1000000)), ((mkRat (413437) 500000), 1), ((mkRat (618337) 1000000), (mkRat (841871) 1000000)), ((mkRat (355423) 500000), (mkRat (873899) 1000000)), ((mkRat (160937) 200000), 1), ((mkRat (8398) 15625), (mkRat (717773) 1000000)), ((mkRat (601323) 1000000), (mkRat (50879) 62500))]
theorem bittt_node_rmppppppppStage1Cut17_checked : fastRefineBox (bittt_node_rmppppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage1CutBox16 bittt_node_rmppppppppStage1CutData17 = some bittt_node_rmppppppppStage1CutBox17 := by
  decide +kernel

theorem bittt_node_rmppppppppStage1Cuts_checked :
    fastRefineBox (bittt_node_rmppppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1.coordinate.updates = some bittt_node_rmppppppppStage1.coordinate.final := by
  let chunks := bittt_node_rmppppppppStage1CutData1 ++ (bittt_node_rmppppppppStage1CutData2 ++ (bittt_node_rmppppppppStage1CutData3 ++ (bittt_node_rmppppppppStage1CutData4 ++ (bittt_node_rmppppppppStage1CutData5 ++ (bittt_node_rmppppppppStage1CutData6 ++ (bittt_node_rmppppppppStage1CutData7 ++ (bittt_node_rmppppppppStage1CutData8 ++ (bittt_node_rmppppppppStage1CutData9 ++ (bittt_node_rmppppppppStage1CutData10 ++ (bittt_node_rmppppppppStage1CutData11 ++ (bittt_node_rmppppppppStage1CutData12 ++ (bittt_node_rmppppppppStage1CutData13 ++ (bittt_node_rmppppppppStage1CutData14 ++ (bittt_node_rmppppppppStage1CutData15 ++ (bittt_node_rmppppppppStage1CutData16 ++ (bittt_node_rmppppppppStage1CutData17))))))))))))))))
  have hUpdates : chunks = bittt_node_rmppppppppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmppppppppStage1CutBox17 = bittt_node_rmppppppppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmppppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage1Input updates = some bittt_node_rmppppppppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmppppppppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmppppppppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmppppppppStage1Cut1_checked (fastRefineBox_compose bittt_node_rmppppppppStage1Cut2_checked (fastRefineBox_compose bittt_node_rmppppppppStage1Cut3_checked (fastRefineBox_compose bittt_node_rmppppppppStage1Cut4_checked (fastRefineBox_compose bittt_node_rmppppppppStage1Cut5_checked (fastRefineBox_compose bittt_node_rmppppppppStage1Cut6_checked (fastRefineBox_compose bittt_node_rmppppppppStage1Cut7_checked (fastRefineBox_compose bittt_node_rmppppppppStage1Cut8_checked (fastRefineBox_compose bittt_node_rmppppppppStage1Cut9_checked (fastRefineBox_compose bittt_node_rmppppppppStage1Cut10_checked (fastRefineBox_compose bittt_node_rmppppppppStage1Cut11_checked (fastRefineBox_compose bittt_node_rmppppppppStage1Cut12_checked (fastRefineBox_compose bittt_node_rmppppppppStage1Cut13_checked (fastRefineBox_compose bittt_node_rmppppppppStage1Cut14_checked (fastRefineBox_compose bittt_node_rmppppppppStage1Cut15_checked (fastRefineBox_compose bittt_node_rmppppppppStage1Cut16_checked (bittt_node_rmppppppppStage1Cut17_checked))))))))))))))))))

theorem bittt_node_rmppppppppStage1Coordinate_checked :
    bittt_node_rmppppppppStage1.coordinate.check .bittt bittt_node_rmppppppppStage1Input bittt_node_rmppppppppStage1Facts6 bittt_node_rmppppppppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmppppppppStage1Factors_checked bittt_node_rmppppppppStage1Cuts_checked

theorem bittt_node_rmppppppppStage1_checked : bittt_node_rmppppppppStage1.check .bittt bittt_node_rmppppppppStage1Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmppppppppStage1Signs_checked bittt_node_rmppppppppStage1Area_checked (bittt_node_rmppppppppStage1Records_eq ▸ bittt_node_rmppppppppStage1Coordinate_checked)

def bittt_node_rmppppppppEndInput : Box := [((mkRat (396983) 500000), (mkRat (607) 625)), ((mkRat (382791) 1000000), (mkRat (35351) 40000)), ((mkRat (26221) 250000), (mkRat (120567) 500000)), ((mkRat (71443) 250000), (mkRat (49311) 125000)), ((mkRat (95757) 1000000), (mkRat (40703) 200000)), ((mkRat (477869) 1000000), (mkRat (187669) 250000)), ((mkRat (323839) 1000000), (mkRat (860117) 1000000)), ((mkRat (25393) 200000), (mkRat (464009) 1000000)), ((mkRat (413437) 500000), 1), ((mkRat (618337) 1000000), (mkRat (841871) 1000000)), ((mkRat (355423) 500000), (mkRat (873899) 1000000)), ((mkRat (160937) 200000), 1), ((mkRat (8398) 15625), (mkRat (717773) 1000000)), ((mkRat (601323) 1000000), (mkRat (50879) 62500))]

def bittt_node_rmppppppppEndFacts0 : List SFact := (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))

def bittt_node_rmppppppppEndSignData1 : List SignStep := (bittt_node_rmppppppppEnd.signs.drop 0).take 8
def bittt_node_rmppppppppEndFacts1 : List SFact := bittt_node_rmppppppppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppppEndFacts0
theorem bittt_node_rmppppppppEndSigns1_checked :
    replaySigns .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts0 bittt_node_rmppppppppEndSignData1 = some bittt_node_rmppppppppEndFacts1 := by
  decide +kernel

def bittt_node_rmppppppppEndSignData2 : List SignStep := (bittt_node_rmppppppppEnd.signs.drop 8).take 8
def bittt_node_rmppppppppEndFacts2 : List SFact := bittt_node_rmppppppppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppppEndFacts1
theorem bittt_node_rmppppppppEndSigns2_checked :
    replaySigns .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts1 bittt_node_rmppppppppEndSignData2 = some bittt_node_rmppppppppEndFacts2 := by
  decide +kernel

def bittt_node_rmppppppppEndSignData3 : List SignStep := (bittt_node_rmppppppppEnd.signs.drop 16).take 8
def bittt_node_rmppppppppEndFacts3 : List SFact := bittt_node_rmppppppppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppppEndFacts2
theorem bittt_node_rmppppppppEndSigns3_checked :
    replaySigns .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts2 bittt_node_rmppppppppEndSignData3 = some bittt_node_rmppppppppEndFacts3 := by
  decide +kernel

def bittt_node_rmppppppppEndSignData4 : List SignStep := (bittt_node_rmppppppppEnd.signs.drop 24).take 8
def bittt_node_rmppppppppEndFacts4 : List SFact := bittt_node_rmppppppppEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppppEndFacts3
theorem bittt_node_rmppppppppEndSigns4_checked :
    replaySigns .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts3 bittt_node_rmppppppppEndSignData4 = some bittt_node_rmppppppppEndFacts4 := by
  decide +kernel

def bittt_node_rmppppppppEndSignData5 : List SignStep := (bittt_node_rmppppppppEnd.signs.drop 32).take 8
def bittt_node_rmppppppppEndFacts5 : List SFact := bittt_node_rmppppppppEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppppEndFacts4
theorem bittt_node_rmppppppppEndSigns5_checked :
    replaySigns .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts4 bittt_node_rmppppppppEndSignData5 = some bittt_node_rmppppppppEndFacts5 := by
  decide +kernel

def bittt_node_rmppppppppEndSignData6 : List SignStep := (bittt_node_rmppppppppEnd.signs.drop 40).take 3
def bittt_node_rmppppppppEndFacts6 : List SFact := bittt_node_rmppppppppEndSignData6.reverse.flatMap SignStep.facts ++ bittt_node_rmppppppppEndFacts5
theorem bittt_node_rmppppppppEndSigns6_checked :
    replaySigns .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts5 bittt_node_rmppppppppEndSignData6 = some bittt_node_rmppppppppEndFacts6 := by
  decide +kernel

theorem bittt_node_rmppppppppEndSigns_checked :
    replaySigns .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts0 bittt_node_rmppppppppEnd.signs = some bittt_node_rmppppppppEndFacts6 := by
  let chunks := bittt_node_rmppppppppEndSignData1 ++ (bittt_node_rmppppppppEndSignData2 ++ (bittt_node_rmppppppppEndSignData3 ++ (bittt_node_rmppppppppEndSignData4 ++ (bittt_node_rmppppppppEndSignData5 ++ (bittt_node_rmppppppppEndSignData6)))))
  have hSteps : chunks = bittt_node_rmppppppppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts0 steps = some bittt_node_rmppppppppEndFacts6)
    hSteps (replaySigns_compose bittt_node_rmppppppppEndSigns1_checked (replaySigns_compose bittt_node_rmppppppppEndSigns2_checked (replaySigns_compose bittt_node_rmppppppppEndSigns3_checked (replaySigns_compose bittt_node_rmppppppppEndSigns4_checked (replaySigns_compose bittt_node_rmppppppppEndSigns5_checked (bittt_node_rmppppppppEndSigns6_checked))))))

theorem bittt_node_rmppppppppEndSeeds0_checked :
    (listSlice bittt_node_rmppppppppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndSeeds1_checked :
    (listSlice bittt_node_rmppppppppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndSeeds2_checked :
    (listSlice bittt_node_rmppppppppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndSeeds3_checked :
    (listSlice bittt_node_rmppppppppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndSeeds4_checked :
    (listSlice bittt_node_rmppppppppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndSeeds5_checked :
    (listSlice bittt_node_rmppppppppEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndSeeds6_checked :
    (listSlice bittt_node_rmppppppppEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndSeeds7_checked :
    (listSlice bittt_node_rmppppppppEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndSeeds8_checked :
    (listSlice bittt_node_rmppppppppEnd.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 v kind) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndSeeds_checked : bittt_node_rmppppppppEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppppppEndSeeds0_checked, bittt_node_rmppppppppEndSeeds1_checked, bittt_node_rmppppppppEndSeeds2_checked, bittt_node_rmppppppppEndSeeds3_checked, bittt_node_rmppppppppEndSeeds4_checked, bittt_node_rmppppppppEndSeeds5_checked, bittt_node_rmppppppppEndSeeds6_checked, bittt_node_rmppppppppEndSeeds7_checked, bittt_node_rmppppppppEndSeeds8_checked]

def bittt_node_rmppppppppEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (396983) 500000))⟩,
    ⟨14, true, ((mkRat (279) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨18, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (1666931617) 3906250000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (182923952379) 1000000000000))⟩,
    ⟨27, true, ((mkRat (236693838567) 1000000000000))⟩,
    ⟨28, true, ((mkRat (61605235167) 200000000000))⟩,
    ⟨34, true, ((mkRat (56554720663) 62500000000))⟩,
    ⟨35, true, ((mkRat (42879461399) 100000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (377203) 1000000))⟩,
    ⟨38, true, ((mkRat (296979119267) 500000000000))⟩,
    ⟨39, true, ((mkRat (214121762709) 500000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (61845749119) 125000000000))⟩,
    ⟨49, true, ((mkRat (1690105631) 7812500000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (90176921) 312500000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (19648341239) 40000000000))⟩,
    ⟨128, true, ((mkRat (21728473643) 40000000000))⟩,
    ⟨134, true, ((mkRat (29679052619) 125000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨278, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (21458057) 25000000))⟩,
    ⟨13, false, ((mkRat (607) 625))⟩,
    ⟨14, false, ((mkRat (29931777) 78125000))⟩,
    ⟨17, false, ((mkRat (607) 625))⟩,
    ⟨18, false, ((mkRat (530456693) 625000000))⟩,
    ⟨23, false, ((mkRat (4262164017) 20000000000))⟩,
    ⟨24, false, ((mkRat (35351) 40000))⟩,
    ⟨34, false, ((mkRat (60626693097) 62500000000))⟩,
    ⟨35, false, ((mkRat (185158155703) 250000000000))⟩,
    ⟨37, false, ((mkRat (94393143423) 125000000000))⟩,
    ⟨38, false, ((mkRat (115680453517) 125000000000))⟩,
    ⟨47, false, ((mkRat (205824149709) 250000000000))⟩,
    ⟨48, false, ((mkRat (32197127909) 50000000000))⟩,
    ⟨123, false, ((mkRat (345868652897) 500000000000))⟩,
    ⟨128, false, ((mkRat (109491723973) 125000000000))⟩,
    ⟨137, false, ((mkRat (736987) 1000000))⟩,
    ⟨138, false, ((mkRat (404111035359) 500000000000))⟩,
    ⟨257, false, ((mkRat (375328409889) 500000000000))⟩,
    ⟨345, false, ((mkRat (145888870967) 250000000000))⟩,
    ⟨347, false, ((mkRat (131594187759) 250000000000))⟩,
    ⟨348, false, ((mkRat (131610471933) 250000000000))⟩,
    ⟨357, false, ((mkRat (666415335841) 1000000000000))⟩,
    ⟨457, false, ((mkRat (445442274813) 1000000000000))⟩,
    ⟨12, true, ((mkRat (368923) 1000000))⟩,
    ⟨19, false, ((mkRat (662731) 1000000))⟩,
    ⟨48, true, ((mkRat (402333) 1000000))⟩,
    ⟨49, false, ((mkRat (457943) 1000000))⟩,
    ⟨389, false, ((mkRat (170221) 500000))⟩,
    ⟨135, true, ((mkRat (3633) 31250))⟩,
    ⟨137, true, ((mkRat (20043) 62500))⟩,
    ⟨136, true, ((mkRat (22859) 200000))⟩,
    ⟨234, true, ((mkRat (172959) 1000000))⟩,
    ⟨134, true, ((mkRat (125783) 500000))⟩,
    ⟨147, true, ((mkRat (111749) 1000000))⟩,
    ⟨347, true, ((mkRat (142121) 500000))⟩,
    ⟨78, true, ((mkRat (154059) 1000000))⟩,
    ⟨138, true, ((mkRat (386469) 1000000))⟩,
    ⟨178, true, ((mkRat (122479) 1000000))⟩,
    ⟨78, true, ((mkRat (187659) 1000000))⟩,
    ⟨68, true, ((mkRat (9943) 100000))⟩,
    ⟨139, true, ((mkRat (111171) 500000))⟩,
    ⟨379, true, ((mkRat (76967) 500000))⟩,
    ⟨56, true, ((mkRat (119751) 1000000))⟩,
    ⟨46, true, ((mkRat (192981) 1000000))⟩,
    ⟨79, true, ((mkRat (35977) 200000))⟩,
    ⟨135, true, ((mkRat (123207) 1000000))⟩,
    ⟨49, true, ((mkRat (53339) 200000))⟩,
    ⟨137, true, ((mkRat (107301) 250000))⟩,
    ⟨389, true, ((mkRat (75991) 500000))⟩,
    ⟨347, true, ((mkRat (5853) 20000))⟩,
    ⟨79, true, ((mkRat (244703) 1000000))⟩,
    ⟨139, true, ((mkRat (113963) 500000))⟩,
    ⟨489, true, ((mkRat (102821) 1000000))⟩,
    ⟨249, true, ((mkRat (108927) 1000000))⟩,
    ⟨279, true, ((mkRat (5507) 40000))⟩,
    ⟨479, true, ((mkRat (10147) 100000))⟩,
    ⟨389, true, ((mkRat (182381) 1000000))⟩,
    ⟨16, false, ((mkRat (152781) 200000))⟩,
    ⟨16, true, ((mkRat (305751) 1000000))⟩,
    ⟨39, true, ((mkRat (134983) 250000))⟩,
    ⟨48, true, ((mkRat (115629) 250000))⟩,
    ⟨123, true, ((mkRat (60059) 200000))⟩,
    ⟨137, true, ((mkRat (23743) 50000))⟩,
    ⟨247, true, ((mkRat (43509) 125000))⟩,
    ⟨347, true, ((mkRat (87101) 250000))⟩,
    ⟨348, true, ((mkRat (189101) 500000))⟩,
    ⟨469, true, ((mkRat (113441) 1000000))⟩,
    ⟨35, false, ((mkRat (735167) 1000000))⟩,
    ⟨56, true, ((mkRat (121061) 1000000))⟩,
    ⟨345, true, ((mkRat (140357) 500000))⟩,
    ⟨357, true, ((mkRat (38609) 100000))⟩,
    ⟨459, true, ((mkRat (58317) 500000))⟩,
    ⟨489, true, ((mkRat (2006) 15625))⟩,
    ⟨136, true, ((mkRat (14503) 125000))⟩,
    ⟨367, true, ((mkRat (96557) 1000000))⟩,
    ⟨469, true, ((mkRat (58981) 500000))⟩,
    ⟨689, true, ((mkRat (104007) 1000000))⟩,
    ⟨19, false, ((mkRat (306137) 500000))⟩,
    ⟨279, true, ((mkRat (79243) 500000))⟩,
    ⟨379, true, ((mkRat (46637) 250000))⟩,
    ⟨489, true, ((mkRat (128989) 1000000))⟩,
    ⟨19, true, ((mkRat (47849) 100000))⟩,
    ⟨49, true, ((mkRat (303419) 1000000))⟩,
    ⟨129, true, ((mkRat (13457) 40000))⟩,
    ⟨389, false, ((mkRat (304453) 1000000))⟩,
    ⟨46, true, ((mkRat (107489) 500000))⟩,
    ⟨16, true, ((mkRat (307061) 1000000))⟩,
    ⟨17, true, ((mkRat (816193) 1000000))⟩,
    ⟨47, true, ((mkRat (81199) 125000))⟩,
    ⟨48, true, ((mkRat (16419) 31250))⟩,
    ⟨49, false, ((mkRat (210977) 500000))⟩,
    ⟨123, true, ((mkRat (37753) 125000))⟩,
    ⟨127, true, ((mkRat (587911) 1000000))⟩,
    ⟨347, true, ((mkRat (190509) 500000))⟩,
    ⟨348, true, ((mkRat (40437) 100000))⟩,
    ⟨468, true, ((mkRat (175479) 500000))⟩,
    ⟨56, true, ((mkRat (126719) 1000000))⟩,
    ⟨46, true, ((mkRat (46419) 200000))⟩,
    ⟨234, true, ((mkRat (19869) 100000))⟩,
    ⟨134, true, ((mkRat (61177) 200000))⟩,
    ⟨147, true, ((mkRat (134109) 1000000))⟩,
    ⟨178, true, ((mkRat (127331) 1000000))⟩,
    ⟨78, true, ((mkRat (104921) 500000))⟩,
    ⟨68, true, ((mkRat (128881) 1000000))⟩,
    ⟨279, true, ((mkRat (181351) 1000000))⟩,
    ⟨46, true, ((mkRat (246057) 1000000))⟩,
    ⟨135, true, ((mkRat (25183) 200000))⟩,
    ⟨49, true, ((mkRat (315431) 1000000))⟩,
    ⟨347, true, ((mkRat (95917) 250000))⟩,
    ⟨79, true, ((mkRat (264701) 1000000))⟩,
    ⟨189, true, ((mkRat (9249) 62500))⟩,
    ⟨479, true, ((mkRat (29287) 250000))⟩,
    ⟨289, true, ((mkRat (127689) 1000000))⟩,
    ⟨389, true, ((mkRat (51163) 250000))⟩,
    ⟨16, true, ((mkRat (312719) 1000000))⟩,
    ⟨17, true, ((mkRat (836191) 1000000))⟩,
    ⟨37, true, ((mkRat (232623) 500000))⟩,
    ⟨38, true, ((mkRat (332651) 500000))⟩,
    ⟨39, true, ((mkRat (575921) 1000000))⟩,
    ⟨48, true, ((mkRat (26871) 50000))⟩,
    ⟨127, true, ((mkRat (76347) 125000))⟩,
    ⟨128, true, ((mkRat (306049) 500000))⟩,
    ⟨347, true, ((mkRat (49587) 125000))⟩,
    ⟨379, false, ((mkRat (316229) 1000000))⟩,
    ⟨345, true, ((mkRat (298051) 1000000))⟩,
    ⟨56, true, ((mkRat (135637) 1000000))⟩,
    ⟨279, true, ((mkRat (47283) 250000))⟩,
    ⟨489, true, ((mkRat (33889) 250000))⟩,
    ⟨136, true, ((mkRat (58183) 500000))⟩,
    ⟨49, false, ((mkRat (415387) 1000000))⟩,
    ⟨379, true, ((mkRat (215221) 1000000))⟩,
    ⟨19, true, ((mkRat (123013) 250000))⟩,
    ⟨39, false, ((mkRat (5699) 8000))⟩,
    ⟨49, true, ((mkRat (16397) 50000))⟩,
    ⟨129, true, ((mkRat (69837) 200000))⟩,
    ⟨389, false, ((mkRat (148943) 500000))⟩,
    ⟨16, true, ((mkRat (321637) 1000000))⟩,
    ⟨17, true, ((mkRat (849753) 1000000))⟩,
    ⟨18, true, ((mkRat (183259) 250000))⟩,
    ⟨47, true, ((mkRat (709789) 1000000))⟩,
    ⟨48, true, ((mkRat (34781) 62500))⟩,
    ⟨123, true, ((mkRat (151183) 500000))⟩,
    ⟨127, true, ((mkRat (631317) 1000000))⟩,
    ⟨347, true, ((mkRat (425369) 1000000))⟩,
    ⟨348, true, ((mkRat (54151) 125000))⟩,
    ⟨27, true, ((mkRat (2581) 10000))⟩,
    ⟨28, true, ((mkRat (322917) 1000000))⟩,
    ⟨56, true, ((mkRat (137801) 1000000))⟩,
    ⟨46, true, ((mkRat (13089) 50000))⟩,
    ⟨234, true, ((mkRat (219677) 1000000))⟩,
    ⟨134, true, ((mkRat (15919) 50000))⟩,
    ⟨147, true, ((mkRat (142803) 1000000))⟩,
    ⟨78, true, ((mkRat (21467) 100000))⟩,
    ⟨178, true, ((mkRat (13687) 100000))⟩,
    ⟨78, true, ((mkRat (236741) 1000000))⟩,
    ⟨379, true, ((mkRat (44337) 200000))⟩,
    ⟨389, true, ((mkRat (41753) 200000))⟩,
    ⟨279, true, ((mkRat (5049) 25000))⟩,
    ⟨135, true, ((mkRat (128123) 1000000))⟩,
    ⟨158, true, ((mkRat (178821) 1000000))⟩,
    ⟨49, true, ((mkRat (333009) 1000000))⟩,
    ⟨79, true, ((mkRat (13841) 50000))⟩,
    ⟨189, true, ((mkRat (39243) 250000))⟩,
    ⟨139, true, ((mkRat (139747) 500000))⟩,
    ⟨479, true, ((mkRat (60941) 500000))⟩,
    ⟨289, true, ((mkRat (17187) 125000))⟩,
    ⟨389, true, ((mkRat (226867) 1000000))⟩,
    ⟨16, true, ((mkRat (323801) 1000000))⟩,
    ⟨17, true, ((mkRat (53867) 62500))⟩,
    ⟨19, false, ((mkRat (598759) 1000000))⟩,
    ⟨37, true, ((mkRat (506947) 1000000))⟩,
    ⟨38, true, ((mkRat (34707) 50000))⟩,
    ⟨39, true, ((mkRat (72811) 125000))⟩,
    ⟨38, false, ((mkRat (917261) 1000000))⟩,
    ⟨47, true, ((mkRat (731711) 1000000))⟩,
    ⟨48, true, ((mkRat (112313) 200000))⟩,
    ⟨127, true, ((mkRat (128829) 200000))⟩,
    ⟨128, true, ((mkRat (643653) 1000000))⟩,
    ⟨137, true, ((mkRat (594179) 1000000))⟩,
    ⟨138, true, ((mkRat (663333) 1000000))⟩,
    ⟨347, true, ((mkRat (436567) 1000000))⟩,
    ⟨379, false, ((mkRat (62299) 200000))⟩,
    ⟨348, true, ((mkRat (455423) 1000000))⟩,
    ⟨56, true, ((mkRat (142143) 1000000))⟩,
    ⟨57, true, ((mkRat (15473) 40000))⟩,
    ⟨357, true, ((mkRat (491909) 1000000))⟩,
    ⟨69, true, ((mkRat (13941) 100000))⟩,
    ⟨279, true, ((mkRat (104157) 500000))⟩,
    ⟨489, true, ((mkRat (34467) 250000))⟩,
    ⟨136, true, ((mkRat (23329) 200000))⟩,
    ⟨367, true, ((mkRat (126357) 1000000))⟩,
    ⟨379, true, ((mkRat (57811) 250000))⟩,
    ⟨489, true, ((mkRat (138733) 1000000))⟩,
    ⟨19, true, ((mkRat (501221) 1000000))⟩,
    ⟨49, true, ((mkRat (338801) 1000000))⟩,
    ⟨59, true, ((mkRat (44533) 200000))⟩,
    ⟨39, false, ((mkRat (28203) 40000))⟩,
    ⟨129, true, ((mkRat (354931) 1000000))⟩,
    ⟨389, false, ((mkRat (294709) 1000000))⟩,
    ⟨16, true, ((mkRat (328143) 1000000))⟩,
    ⟨17, true, ((mkRat (871041) 1000000))⟩,
    ⟨18, true, ((mkRat (751193) 1000000))⟩,
    ⟨47, true, ((mkRat (737503) 1000000))⟩,
    ⟨48, true, ((mkRat (285267) 500000))⟩,
    ⟨49, false, ((mkRat (41221) 100000))⟩,
    ⟨123, true, ((mkRat (60529) 200000))⟩,
    ⟨127, true, ((mkRat (131249) 200000))⟩,
    ⟨347, true, ((mkRat (223063) 500000))⟩,
    ⟨348, true, ((mkRat (2293) 5000))⟩,
    ⟨27, true, ((mkRat (275979) 1000000))⟩,
    ⟨46, true, ((mkRat (275899) 1000000))⟩,
    ⟨56, true, ((mkRat (71841) 500000))⟩,
    ⟨135, true, ((mkRat (33053) 250000))⟩,
    ⟨134, true, ((mkRat (329381) 1000000))⟩,
    ⟨147, true, ((mkRat (73403) 500000))⟩,
    ⟨279, true, ((mkRat (8539) 40000))⟩,
    ⟨178, true, ((mkRat (3567) 25000))⟩,
    ⟨78, true, ((mkRat (124197) 500000))⟩,
    ⟨379, true, ((mkRat (234683) 1000000))⟩,
    ⟨157, true, ((mkRat (95947) 500000))⟩,
    ⟨158, true, ((mkRat (188279) 1000000))⟩,
    ⟨49, true, ((mkRat (85033) 250000))⟩,
    ⟨79, true, ((mkRat (56509) 200000))⟩,
    ⟨189, true, ((mkRat (41107) 250000))⟩,
    ⟨136, true, ((mkRat (120731) 1000000))⟩,
    ⟨139, true, ((mkRat (72727) 250000))⟩,
    ⟨479, true, ((mkRat (7753) 62500))⟩,
    ⟨289, true, ((mkRat (36223) 250000))⟩,
    ⟨389, true, ((mkRat (47607) 200000))⟩,
    ⟨16, true, ((mkRat (164841) 500000))⟩,
    ⟨17, true, ((mkRat (438383) 500000))⟩,
    ⟨19, false, ((mkRat (591303) 1000000))⟩,
    ⟨37, true, ((mkRat (65963) 125000))⟩,
    ⟨38, true, ((mkRat (179883) 250000))⟩,
    ⟨39, true, ((mkRat (117133) 200000))⟩,
    ⟨37, false, ((mkRat (29361) 40000))⟩,
    ⟨47, true, ((mkRat (29869) 40000))⟩,
    ⟨48, true, ((mkRat (114373) 200000))⟩,
    ⟨123, true, ((mkRat (306731) 1000000))⟩,
    ⟨127, true, ((mkRat (330703) 500000))⟩,
    ⟨128, true, ((mkRat (664251) 1000000))⟩,
    ⟨137, true, ((mkRat (618591) 1000000))⟩,
    ⟨138, true, ((mkRat (693371) 1000000))⟩,
    ⟨347, true, ((mkRat (451731) 1000000))⟩,
    ⟨379, false, ((mkRat (309329) 1000000))⟩,
    ⟨348, true, ((mkRat (58721) 125000))⟩,
    ⟨56, true, ((mkRat (73499) 500000))⟩,
    ⟨57, true, ((mkRat (78817) 200000))⟩,
    ⟨357, true, ((mkRat (127669) 250000))⟩,
    ⟨69, true, ((mkRat (35977) 250000))⟩,
    ⟨279, true, ((mkRat (43769) 200000))⟩,
    ⟨489, true, ((mkRat (27771) 200000))⟩,
    ⟨367, true, ((mkRat (131357) 1000000))⟩,
    ⟨379, true, ((mkRat (47709) 200000))⟩,
    ⟨489, true, ((mkRat (2196) 15625))⟩,
    ⟨19, true, ((mkRat (505971) 1000000))⟩,
    ⟨39, false, ((mkRat (69973) 100000))⟩,
    ⟨49, true, ((mkRat (345177) 1000000))⟩,
    ⟨59, true, ((mkRat (22533) 100000))⟩,
    ⟨129, true, ((mkRat (359783) 1000000))⟩,
    ⟨159, true, ((mkRat (1203) 10000))⟩,
    ⟨389, false, ((mkRat (146449) 500000))⟩,
    ⟨16, true, ((mkRat (166499) 500000))⟩,
    ⟨17, true, ((mkRat (220379) 250000))⟩,
    ⟨18, true, ((mkRat (763399) 1000000))⟩,
    ⟨47, true, ((mkRat (75177) 100000))⟩,
    ⟨48, true, ((mkRat (578721) 1000000))⟩,
    ⟨49, false, ((mkRat (410399) 1000000))⟩,
    ⟨127, true, ((mkRat (167907) 250000))⟩,
    ⟨347, true, ((mkRat (455593) 1000000))⟩,
    ⟨348, true, ((mkRat (471579) 1000000))⟩,
    ⟨27, true, ((mkRat (284867) 1000000))⟩,
    ⟨29, true, ((mkRat (270923) 1000000))⟩,
    ⟨25, true, ((mkRat (183197) 1000000))⟩,
    ⟨56, true, ((mkRat (14953) 100000))⟩,
    ⟨135, true, ((mkRat (139547) 1000000))⟩,
    ⟨134, true, ((mkRat (83751) 250000))⟩,
    ⟨49, true, ((mkRat (86517) 250000))⟩,
    ⟨279, true, ((mkRat (22267) 100000))⟩,
    ⟨178, true, ((mkRat (1169) 8000))⟩,
    ⟨78, true, ((mkRat (32249) 125000))⟩,
    ⟨379, true, ((mkRat (241667) 1000000))⟩,
    ⟨157, true, ((mkRat (202421) 1000000))⟩,
    ⟨158, true, ((mkRat (3949) 20000))⟩,
    ⟨79, true, ((mkRat (285913) 1000000))⟩,
    ⟨189, true, ((mkRat (42081) 250000))⟩,
    ⟨136, true, ((mkRat (124561) 1000000))⟩,
    ⟨139, true, ((mkRat (18623) 62500))⟩,
    ⟨479, true, ((mkRat (62657) 500000))⟩,
    ⟨289, true, ((mkRat (37253) 250000))⟩,
    ⟨389, true, ((mkRat (121881) 500000))⟩,
    ⟨12, true, ((mkRat (369197) 1000000))⟩,
    ⟨16, true, ((mkRat (33553) 100000))⟩,
    ⟨17, true, ((mkRat (221221) 250000))⟩,
    ⟨19, false, ((mkRat (587407) 1000000))⟩,
    ⟨37, true, ((mkRat (537171) 1000000))⟩,
    ⟨38, true, ((mkRat (732511) 1000000))⟩,
    ⟨39, true, ((mkRat (146869) 250000))⟩,
    ⟨37, false, ((mkRat (361573) 500000))⟩,
    ⟨57, true, ((mkRat (399327) 1000000))⟩,
    ⟨47, true, ((mkRat (151459) 200000))⟩,
    ⟨123, true, ((mkRat (310561) 1000000))⟩,
    ⟨127, true, ((mkRat (675453) 1000000))⟩,
    ⟨128, true, ((mkRat (677119) 1000000))⟩,
    ⟨137, true, ((mkRat (126527) 200000))⟩,
    ⟨138, true, ((mkRat (355027) 500000))⟩,
    ⟨347, true, ((mkRat (459981) 1000000))⟩,
    ⟨379, false, ((mkRat (308063) 1000000))⟩,
    ⟨348, true, ((mkRat (238653) 500000))⟩,
    ⟨357, true, ((mkRat (130157) 250000))⟩,
    ⟨69, true, ((mkRat (147227) 1000000))⟩,
    ⟨279, true, ((mkRat (1809) 8000))⟩,
    ⟨25, true, ((mkRat (184517) 1000000))⟩,
    ⟨35, false, ((mkRat (18233) 25000))⟩,
    ⟨56, true, ((mkRat (152019) 1000000))⟩,
    ⟨367, true, ((mkRat (67443) 500000))⟩,
    ⟨379, true, ((mkRat (242943) 1000000))⟩,
    ⟨489, true, ((mkRat (28299) 200000))⟩,
    ⟨19, true, ((mkRat (127161) 250000))⟩,
    ⟨39, false, ((mkRat (27819) 40000))⟩,
    ⟨49, true, ((mkRat (349221) 1000000))⟩,
    ⟨59, true, ((mkRat (28383) 125000))⟩,
    ⟨389, false, ((mkRat (29167) 100000))⟩,
    ⟨129, true, ((mkRat (181559) 500000))⟩,
    ⟨159, true, ((mkRat (61981) 500000))⟩,
    ⟨12, true, ((mkRat (370517) 1000000))⟩,
    ⟨16, true, ((mkRat (338019) 1000000))⟩,
    ⟨17, true, ((mkRat (887557) 1000000))⟩,
    ⟨18, true, ((mkRat (48123) 62500))⟩,
    ⟨47, true, ((mkRat (11882) 15625))⟩,
    ⟨48, true, ((mkRat (145929) 250000))⟩,
    ⟨49, false, ((mkRat (51181) 125000))⟩,
    ⟨127, true, ((mkRat (682243) 1000000))⟩,
    ⟨347, true, ((mkRat (461257) 1000000))⟩,
    ⟨348, true, ((mkRat (478257) 1000000))⟩,
    ⟨27, true, ((mkRat (289923) 1000000))⟩,
    ⟨28, true, ((mkRat (176593) 500000))⟩,
    ⟨29, true, ((mkRat (272831) 1000000))⟩,
    ⟨25, true, ((mkRat (186419) 1000000))⟩,
    ⟨56, true, ((mkRat (153971) 1000000))⟩,
    ⟨135, true, ((mkRat (145393) 1000000))⟩,
    ⟨134, true, ((mkRat (168949) 500000))⟩,
    ⟨49, true, ((mkRat (174889) 500000))⟩,
    ⟨279, true, ((mkRat (3572) 15625))⟩,
    ⟨178, true, ((mkRat (7423) 50000))⟩,
    ⟨78, true, ((mkRat (263217) 1000000))⟩,
    ⟨379, true, ((mkRat (12359) 50000))⟩,
    ⟨157, true, ((mkRat (209703) 1000000))⟩,
    ⟨158, true, ((mkRat (203571) 1000000))⟩,
    ⟨79, true, ((mkRat (287837) 1000000))⟩,
    ⟨189, true, ((mkRat (170427) 1000000))⟩,
    ⟨136, true, ((mkRat (25443) 200000))⟩,
    ⟨139, true, ((mkRat (15083) 50000))⟩,
    ⟨479, true, ((mkRat (15759) 125000))⟩,
    ⟨289, true, ((mkRat (30337) 200000))⟩,
    ⟨389, true, ((mkRat (246639) 1000000))⟩,
    ⟨12, true, ((mkRat (372419) 1000000))⟩,
    ⟨16, true, ((mkRat (339971) 1000000))⟩,
    ⟨17, true, ((mkRat (889481) 1000000))⟩,
    ⟨19, false, ((mkRat (73163) 125000))⟩,
    ⟨37, true, ((mkRat (108567) 200000))⟩,
    ⟨38, true, ((mkRat (739189) 1000000))⟩,
    ⟨39, true, ((mkRat (588427) 1000000))⟩,
    ⟨37, false, ((mkRat (715701) 1000000))⟩,
    ⟨57, true, ((mkRat (81601) 200000))⟩,
    ⟨47, true, ((mkRat (763687) 1000000))⟩,
    ⟨123, true, ((mkRat (62643) 200000))⟩,
    ⟨127, true, ((mkRat (342363) 500000))⟩,
    ⟨128, true, ((mkRat (68523) 100000))⟩,
    ⟨137, true, ((mkRat (8023) 12500))⟩,
    ⟨138, true, ((mkRat (359363) 500000))⟩,
    ⟨347, true, ((mkRat (116563) 250000))⟩,
    ⟨379, false, ((mkRat (61461) 200000))⟩,
    ⟨348, true, ((mkRat (240567) 500000))⟩,
    ⟨357, true, ((mkRat (527463) 1000000))⟩,
    ⟨69, true, ((mkRat (18683) 125000))⟩,
    ⟨279, true, ((mkRat (28837) 125000))⟩,
    ⟨25, true, ((mkRat (187827) 1000000))⟩,
    ⟨35, false, ((mkRat (721699) 1000000))⟩,
    ⟨56, true, ((mkRat (155637) 1000000))⟩,
    ⟨367, true, ((mkRat (137921) 1000000))⟩,
    ⟨489, true, ((mkRat (70989) 500000))⟩,
    ⟨29, true, ((mkRat (275379) 1000000))⟩,
    ⟨19, true, ((mkRat (255099) 500000))⟩,
    ⟨39, false, ((mkRat (692763) 1000000))⟩,
    ⟨49, true, ((mkRat (351653) 1000000))⟩,
    ⟨59, true, ((mkRat (5727) 25000))⟩,
    ⟨389, false, ((mkRat (9091) 31250))⟩,
    ⟨129, true, ((mkRat (365287) 1000000))⟩,
    ⟨159, true, ((mkRat (126663) 1000000))⟩,
    ⟨12, true, ((mkRat (373827) 1000000))⟩,
    ⟨16, true, ((mkRat (341637) 1000000))⟩,
    ⟨17, true, ((mkRat (178207) 200000))⟩,
    ⟨18, true, ((mkRat (6189) 8000))⟩,
    ⟨47, true, ((mkRat (382781) 500000))⟩,
    ⟨48, true, ((mkRat (586631) 1000000))⟩,
    ⟨49, false, ((mkRat (81793) 200000))⟩,
    ⟨127, true, ((mkRat (688983) 1000000))⟩,
    ⟨348, true, ((mkRat (481617) 1000000))⟩,
    ⟨27, true, ((mkRat (294267) 1000000))⟩,
    ⟨25, true, ((mkRat (95033) 500000))⟩,
    ⟨56, true, ((mkRat (7873) 50000))⟩,
    ⟨135, true, ((mkRat (149101) 1000000))⟩,
    ⟨134, true, ((mkRat (169677) 500000))⟩,
    ⟨49, true, ((mkRat (70397) 200000))⟩,
    ⟨279, true, ((mkRat (116187) 500000))⟩,
    ⟨178, true, ((mkRat (149743) 1000000))⟩,
    ⟨78, true, ((mkRat (266037) 1000000))⟩,
    ⟨379, true, ((mkRat (125239) 500000))⟩,
    ⟨157, true, ((mkRat (214417) 1000000))⟩,
    ⟨158, true, ((mkRat (207213) 1000000))⟩,
    ⟨79, true, ((mkRat (289217) 1000000))⟩,
    ⟨189, true, ((mkRat (34301) 200000))⟩,
    ⟨136, true, ((mkRat (12901) 100000))⟩,
    ⟨139, true, ((mkRat (75893) 250000))⟩,
    ⟨479, true, ((mkRat (63271) 500000))⟩,
    ⟨289, true, ((mkRat (153737) 1000000))⟩,
    ⟨389, true, ((mkRat (49699) 200000))⟩,
    ⟨12, true, ((mkRat (188033) 500000))⟩,
    ⟨16, true, ((mkRat (17173) 50000))⟩,
    ⟨17, true, ((mkRat (178483) 200000))⟩,
    ⟨19, false, ((mkRat (292113) 500000))⟩,
    ⟨37, true, ((mkRat (54783) 100000))⟩,
    ⟨38, true, ((mkRat (742549) 1000000))⟩,
    ⟨39, true, ((mkRat (58891) 100000))⟩,
    ⟨37, false, ((mkRat (710851) 1000000))⟩,
    ⟨57, true, ((mkRat (413119) 1000000))⟩,
    ⟨47, true, ((mkRat (11996) 15625))⟩,
    ⟨49, false, ((mkRat (203769) 500000))⟩,
    ⟨123, true, ((mkRat (31501) 100000))⟩,
    ⟨127, true, ((mkRat (690661) 1000000))⟩,
    ⟨128, true, ((mkRat (690529) 1000000))⟩,
    ⟨137, true, ((mkRat (12941) 20000))⟩,
    ⟨138, true, ((mkRat (180893) 250000))⟩,
    ⟨347, true, ((mkRat (23501) 50000))⟩,
    ⟨379, false, ((mkRat (61367) 200000))⟩,
    ⟨348, true, ((mkRat (483473) 1000000))⟩,
    ⟨357, true, ((mkRat (531879) 1000000))⟩,
    ⟨69, true, ((mkRat (30227) 200000))⟩,
    ⟨279, true, ((mkRat (58463) 250000))⟩,
    ⟨25, true, ((mkRat (95647) 500000))⟩,
    ⟨35, false, ((mkRat (716317) 1000000))⟩,
    ⟨56, true, ((mkRat (39683) 250000))⟩,
    ⟨367, true, ((mkRat (140179) 1000000))⟩,
    ⟨489, true, ((mkRat (142273) 1000000))⟩,
    ⟨19, true, ((mkRat (63897) 125000))⟩,
    ⟨39, false, ((mkRat (4319) 6250))⟩,
    ⟨49, true, ((mkRat (176589) 500000))⟩,
    ⟨59, true, ((mkRat (57571) 250000))⟩,
    ⟨389, false, ((mkRat (145221) 500000))⟩,
    ⟨129, true, ((mkRat (183361) 500000))⟩,
    ⟨159, true, ((mkRat (64169) 500000))⟩,
    ⟨12, true, ((mkRat (188647) 500000))⟩,
    ⟨16, true, ((mkRat (86183) 250000))⟩,
    ⟨17, true, ((mkRat (893393) 1000000))⟩,
    ⟨18, true, ((mkRat (775681) 1000000))⟩,
    ⟨47, true, ((mkRat (768937) 1000000))⟩,
    ⟨48, true, ((mkRat (588451) 1000000))⟩,
    ⟨127, true, ((mkRat (346787) 500000))⟩,
    ⟨348, true, ((mkRat (60471) 125000))⟩,
    ⟨27, true, ((mkRat (298371) 1000000))⟩,
    ⟨56, true, ((mkRat (159941) 1000000))⟩,
    ⟨135, true, ((mkRat (75671) 500000))⟩,
    ⟨134, true, ((mkRat (170143) 500000))⟩,
    ⟨49, true, ((mkRat (353389) 1000000))⟩,
    ⟨279, true, ((mkRat (235113) 1000000))⟩,
    ⟨178, true, ((mkRat (150447) 1000000))⟩,
    ⟨78, true, ((mkRat (33443) 125000))⟩,
    ⟨379, true, ((mkRat (6311) 25000))⟩,
    ⟨157, true, ((mkRat (217553) 1000000))⟩,
    ⟨158, true, ((mkRat (10469) 50000))⟩,
    ⟨79, true, ((mkRat (290149) 1000000))⟩,
    ⟨189, true, ((mkRat (86087) 500000))⟩,
    ⟨136, true, ((mkRat (130247) 1000000))⟩,
    ⟨139, true, ((mkRat (304743) 1000000))⟩,
    ⟨479, true, ((mkRat (31711) 250000))⟩,
    ⟨289, true, ((mkRat (155439) 1000000))⟩,
    ⟨389, true, ((mkRat (124989) 500000))⟩,
    ⟨13, false, ((mkRat (970523) 1000000))⟩,
    ⟨16, true, ((mkRat (345941) 1000000))⟩,
    ⟨17, true, ((mkRat (35773) 40000))⟩,
    ⟨19, false, ((mkRat (583557) 1000000))⟩,
    ⟨37, true, ((mkRat (275799) 500000))⟩,
    ⟨38, true, ((mkRat (7447) 10000))⟩,
    ⟨39, true, ((mkRat (590337) 1000000))⟩,
    ⟨37, false, ((mkRat (353863) 500000))⟩,
    ⟨47, true, ((mkRat (385191) 500000))⟩,
    ⟨49, false, ((mkRat (12697) 31250))⟩,
    ⟨123, true, ((mkRat (316247) 1000000))⟩,
    ⟨127, true, ((mkRat (138967) 200000))⟩,
    ⟨128, true, ((mkRat (138867) 200000))⟩,
    ⟨137, true, ((mkRat (650183) 1000000))⟩,
    ⟨138, true, ((mkRat (145379) 200000))⟩,
    ⟨347, true, ((mkRat (118071) 250000))⟩,
    ⟨379, false, ((mkRat (306533) 1000000))⟩,
    ⟨348, true, ((mkRat (485251) 1000000))⟩,
    ⟨357, true, ((mkRat (534719) 1000000))⟩,
    ⟨69, true, ((mkRat (1523) 10000))⟩,
    ⟨279, true, ((mkRat (47231) 200000))⟩,
    ⟨35, false, ((mkRat (356271) 500000))⟩,
    ⟨56, true, ((mkRat (160787) 1000000))⟩,
    ⟨367, true, ((mkRat (17723) 125000))⟩,
    ⟨489, true, ((mkRat (142497) 1000000))⟩,
    ⟨19, true, ((mkRat (511809) 1000000))⟩,
    ⟨39, false, ((mkRat (689931) 1000000))⟩,
    ⟨49, true, ((mkRat (354163) 1000000))⟩,
    ⟨389, false, ((mkRat (14507) 50000))⟩,
    ⟨129, true, ((mkRat (18387) 50000))⟩,
    ⟨17, true, ((mkRat (447479) 500000))⟩,
    ⟨18, true, ((mkRat (776983) 1000000))⟩,
    ⟨47, true, ((mkRat (192789) 250000))⟩,
    ⟨48, true, ((mkRat (29483) 50000))⟩,
    ⟨127, true, ((mkRat (139379) 200000))⟩,
    ⟨348, true, ((mkRat (19419) 40000))⟩,
    ⟨135, true, ((mkRat (15277) 100000))⟩,
    ⟨134, true, ((mkRat (13641) 40000))⟩,
    ⟨49, true, ((mkRat (3543) 10000))⟩,
    ⟨178, true, ((mkRat (150853) 1000000))⟩,
    ⟨78, true, ((mkRat (8391) 31250))⟩,
    ⟨379, true, ((mkRat (253679) 1000000))⟩,
    ⟨157, true, ((mkRat (54903) 250000))⟩,
    ⟨158, true, ((mkRat (210807) 1000000))⟩,
    ⟨147, false, ((mkRat (223697) 1000000))⟩,
    ⟨79, true, ((mkRat (1817) 6250))⟩,
    ⟨189, true, ((mkRat (86339) 500000))⟩,
    ⟨136, true, ((mkRat (131113) 1000000))⟩,
    ⟨139, true, ((mkRat (305779) 1000000))⟩,
    ⟨479, true, ((mkRat (127039) 1000000))⟩,
    ⟨389, true, ((mkRat (50207) 200000))⟩,
    ⟨17, true, ((mkRat (895529) 1000000))⟩,
    ⟨19, false, ((mkRat (583053) 1000000))⟩,
    ⟨38, true, ((mkRat (746407) 1000000))⟩,
    ⟨39, true, ((mkRat (591571) 1000000))⟩,
    ⟨37, false, ((mkRat (44109) 62500))⟩,
    ⟨47, true, ((mkRat (772059) 1000000))⟩,
    ⟨49, false, ((mkRat (202769) 500000))⟩,
    ⟨123, true, ((mkRat (317113) 1000000))⟩,
    ⟨138, true, ((mkRat (182373) 250000))⟩,
    ⟨347, true, ((mkRat (236859) 500000))⟩,
    ⟨348, true, ((mkRat (121633) 250000))⟩,
    ⟨489, true, ((mkRat (142659) 1000000))⟩,
    ⟨19, true, ((mkRat (512213) 1000000))⟩,
    ⟨39, false, ((mkRat (344611) 500000))⟩,
    ⟨49, true, ((mkRat (70959) 200000))⟩,
    ⟨389, false, ((mkRat (57989) 200000))⟩,
    ⟨18, true, ((mkRat (777891) 1000000))⟩,
    ⟨47, true, ((mkRat (386277) 500000))⟩,
    ⟨79, false, ((mkRat (341463) 1000000))⟩,
    ⟨48, true, ((mkRat (295227) 500000))⟩,
    ⟨348, true, ((mkRat (243347) 500000))⟩,
    ⟨135, true, ((mkRat (15377) 100000))⟩,
    ⟨134, true, ((mkRat (341553) 1000000))⟩,
    ⟨148, false, ((mkRat (152871) 1000000))⟩,
    ⟨49, true, ((mkRat (177441) 500000))⟩,
    ⟨479, false, ((mkRat (78253) 500000))⟩,
    ⟨178, true, ((mkRat (37781) 250000))⟩,
    ⟨78, true, ((mkRat (6731) 25000))⟩,
    ⟨189, false, ((mkRat (221473) 1000000))⟩,
    ⟨789, false, ((mkRat (122299) 1000000))⟩,
    ⟨79, true, ((mkRat (145551) 500000))⟩,
    ⟨189, true, ((mkRat (86517) 500000))⟩,
    ⟨139, true, ((mkRat (306547) 1000000))⟩,
    ⟨479, true, ((mkRat (1987) 15625))⟩,
    ⟨13, false, ((mkRat (30179) 31250))⟩,
    ⟨17, true, ((mkRat (179263) 200000))⟩,
    ⟨18, true, ((mkRat (778247) 1000000))⟩,
    ⟨79, false, ((mkRat (341247) 1000000))⟩,
    ⟨89, false, ((mkRat (73201) 500000))⟩,
    ⟨123, false, ((mkRat (658447) 1000000))⟩,
    ⟨235, false, ((mkRat (524129) 1000000))⟩,
    ⟨349, false, ((mkRat (59593) 500000))⟩]
theorem bittt_node_rmppppppppEndRecords_eq : bittt_node_rmppppppppEndRecords = bittt_node_rmppppppppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmppppppppEndArea0_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea1_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea2_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea3_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea4_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea5_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea6_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea7_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea8_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea9_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea10_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea11_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea12_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea13_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea14_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea15_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea16_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea17_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea18_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea19_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea20_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (240,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea21_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (252,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea22_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (264,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea23_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (276,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea24_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (288,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea25_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (300,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea26_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (312,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea27_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (324,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea28_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (336,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea29_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (348,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea30_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (360,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea31_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (372,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea32_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (384,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea33_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (396,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea34_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (408,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea35_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (420,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea36_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (432,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea37_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (444,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea38_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (456,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea39_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (468,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea40_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (480,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea41_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (492,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea42_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (504,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea43_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (516,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea44_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (528,12) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea45_checked :
    bittt_node_rmppppppppEnd.area.checkSlice .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 bittt_node_rmppppppppEndRecords (540,8) = true := by
  decide +kernel

theorem bittt_node_rmppppppppEndArea_checked :
    bittt_node_rmppppppppEnd.area.check .bittt bittt_node_rmppppppppEndInput bittt_node_rmppppppppEndFacts6 = true := by
  apply AreaStage.check_of_slices bittt_node_rmppppppppEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 8)] bittt_node_rmppppppppEndRecords_eq (by decide +kernel) bittt_node_rmppppppppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmppppppppEndArea0_checked, bittt_node_rmppppppppEndArea1_checked, bittt_node_rmppppppppEndArea2_checked, bittt_node_rmppppppppEndArea3_checked, bittt_node_rmppppppppEndArea4_checked, bittt_node_rmppppppppEndArea5_checked, bittt_node_rmppppppppEndArea6_checked, bittt_node_rmppppppppEndArea7_checked, bittt_node_rmppppppppEndArea8_checked, bittt_node_rmppppppppEndArea9_checked, bittt_node_rmppppppppEndArea10_checked, bittt_node_rmppppppppEndArea11_checked, bittt_node_rmppppppppEndArea12_checked, bittt_node_rmppppppppEndArea13_checked, bittt_node_rmppppppppEndArea14_checked, bittt_node_rmppppppppEndArea15_checked, bittt_node_rmppppppppEndArea16_checked, bittt_node_rmppppppppEndArea17_checked, bittt_node_rmppppppppEndArea18_checked, bittt_node_rmppppppppEndArea19_checked, bittt_node_rmppppppppEndArea20_checked, bittt_node_rmppppppppEndArea21_checked, bittt_node_rmppppppppEndArea22_checked, bittt_node_rmppppppppEndArea23_checked, bittt_node_rmppppppppEndArea24_checked, bittt_node_rmppppppppEndArea25_checked, bittt_node_rmppppppppEndArea26_checked, bittt_node_rmppppppppEndArea27_checked, bittt_node_rmppppppppEndArea28_checked, bittt_node_rmppppppppEndArea29_checked, bittt_node_rmppppppppEndArea30_checked, bittt_node_rmppppppppEndArea31_checked, bittt_node_rmppppppppEndArea32_checked, bittt_node_rmppppppppEndArea33_checked, bittt_node_rmppppppppEndArea34_checked, bittt_node_rmppppppppEndArea35_checked, bittt_node_rmppppppppEndArea36_checked, bittt_node_rmppppppppEndArea37_checked, bittt_node_rmppppppppEndArea38_checked, bittt_node_rmppppppppEndArea39_checked, bittt_node_rmppppppppEndArea40_checked, bittt_node_rmppppppppEndArea41_checked, bittt_node_rmppppppppEndArea42_checked, bittt_node_rmppppppppEndArea43_checked, bittt_node_rmppppppppEndArea44_checked, bittt_node_rmppppppppEndArea45_checked]

theorem bittt_node_rmppppppppEnd_checked : bittt_node_rmppppppppEnd.check .bittt bittt_node_rmppppppppEndInput (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  apply WeightedLeaf.check_of_parts bittt_node_rmppppppppEndSigns_checked bittt_node_rmppppppppEndArea_checked
  rw [← bittt_node_rmppppppppEndRecords_eq]
  decide +kernel

def bittt_node_rmpppppppp : Branch :=
  .refine bittt_node_rmppppppppStage0 (.refine bittt_node_rmppppppppStage1 (.weighted bittt_node_rmppppppppEnd))

theorem bittt_node_rmpppppppp_checked : bittt_node_rmpppppppp.check .bittt [((mkRat (705959) 1000000), 1), ((mkRat (74921) 200000), (mkRat (895777) 1000000)), ((mkRat (5191) 50000), (mkRat (248261) 1000000)), ((mkRat (279) 1000), (mkRat (395207) 1000000)), ((mkRat (93) 1000), (mkRat (26151) 125000)), ((mkRat (470639) 1000000), (mkRat (764681) 1000000)), ((mkRat (309263) 1000000), (mkRat (442399) 500000)), ((mkRat (125107) 1000000), (mkRat (578173) 1000000)), ((mkRat (400961) 500000), 1), ((mkRat (245391) 500000), (mkRat (843787) 1000000)), ((mkRat (590321) 1000000), (mkRat (874319) 1000000)), ((mkRat (188449) 250000), 1), ((mkRat (265179) 500000), (mkRat (426209) 500000)), ((mkRat (416247) 1000000), (mkRat (816557) 1000000))] (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) = true := by
  change bittt_node_rmppppppppStage0.check .bittt bittt_node_rmppppppppStage0Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) && (bittt_node_rmppppppppStage1.check .bittt bittt_node_rmppppppppStage1Input (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))) && (bittt_node_rmppppppppEnd.check .bittt bittt_node_rmppppppppEndInput (Bracket.fact (0, 8, 9) true :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 4, 5) true :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))) = true
  rw [bittt_node_rmppppppppStage0_checked, bittt_node_rmppppppppStage1_checked, bittt_node_rmppppppppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
