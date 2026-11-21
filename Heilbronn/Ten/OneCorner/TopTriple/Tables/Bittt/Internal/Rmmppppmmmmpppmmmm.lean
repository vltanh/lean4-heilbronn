module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppppmmmmpppmmmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmpppmmmmStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-181114914193) 1000000000000)),
    .box (0, 3, 6) true ((mkRat (-69211029389) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-72088711393) 250000000000)),
    .box (0, 4, 6) false ((mkRat (-37630870673) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-120159719613) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-1090503897) 125000000000)),
    .box (1, 3, 5) false ((mkRat (-74632700633) 1000000000000)),
    .box (1, 5, 6) true ((mkRat (22577768921) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-26392495889) 250000000000)),
    .box (1, 5, 8) true ((mkRat (-125972844171) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (-19385800833) 500000000000)),
    .box (1, 6, 7) true ((mkRat (18533422257) 250000000000)),
    .box (1, 6, 8) true ((mkRat (-1897385893) 12500000000)),
    .box (1, 8, 9) false ((mkRat (-3769447841) 1000000000000)),
    .box (2, 4, 5) true ((mkRat (-62904699301) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-91170457531) 500000000000)),
    .box (2, 5, 8) false ((mkRat (-22345847481) 100000000000)),
    .box (2, 5, 9) false ((mkRat (-289953629) 3125000000)),
    .box (3, 4, 5) true ((mkRat (-357484048043) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-410057245273) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (-42013167257) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (25758723689) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-214984266541) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-2314116947) 40000000000)),
    .box (4, 6, 7) true ((mkRat (16688435739) 250000000000)),
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 6), [], 2, ((2, 5, 6), false)⟩ 0 2 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (17139820299) 25000000000))],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (915969524779) 1000000000000))),
    (.floor (0, 3, 5) true, ((mkRat (181114914193) 1000000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (718891292591) 1000000000000))),
    (.floor (0, 3, 9) true, ((mkRat (72088711393) 250000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (178077649183) 1000000000000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 8) true, ((mkRat (361253060927) 1000000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (357484048043) 1000000000000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (446379) 500000))),
    (.cap (0, 1, 5) false .box, ((mkRat (93318654603) 500000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (446379) 500000))),
    (.cap (0, 1, 8) false .box, ((mkRat (392884494261) 500000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (94967578629) 500000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989148819439) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (96784766469) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (399591780573) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (946711202191) 1000000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (392883338663) 500000000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (117589716907) 200000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (825145063129) 1000000000000))),
    (.cap (1, 5, 7) true .box, ((mkRat (133139702497) 200000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (86894711169) 125000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (17139820299) 25000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (97114964239) 125000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (346130778767) 500000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [55, 6, 10], ⟨areaIndex (3, 4, 5), false, ((mkRat (357517) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [60, 34, 21], ⟨areaIndex (1, 5, 6), false, ((mkRat (401949) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [65, 41, 47], ⟨areaIndex (3, 5, 9), false, ((mkRat (14773) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 14, 8, 10, 59], ⟨areaIndex (0, 3, 5), true, ((mkRat (38699) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 14, 8, 10, 56], ⟨areaIndex (0, 4, 8), true, ((mkRat (62837) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [11, 14, 10, 17, 59], ⟨areaIndex (0, 5, 7), true, ((mkRat (2879) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 7, 8⟩), [24, 3, 27, 1, 53], ⟨areaIndex (1, 4, 7), true, ((mkRat (18629) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [19, 7, 21, 5, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (7123) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 19, 9, 55], ⟨areaIndex (1, 3, 9), true, ((mkRat (58581) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [74, 70, 34, 5, 67], ⟨areaIndex (0, 3, 6), true, ((mkRat (5999) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 8⟩), [35, 21, 34, 22, 60], ⟨areaIndex (3, 6, 8), true, ((mkRat (41729) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [31, 14, 35, 10, 56], ⟨areaIndex (4, 5, 8), true, ((mkRat (202073) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [20, 71, 35, 1, 22, 10, 55], ⟨areaIndex (1, 5, 8), true, ((mkRat (93917) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 9), [20, 12, 36, 1, 75, 10, 55], ⟨areaIndex (1, 5, 9), true, ((mkRat (57971) 500000))⟩⟩,
    ⟨.relation (.six 0 6 3 5 7 8), [45, 76, 39, 13, 35, 16, 64], ⟨areaIndex (0, 6, 8), true, ((mkRat (167787) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [20, 16, 34, 3, 21, 72, 57], ⟨areaIndex (1, 5, 6), true, ((mkRat (126627) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [31, 16, 34, 11, 74, 72, 57], ⟨areaIndex (4, 5, 6), true, ((mkRat (69391) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [20, 44, 35, 25, 79, 33, 61], ⟨areaIndex (4, 5, 9), true, ((mkRat (65417) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [70, 49, 14, 40, 8, 46, 65], ⟨areaIndex (0, 7, 9), true, ((mkRat (30087) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [82, 2, 13], ⟨areaIndex (0, 1, 6), true, ((mkRat (312627) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [80, 2, 15], ⟨areaIndex (0, 1, 9), true, ((mkRat (150971) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [28, 52, 85], ⟨areaIndex (0, 1, 9), false, ((mkRat (67941) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [55, 70, 10], ⟨areaIndex (3, 4, 5), false, ((mkRat (351327) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [78, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (388073) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [84, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (158417) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [85, 18, 49], ⟨areaIndex (0, 7, 8), true, ((mkRat (76587) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [34, 21, 82], ⟨areaIndex (1, 3, 5), true, ((mkRat (312627) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 1, 4, 9, 3) false)) ⟨areaIndex (1, 3, 5), areaIndex (3, 5, 9), areaIndex (1, 5, 9), (mkRat (1023) 1000)⟩, [93, 69], ⟨areaIndex (1, 5, 9), true, ((mkRat (66021) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (7, 8, 4, 1, 5) true)) ⟨areaIndex (5, 7, 8), areaIndex (1, 5, 7), areaIndex (1, 7, 8), (mkRat (1023) 1000)⟩, [45, 62], ⟨areaIndex (1, 7, 8), true, ((mkRat (19489) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [50, 93, 70, 2, 5, 19], ⟨areaIndex (3, 4, 5), true, ((mkRat (359351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 93, 70, 2, 90, 24, 32], ⟨areaIndex (4, 5, 8), true, ((mkRat (26963) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 93, 70, 2, 91, 25, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (85691) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 21, 76, 86, 5, 19], ⟨areaIndex (3, 4, 6), true, ((mkRat (125333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 28, 85, 87, 90, 24, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (61869) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 7, false⟩, [53, 79, 14, 2, 3, 92], ⟨areaIndex (0, 5, 7), true, ((mkRat (29599) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [88, 94, 15, 2, 16, 26, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (5923) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [57, 37, 16, 76, 14, 35, 45], ⟨areaIndex (5, 6, 8), true, ((mkRat (98921) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [57, 37, 16, 76, 15, 36, 46], ⟨areaIndex (5, 6, 9), true, ((mkRat (28661) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [58, 77, 81, 76, 1, 19, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (54039) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [59, 97, 14, 10, 52, 73, 95], ⟨areaIndex (1, 5, 7), false, ((mkRat (5271) 8000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [106, 46, 28, 94, 51, 52], ⟨areaIndex (0, 1, 9), false, ((mkRat (667077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [89, 83, 34, 99, 5, 70], ⟨areaIndex (0, 3, 6), true, ((mkRat (155747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [63, 43, 40, 33, 21, 105, 26], ⟨areaIndex (1, 6, 9), true, ((mkRat (1199) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [65, 103, 77, 34, 5, 10, 90], ⟨areaIndex (0, 4, 6), true, ((mkRat (337889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [65, 103, 77, 34, 19, 23, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (14333) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [65, 47, 41, 36, 19, 23, 24], ⟨areaIndex (1, 4, 9), true, ((mkRat (6449) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [66, 46, 43, 98, 110, 13, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (62949) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(3, 8, 4, 1, 5), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 5, 8) false [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (1, 3, 8) true .box), ((mkRat (825145063129) 1000000000000))⟩, ⟨.seed (.cost (1, 3, 5) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 5, 8) true .box), ((mkRat (152407962547) 250000000000))⟩⟩) ⟨areaIndex (3, 5, 8), areaIndex (1, 3, 5), areaIndex (1, 3, 8), (mkRat (20164) 15625)⟩, [35, 60], ⟨areaIndex (1, 3, 8), true, ((mkRat (188907) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 108, 113], ⟨areaIndex (0, 3, 9), true, ((mkRat (74929) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [97, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (50213) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [98, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (178691) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [28, 109, 48], ⟨areaIndex (1, 6, 7), true, ((mkRat (3059) 10000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 41, 100], ⟨areaIndex (3, 4, 8), true, ((mkRat (154869) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [34, 38, 104], ⟨areaIndex (3, 5, 9), true, ((mkRat (75161) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 7, 8⟩), [24, 3, 95, 1, 53], ⟨areaIndex (1, 4, 7), true, ((mkRat (93671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [19, 108, 21, 5, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (31621) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 19, 115, 55], ⟨areaIndex (1, 3, 9), true, ((mkRat (132697) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [122, 70, 34, 5, 89], ⟨areaIndex (0, 3, 6), true, ((mkRat (4877) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 8⟩), [35, 21, 34, 114, 60], ⟨areaIndex (3, 6, 8), true, ((mkRat (2649) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 5, 7⟩), [34, 118, 21, 102, 68], ⟨areaIndex (3, 6, 7), true, ((mkRat (19637) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [93, 16, 34, 3, 21, 101, 57], ⟨areaIndex (1, 5, 6), true, ((mkRat (130917) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [96, 16, 34, 11, 122, 101, 57], ⟨areaIndex (4, 5, 6), true, ((mkRat (28263) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [33, 2, 117, 93, 115, 23, 55], ⟨areaIndex (1, 5, 9), true, ((mkRat (156921) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [127, 2, 13], ⟨areaIndex (0, 1, 6), true, ((mkRat (316917) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [129, 2, 15], ⟨areaIndex (0, 1, 9), true, ((mkRat (342921) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [34, 21, 127], ⟨areaIndex (1, 3, 5), true, ((mkRat (316917) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [40, 123, 28], ⟨areaIndex (1, 3, 7), true, ((mkRat (318697) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 126, 102], ⟨areaIndex (3, 5, 7), true, ((mkRat (61929) 200000))⟩⟩,
    ⟨.support (.relation (.supportPent (7, 8, 4, 1, 5) true)) ⟨areaIndex (5, 7, 8), areaIndex (1, 5, 7), areaIndex (1, 7, 8), (mkRat (1023) 1000)⟩, [45, 106], ⟨areaIndex (1, 7, 8), true, ((mkRat (49653) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 132, 70, 2, 116, 24, 119], ⟨areaIndex (4, 5, 8), true, ((mkRat (225163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 132, 70, 2, 117, 112, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (189059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 21, 124, 130, 5, 19], ⟨areaIndex (3, 4, 6), true, ((mkRat (126547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 28, 85, 131, 116, 24, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (62579) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [107, 129, 15, 2, 16, 118, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (122681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [57, 126, 16, 124, 14, 35, 45], ⟨areaIndex (5, 6, 8), true, ((mkRat (199259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [57, 126, 16, 124, 15, 120, 46], ⟨areaIndex (5, 6, 9), true, ((mkRat (117163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [59, 136, 14, 10, 52, 121, 135], ⟨areaIndex (1, 5, 7), false, ((mkRat (20581) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 3, 7, false⟩, [60, 34, 127, 21, 133, 134], ⟨areaIndex (3, 6, 7), true, ((mkRat (99389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [143, 46, 28, 129, 51, 52], ⟨areaIndex (0, 1, 9), false, ((mkRat (33349) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [89, 128, 34, 138, 5, 70], ⟨areaIndex (0, 3, 6), true, ((mkRat (156081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [63, 43, 40, 33, 21, 111, 118], ⟨areaIndex (1, 6, 9), true, ((mkRat (6219) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [65, 141, 125, 34, 5, 10, 116], ⟨areaIndex (0, 4, 6), true, ((mkRat (170511) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [65, 141, 125, 34, 19, 23, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (5741) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [66, 46, 43, 137, 148, 13, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (126319) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 146, 150], ⟨areaIndex (0, 3, 9), true, ((mkRat (1877) 5000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [136, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (411163) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [137, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (375059) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [28, 147, 48], ⟨areaIndex (1, 6, 7), true, ((mkRat (15519) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 41, 139], ⟨areaIndex (3, 4, 8), true, ((mkRat (155579) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [34, 144, 140], ⟨areaIndex (3, 5, 7), true, ((mkRat (31507) 100000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [34, 38, 142], ⟨areaIndex (3, 5, 9), true, ((mkRat (303163) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 7, 8⟩), [24, 3, 135, 1, 53], ⟨areaIndex (1, 4, 7), true, ((mkRat (23473) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [19, 146, 21, 5, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (126551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 19, 151, 55], ⟨areaIndex (1, 3, 9), true, ((mkRat (132833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [159, 70, 34, 5, 89], ⟨areaIndex (0, 3, 6), true, ((mkRat (78041) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 7⟩), [156, 21, 34, 133, 60], ⟨areaIndex (3, 6, 7), true, ((mkRat (100247) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [132, 16, 34, 3, 21, 101, 57], ⟨areaIndex (1, 5, 6), true, ((mkRat (16427) 125000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [33, 2, 153, 132, 151, 23, 55], ⟨areaIndex (1, 5, 9), true, ((mkRat (32841) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [164, 2, 15], ⟨areaIndex (0, 1, 9), true, ((mkRat (70041) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [34, 21, 163], ⟨areaIndex (1, 3, 5), true, ((mkRat (39677) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [40, 160, 28], ⟨areaIndex (1, 3, 7), true, ((mkRat (318833) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [29, 30, 159], ⟨areaIndex (2, 3, 4), true, ((mkRat (312551) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 162, 140], ⟨areaIndex (3, 5, 7), true, ((mkRat (39491) 125000))⟩⟩,
    ⟨.support (.relation (.supportPent (7, 8, 4, 1, 5) true)) ⟨areaIndex (5, 7, 8), areaIndex (1, 5, 7), areaIndex (1, 7, 8), (mkRat (1023) 1000)⟩, [45, 143], ⟨areaIndex (1, 7, 8), true, ((mkRat (12423) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 166, 70, 2, 152, 24, 155], ⟨areaIndex (4, 5, 8), true, ((mkRat (228847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 166, 70, 2, 153, 112, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (48873) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 28, 85, 165, 152, 24, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (126143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [145, 164, 15, 2, 16, 154, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (12331) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [57, 162, 16, 161, 14, 35, 45], ⟨areaIndex (5, 6, 8), true, ((mkRat (199263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [57, 162, 16, 161, 15, 157, 46], ⟨areaIndex (5, 6, 9), true, ((mkRat (7341) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [59, 171, 14, 10, 52, 158, 170], ⟨areaIndex (1, 5, 7), false, ((mkRat (658557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 3, 7, false⟩, [60, 34, 163, 21, 167, 169], ⟨areaIndex (3, 6, 7), true, ((mkRat (25101) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [177, 46, 28, 164, 51, 52], ⟨areaIndex (0, 1, 9), false, ((mkRat (83371) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [63, 43, 40, 33, 21, 149, 154], ⟨areaIndex (1, 6, 9), true, ((mkRat (1) 8))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [65, 175, 125, 34, 5, 10, 152], ⟨areaIndex (0, 4, 6), true, ((mkRat (171079) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [66, 46, 43, 172, 181, 13, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (15809) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 161, 182], ⟨areaIndex (0, 3, 9), true, ((mkRat (187777) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [171, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (414847) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [172, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (95373) 250000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [28, 180, 48], ⟨areaIndex (1, 6, 7), true, ((mkRat (311) 1000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 41, 173], ⟨areaIndex (3, 4, 8), true, ((mkRat (312143) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [34, 178, 174], ⟨areaIndex (3, 5, 7), true, ((mkRat (158357) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [34, 38, 176], ⟨areaIndex (3, 5, 9), true, ((mkRat (9483) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 19, 183, 55], ⟨areaIndex (1, 3, 9), true, ((mkRat (132861) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 7⟩), [188, 21, 34, 167, 60], ⟨areaIndex (3, 6, 7), true, ((mkRat (6283) 62500))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [166, 16, 34, 3, 21, 101, 57], ⟨areaIndex (1, 5, 6), true, ((mkRat (65737) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [33, 2, 185, 166, 183, 23, 55], ⟨areaIndex (1, 5, 9), true, ((mkRat (166473) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [193, 2, 15], ⟨areaIndex (0, 1, 9), true, ((mkRat (352473) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [168, 54, 55], ⟨areaIndex (0, 2, 4), false, ((mkRat (866533) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [34, 21, 192], ⟨areaIndex (1, 3, 5), true, ((mkRat (158737) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [40, 190, 28], ⟨areaIndex (1, 3, 7), true, ((mkRat (318861) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 191, 174], ⟨areaIndex (3, 5, 7), true, ((mkRat (158419) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 196, 70, 2, 184, 24, 187], ⟨areaIndex (4, 5, 8), true, ((mkRat (5757) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 196, 70, 2, 185, 112, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (98899) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 28, 85, 194, 184, 24, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (126527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [179, 193, 15, 2, 16, 186, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (123397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [57, 191, 16, 161, 15, 189, 46], ⟨areaIndex (5, 6, 9), true, ((mkRat (11749) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 3, 7, false⟩, [60, 34, 192, 21, 197, 198], ⟨areaIndex (3, 6, 7), true, ((mkRat (100553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [63, 43, 40, 33, 21, 149, 186], ⟨areaIndex (1, 6, 9), true, ((mkRat (125083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [65, 175, 125, 34, 5, 10, 184], ⟨areaIndex (0, 4, 6), true, ((mkRat (342599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [66, 46, 43, 200, 206, 13, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (126531) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 161, 207], ⟨areaIndex (0, 3, 9), true, ((mkRat (375613) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [199, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (10407) 25000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [200, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (191899) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [28, 205, 48], ⟨areaIndex (1, 6, 7), true, ((mkRat (311083) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 41, 201], ⟨areaIndex (3, 4, 8), true, ((mkRat (312527) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [34, 204, 202], ⟨areaIndex (3, 5, 7), true, ((mkRat (6339) 20000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [34, 38, 203], ⟨areaIndex (3, 5, 9), true, ((mkRat (30349) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 19, 208, 55], ⟨areaIndex (1, 3, 9), true, ((mkRat (16609) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 7⟩), [213, 21, 34, 197, 60], ⟨areaIndex (3, 6, 7), true, ((mkRat (10057) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [196, 16, 34, 3, 21, 101, 57], ⟨areaIndex (1, 5, 6), true, ((mkRat (131481) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [33, 2, 210, 196, 208, 23, 55], ⟨areaIndex (1, 5, 9), true, ((mkRat (167241) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [218, 2, 15], ⟨areaIndex (0, 1, 9), true, ((mkRat (353241) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [34, 21, 217], ⟨areaIndex (1, 3, 5), true, ((mkRat (317481) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [40, 215, 28], ⟨areaIndex (1, 3, 7), true, ((mkRat (39859) 125000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 216, 202], ⟨areaIndex (3, 5, 7), true, ((mkRat (316967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 220, 70, 2, 209, 24, 212], ⟨areaIndex (4, 5, 8), true, ((mkRat (14427) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 220, 70, 2, 210, 112, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (9931) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 28, 85, 219, 209, 24, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (31669) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [179, 218, 15, 2, 16, 211, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (7713) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [57, 216, 16, 161, 15, 214, 46], ⟨areaIndex (5, 6, 9), true, ((mkRat (58747) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 3, 7, false⟩, [60, 34, 217, 21, 221, 222], ⟨areaIndex (3, 6, 7), true, ((mkRat (4023) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [63, 43, 40, 33, 21, 149, 211], ⟨areaIndex (1, 6, 9), true, ((mkRat (62547) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [65, 175, 125, 34, 5, 10, 209], ⟨areaIndex (0, 4, 6), true, ((mkRat (342771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [66, 46, 43, 224, 230, 13, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (63277) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 161, 231], ⟨areaIndex (0, 3, 9), true, ((mkRat (93909) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [223, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (6513) 15625))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [224, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (19231) 50000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [28, 229, 48], ⟨areaIndex (1, 6, 7), true, ((mkRat (155547) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 41, 225], ⟨areaIndex (3, 4, 8), true, ((mkRat (78169) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [34, 228, 226], ⟨areaIndex (3, 5, 7), true, ((mkRat (316983) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [34, 38, 227], ⟨areaIndex (3, 5, 9), true, ((mkRat (151747) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 19, 232, 55], ⟨areaIndex (1, 3, 9), true, ((mkRat (33219) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 7⟩), [237, 21, 34, 221, 60], ⟨areaIndex (3, 6, 7), true, ((mkRat (100577) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [220, 16, 34, 3, 21, 101, 57], ⟨areaIndex (1, 5, 6), true, ((mkRat (65741) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [33, 2, 234, 220, 232, 23, 55], ⟨areaIndex (1, 5, 9), true, ((mkRat (16751) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [242, 2, 15], ⟨areaIndex (0, 1, 9), true, ((mkRat (35351) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [34, 21, 241], ⟨areaIndex (1, 3, 5), true, ((mkRat (158741) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [40, 239, 28], ⟨areaIndex (1, 3, 7), true, ((mkRat (79719) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 240, 226], ⟨areaIndex (3, 5, 7), true, ((mkRat (63397) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 244, 70, 2, 233, 24, 236], ⟨areaIndex (4, 5, 8), true, ((mkRat (57761) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 244, 70, 2, 234, 112, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (3108) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 28, 85, 243, 233, 24, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (63367) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [179, 242, 15, 2, 16, 235, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (12341) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 3, 7, false⟩, [60, 34, 241, 21, 245, 246], ⟨areaIndex (3, 6, 7), true, ((mkRat (50289) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [65, 175, 125, 34, 5, 10, 233], ⟨areaIndex (0, 4, 6), true, ((mkRat (342837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [66, 46, 43, 248, 252, 13, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (126563) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 161, 253], ⟨areaIndex (0, 3, 9), true, ((mkRat (75129) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [247, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (104261) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [248, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (24057) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 41, 249], ⟨areaIndex (3, 4, 8), true, ((mkRat (156367) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [34, 251, 250], ⟨areaIndex (3, 5, 7), true, ((mkRat (79247) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 7⟩), [258, 21, 34, 245, 60], ⟨areaIndex (3, 6, 7), true, ((mkRat (100579) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [33, 2, 256, 244, 254, 23, 55], ⟨areaIndex (1, 5, 9), true, ((mkRat (33521) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [260, 2, 15], ⟨areaIndex (0, 1, 9), true, ((mkRat (70721) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [34, 259, 250], ⟨areaIndex (3, 5, 7), true, ((mkRat (316989) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 244, 70, 2, 255, 24, 257], ⟨areaIndex (4, 5, 8), true, ((mkRat (115563) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 244, 70, 2, 256, 112, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (24877) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 28, 85, 261, 255, 24, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (31689) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [65, 175, 125, 34, 5, 10, 255], ⟨areaIndex (0, 4, 6), true, ((mkRat (171431) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [66, 46, 43, 264, 266, 13, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (126567) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 161, 267], ⟨areaIndex (0, 3, 9), true, ((mkRat (375649) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [263, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (208563) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [264, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (48127) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 41, 265], ⟨areaIndex (3, 4, 8), true, ((mkRat (78189) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [33, 2, 270, 244, 268, 23, 55], ⟨areaIndex (1, 5, 9), true, ((mkRat (167639) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [272, 2, 15], ⟨areaIndex (0, 1, 9), true, ((mkRat (353639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 244, 70, 2, 269, 24, 271], ⟨areaIndex (4, 5, 8), true, ((mkRat (231157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 244, 70, 2, 270, 112, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (199053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 28, 85, 273, 269, 24, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (31691) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [274, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (417157) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [275, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (385053) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 41, 276], ⟨areaIndex (3, 4, 8), true, ((mkRat (78191) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 244, 70, 2, 277, 24, 279], ⟨areaIndex (4, 5, 8), true, ((mkRat (231169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 244, 70, 2, 278, 112, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (99533) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [280, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (417169) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [281, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (192533) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [65, 175, 125, 34, 5, 10, 282], ⟨areaIndex (0, 4, 6), true, ((mkRat (342877) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 195 (0, 2, 4) true, [((mkRat (866533) 1000000), []), (-1, [1])]⟩,
    ⟨.endpoint 168 (2, 3, 4) true, [((mkRat (687449) 1000000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 39 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 42 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 24 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 262 (3, 5, 7) false, [((mkRat (-316989) 1000000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 41 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 34 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 14 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 21 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 28 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 284 (0, 4, 6) false, [((mkRat (-342877) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 244 (1, 3, 5) false, [((mkRat (-158741) 500000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 35 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 238 (3, 5, 9) false, [((mkRat (-151747) 500000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 125 (3, 6, 8) false, [((mkRat (-2649) 15625), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.endpoint 3 (0, 1, 7) false, [((mkRat (-347) 500), []), (1, [0, 8])]⟩,
    ⟨.endpoint 282 (0, 4, 8) false, [((mkRat (-417169) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 10 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 283 (0, 4, 9) false, [((mkRat (-192533) 500000), []), (-1, [3, 13]), (1, [12])]⟩],
    [⟨0, 1, false, ((mkRat (866533) 1000000))⟩,
    ⟨1, 1, false, ((mkRat (845079) 1000000))⟩,
    ⟨2, 2, true, ((mkRat (3439) 31250))⟩,
    ⟨3, 10, false, ((mkRat (879239) 1000000))⟩,
    ⟨4, 9, false, ((mkRat (880011) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (7141) 8000))⟩,
    ⟨6, 9, true, ((mkRat (468833) 1000000))⟩,
    ⟨7, 12, false, ((mkRat (846841) 1000000))⟩,
    ⟨8, 7, true, ((mkRat (303) 1250))⟩,
    ⟨9, 5, true, ((mkRat (225833) 1000000))⟩,
    ⟨10, 7, false, ((mkRat (17177) 31250))⟩,
    ⟨11, 13, false, ((mkRat (99269) 125000))⟩,
    ⟨12, 6, true, ((mkRat (368127) 1000000))⟩,
    ⟨13, 5, false, ((mkRat (247971) 500000))⟩,
    ⟨14, 2, false, ((mkRat (212697) 1000000))⟩,
    ⟨14, 4, false, ((mkRat (25559) 125000))⟩,
    ⟨14, 11, true, ((mkRat (911381) 1000000))⟩,
    ⟨15, 13, true, ((mkRat (473631) 1000000))⟩,
    ⟨16, 6, false, ((mkRat (791541) 1000000))⟩,
    ⟨17, 3, false, ((mkRat (195487) 500000))⟩,
    ⟨18, 10, false, ((mkRat (175843) 200000))⟩,
    ⟨2, 1, true, ((mkRat (437241) 1000000))⟩,
    ⟨19, 8, true, ((mkRat (388741) 500000))⟩,
    ⟨20, 10, true, ((mkRat (256053) 500000))⟩,
    ⟨21, 3, true, ((mkRat (104187) 1000000))⟩,
    ⟨1, 1, false, ((mkRat (845023) 1000000))⟩,
    ⟨5, 0, false, ((mkRat (445959) 500000))⟩,
    ⟨7, 12, false, ((mkRat (169231) 200000))⟩,
    ⟨8, 7, true, ((mkRat (242629) 1000000))⟩,
    ⟨22, 4, true, ((mkRat (7283) 62500))⟩,
    ⟨9, 5, true, ((mkRat (226567) 1000000))⟩,
    ⟨10, 7, false, ((mkRat (548879) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (99219) 125000))⟩,
    ⟨12, 6, true, ((mkRat (73631) 200000))⟩,
    ⟨23, 12, true, ((mkRat (108603) 250000))⟩,
    ⟨13, 5, false, ((mkRat (61911) 125000))⟩,
    ⟨14, 2, false, ((mkRat (212547) 1000000))⟩,
    ⟨14, 4, false, ((mkRat (204369) 1000000))⟩,
    ⟨14, 11, true, ((mkRat (182303) 200000))⟩,
    ⟨15, 13, true, ((mkRat (236931) 500000))⟩,
    ⟨16, 6, false, ((mkRat (395753) 500000))⟩],
    [((mkRat (347) 500), (mkRat (445959) 500000)), ((mkRat (437241) 1000000), (mkRat (845023) 1000000)), ((mkRat (3439) 31250), (mkRat (212547) 1000000)), ((mkRat (104187) 1000000), (mkRat (195487) 500000)), ((mkRat (7283) 62500), (mkRat (204369) 1000000)), ((mkRat (226567) 1000000), (mkRat (61911) 125000)), ((mkRat (73631) 200000), (mkRat (395753) 500000)), ((mkRat (242629) 1000000), (mkRat (548879) 1000000)), ((mkRat (388741) 500000), 1), ((mkRat (468833) 1000000), (mkRat (880011) 1000000)), ((mkRat (256053) 500000), (mkRat (175843) 200000)), ((mkRat (182303) 200000), 1), ((mkRat (108603) 250000), (mkRat (169231) 200000)), ((mkRat (236931) 500000), (mkRat (99219) 125000))]⟩⟩

def bittt_node_rmmppppmmmmpppmmmmStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-183128982157) 1000000000000)),
    .box (0, 3, 6) true ((mkRat (-37198387109) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-58802858643) 200000000000)),
    .box (0, 4, 6) false ((mkRat (-76778790927) 500000000000)),
    .box (0, 4, 9) false ((mkRat (-7754725347) 62500000000)),
    .box (1, 2, 9) true ((mkRat (-2137059183) 62500000000)),
    .box (1, 3, 5) false ((mkRat (-4960644607) 62500000000)),
    .box (1, 5, 6) true ((mkRat (19089423539) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-108477848561) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-1986065553) 15625000000)),
    .box (1, 5, 9) true ((mkRat (-20666747211) 500000000000)),
    .box (1, 6, 7) true ((mkRat (17041917053) 250000000000)),
    .box (1, 6, 8) true ((mkRat (-154396569651) 1000000000000)),
    .box (1, 8, 9) false ((mkRat (-13575343) 2000000000)),
    .box (2, 4, 5) true ((mkRat (-4244646903) 62500000000)),
    .box (2, 5, 6) false ((mkRat (40372879309) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-186265461023) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (-45845651907) 200000000000)),
    .box (2, 5, 9) false ((mkRat (-5010544239) 50000000000)),
    .box (3, 4, 5) true ((mkRat (-45371299949) 125000000000)),
    .box (3, 5, 8) false ((mkRat (-209086485677) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-47995398057) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (2937621951) 62500000000)),
    .box (4, 5, 7) true ((mkRat (-217465773041) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-7551323487) 125000000000)),
    .box (4, 6, 7) true ((mkRat (30671828789) 500000000000)),
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (42515046971) 62500000000))],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (458449824611) 500000000000))),
    (.floor (0, 3, 5) true, ((mkRat (183128982157) 1000000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (144928097879) 200000000000))),
    (.floor (0, 3, 9) true, ((mkRat (58802858643) 200000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (178863626377) 1000000000000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 8) true, ((mkRat (183753482663) 500000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (45371299949) 125000000000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (445959) 500000))),
    (.cap (0, 1, 5) false .box, ((mkRat (91140194871) 500000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (445959) 500000))),
    (.cap (0, 1, 8) false .box, ((mkRat (78418768437) 100000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (30891700907) 31250000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (471156569) 976562500))),
    (.cap (0, 3, 7) true .box, ((mkRat (1551661447) 1953125000))),
    (.cap (0, 3, 8) true .box, ((mkRat (14744433733) 15625000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (156849397339) 200000000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (36636578507) 62500000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (10242741971) 12500000000))),
    (.cap (1, 5, 7) true .box, ((mkRat (41497718819) 62500000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (689742864919) 1000000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (42515046971) 62500000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (772173925929) 1000000000000))),
    (.cap (3, 5, 9) false .box, ((mkRat (586107474733) 1000000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (34568527589) 50000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [54, 6, 10], ⟨areaIndex (3, 4, 5), false, ((mkRat (356203) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [59, 34, 21], ⟨areaIndex (1, 5, 6), false, ((mkRat (200093) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 5, 7, 8⟩), [3, 14, 2, 17, 53], ⟨areaIndex (0, 5, 7), true, ((mkRat (1803) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 14, 8, 10, 58], ⟨areaIndex (0, 3, 5), true, ((mkRat (97331) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [5, 14, 8, 10, 55], ⟨areaIndex (0, 4, 8), true, ((mkRat (316423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 7, 8⟩), [24, 3, 27, 1, 53], ⟨areaIndex (1, 4, 7), true, ((mkRat (93333) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [19, 7, 21, 5, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (57127) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [33, 0, 19, 9, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (118489) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [73, 70, 34, 5, 67], ⟨areaIndex (0, 3, 6), true, ((mkRat (75457) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 8⟩), [35, 21, 34, 22, 59], ⟨areaIndex (3, 6, 8), true, ((mkRat (168411) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [31, 14, 35, 10, 55], ⟨areaIndex (4, 5, 8), true, ((mkRat (101871) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [20, 71, 35, 1, 22, 10, 54], ⟨areaIndex (1, 5, 8), true, ((mkRat (189171) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 9), [20, 12, 36, 1, 74, 10, 54], ⟨areaIndex (1, 5, 9), true, ((mkRat (116139) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 5 7 8), [45, 75, 39, 13, 35, 16, 63], ⟨areaIndex (0, 6, 8), true, ((mkRat (42373) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [20, 16, 34, 3, 21, 69, 56], ⟨areaIndex (1, 5, 6), true, ((mkRat (127409) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [31, 16, 34, 11, 73, 69, 56], ⟨areaIndex (4, 5, 6), true, ((mkRat (70163) 500000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [20, 44, 35, 25, 78, 33, 60], ⟨areaIndex (4, 5, 9), true, ((mkRat (1319) 10000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [70, 49, 14, 40, 8, 46, 64], ⟨areaIndex (0, 7, 9), true, ((mkRat (381) 3125))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [81, 2, 13], ⟨areaIndex (0, 1, 6), true, ((mkRat (313409) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [79, 2, 15], ⟨areaIndex (0, 1, 9), true, ((mkRat (302139) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [28, 52, 84], ⟨areaIndex (0, 1, 9), false, ((mkRat (338499) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [54, 70, 10], ⟨areaIndex (3, 4, 5), false, ((mkRat (700873) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [77, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (194871) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [83, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (3179) 10000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [84, 18, 49], ⟨areaIndex (0, 7, 8), true, ((mkRat (3849) 12500))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [34, 21, 81], ⟨areaIndex (1, 3, 5), true, ((mkRat (313409) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 1, 4, 9, 3) false)) ⟨areaIndex (1, 3, 5), areaIndex (3, 5, 9), areaIndex (1, 5, 9), (mkRat (1023) 1000)⟩, [92, 65], ⟨areaIndex (1, 5, 9), true, ((mkRat (133847) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (7, 8, 4, 1, 5) true)) ⟨areaIndex (5, 7, 8), areaIndex (1, 5, 7), areaIndex (1, 7, 8), (mkRat (1023) 1000)⟩, [45, 61], ⟨areaIndex (1, 7, 8), true, ((mkRat (97919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 92, 70, 2, 89, 24, 32], ⟨areaIndex (4, 5, 8), true, ((mkRat (43333) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 92, 70, 2, 90, 25, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (172027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 21, 75, 85, 5, 19], ⟨areaIndex (3, 4, 6), true, ((mkRat (31467) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 28, 84, 86, 89, 24, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (123941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 7, false⟩, [53, 78, 14, 2, 3, 91], ⟨areaIndex (0, 5, 7), true, ((mkRat (118821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [87, 93, 15, 2, 16, 26, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (118551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [56, 37, 16, 75, 14, 35, 45], ⟨areaIndex (5, 6, 8), true, ((mkRat (99343) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [56, 37, 16, 75, 15, 36, 46], ⟨areaIndex (5, 6, 9), true, ((mkRat (114773) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [57, 76, 80, 75, 1, 19, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (54211) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [58, 95, 14, 10, 52, 72, 94], ⟨areaIndex (1, 5, 7), false, ((mkRat (657703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [104, 46, 28, 93, 51, 52], ⟨areaIndex (0, 1, 9), false, ((mkRat (665457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [88, 82, 34, 97, 5, 70], ⟨areaIndex (0, 3, 6), true, ((mkRat (156623) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [62, 43, 40, 33, 21, 103, 26], ⟨areaIndex (1, 6, 9), true, ((mkRat (60079) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [64, 101, 76, 34, 5, 10, 89], ⟨areaIndex (0, 4, 6), true, ((mkRat (170367) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [64, 101, 76, 34, 19, 23, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (115093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [64, 47, 41, 36, 19, 23, 24], ⟨areaIndex (1, 4, 9), true, ((mkRat (103341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [66, 46, 43, 96, 108, 13, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (31581) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(3, 8, 4, 1, 5), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 5, 8) false [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (1, 3, 8) true .box), ((mkRat (10242741971) 12500000000))⟩, ⟨.seed (.cost (1, 3, 5) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 5, 8) true .box), ((mkRat (607075189723) 1000000000000))⟩⟩) ⟨areaIndex (3, 5, 8), areaIndex (1, 3, 5), areaIndex (1, 3, 8), (mkRat (20164) 15625)⟩, [35, 59], ⟨areaIndex (1, 3, 8), true, ((mkRat (189381) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 106, 111], ⟨areaIndex (0, 3, 9), true, ((mkRat (375947) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [95, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (80533) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [96, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (358027) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [28, 107, 48], ⟨areaIndex (1, 6, 7), true, ((mkRat (153079) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 41, 98], ⟨areaIndex (3, 4, 8), true, ((mkRat (309941) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [34, 38, 102], ⟨areaIndex (3, 5, 9), true, ((mkRat (300773) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 7, 8⟩), [24, 3, 94, 1, 53], ⟨areaIndex (1, 4, 7), true, ((mkRat (23479) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [19, 106, 21, 5, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (127013) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [120, 70, 34, 5, 88], ⟨areaIndex (0, 3, 6), true, ((mkRat (156941) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 8⟩), [35, 21, 34, 112, 59], ⟨areaIndex (3, 6, 8), true, ((mkRat (42549) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 5, 7⟩), [34, 116, 21, 100, 68], ⟨areaIndex (3, 6, 7), true, ((mkRat (49349) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [92, 16, 34, 3, 21, 99, 56], ⟨areaIndex (1, 5, 6), true, ((mkRat (65919) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [31, 16, 34, 11, 120, 99, 56], ⟨areaIndex (4, 5, 6), true, ((mkRat (142727) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [33, 2, 115, 92, 113, 23, 54], ⟨areaIndex (1, 5, 9), true, ((mkRat (39407) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [124, 2, 13], ⟨areaIndex (0, 1, 6), true, ((mkRat (158919) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [126, 2, 15], ⟨areaIndex (0, 1, 9), true, ((mkRat (85907) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [34, 21, 124], ⟨areaIndex (1, 3, 5), true, ((mkRat (158919) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (7, 8, 4, 1, 5) true)) ⟨areaIndex (5, 7, 8), areaIndex (1, 5, 7), areaIndex (1, 7, 8), (mkRat (1023) 1000)⟩, [45, 104], ⟨areaIndex (1, 7, 8), true, ((mkRat (49813) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 129, 70, 2, 114, 24, 117], ⟨areaIndex (4, 5, 8), true, ((mkRat (22597) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 129, 70, 2, 115, 110, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (1897) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 21, 121, 127, 5, 19], ⟨areaIndex (3, 4, 6), true, ((mkRat (127077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 28, 84, 128, 114, 24, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (15661) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [105, 126, 15, 2, 16, 116, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (122789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [56, 123, 16, 121, 14, 35, 45], ⟨areaIndex (5, 6, 8), true, ((mkRat (200097) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [56, 123, 16, 121, 15, 118, 46], ⟨areaIndex (5, 6, 9), true, ((mkRat (58661) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [58, 131, 14, 10, 52, 119, 130], ⟨areaIndex (1, 5, 7), false, ((mkRat (657431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [138, 46, 28, 126, 51, 52], ⟨areaIndex (0, 1, 9), false, ((mkRat (665363) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [88, 125, 34, 133, 5, 70], ⟨areaIndex (0, 3, 6), true, ((mkRat (156959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [62, 43, 40, 33, 21, 109, 116], ⟨areaIndex (1, 6, 9), true, ((mkRat (124719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [64, 136, 122, 34, 5, 10, 114], ⟨areaIndex (0, 4, 6), true, ((mkRat (85949) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [64, 136, 122, 34, 19, 23, 24], ⟨areaIndex (1, 4, 6), true, ((mkRat (461) 4000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [66, 46, 43, 132, 142, 13, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (25347) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 140, 144], ⟨areaIndex (0, 3, 9), true, ((mkRat (188347) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [131, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (41197) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [132, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (3757) 10000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [28, 141, 48], ⟨areaIndex (1, 6, 7), true, ((mkRat (310719) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 41, 134], ⟨areaIndex (3, 4, 8), true, ((mkRat (38911) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [34, 38, 137], ⟨areaIndex (3, 5, 9), true, ((mkRat (151661) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 7, 8⟩), [24, 3, 130, 1, 53], ⟨areaIndex (1, 4, 7), true, ((mkRat (94119) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [19, 140, 21, 5, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (127081) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [152, 70, 34, 5, 88], ⟨areaIndex (0, 3, 6), true, ((mkRat (981) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 5, 7⟩), [34, 148, 21, 135, 68], ⟨areaIndex (3, 6, 7), true, ((mkRat (100743) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [129, 16, 34, 3, 21, 99, 56], ⟨areaIndex (1, 5, 6), true, ((mkRat (132357) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [33, 2, 147, 129, 145, 23, 54], ⟨areaIndex (1, 5, 9), true, ((mkRat (20623) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [156, 2, 15], ⟨areaIndex (0, 1, 9), true, ((mkRat (43873) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [34, 21, 155], ⟨areaIndex (1, 3, 5), true, ((mkRat (318357) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 3, 4, 6)), [29, 30, 152], ⟨areaIndex (2, 3, 4), true, ((mkRat (313081) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (7, 8, 4, 1, 5) true)) ⟨areaIndex (5, 7, 8), areaIndex (1, 5, 7), areaIndex (1, 7, 8), (mkRat (1023) 1000)⟩, [45, 138], ⟨areaIndex (1, 7, 8), true, ((mkRat (997) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 158, 70, 2, 146, 24, 149], ⟨areaIndex (4, 5, 8), true, ((mkRat (57403) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 158, 70, 2, 147, 110, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (98081) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 28, 84, 157, 146, 24, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (63129) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [139, 156, 15, 2, 16, 148, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (123431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [56, 154, 16, 153, 14, 35, 45], ⟨areaIndex (5, 6, 8), true, ((mkRat (100051) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [56, 154, 16, 153, 15, 150, 46], ⟨areaIndex (5, 6, 9), true, ((mkRat (5881) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [58, 161, 14, 10, 52, 151, 160], ⟨areaIndex (1, 5, 7), false, ((mkRat (328699) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [167, 46, 28, 156, 51, 52], ⟨areaIndex (0, 1, 9), false, ((mkRat (83169) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [62, 43, 40, 33, 21, 143, 148], ⟨areaIndex (1, 6, 9), true, ((mkRat (25071) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [64, 165, 122, 34, 5, 10, 146], ⟨areaIndex (0, 4, 6), true, ((mkRat (172461) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [66, 46, 43, 162, 170, 13, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (126887) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 153, 171], ⟨areaIndex (0, 3, 9), true, ((mkRat (376847) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [161, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (103903) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [162, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (191081) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [28, 169, 48], ⟨areaIndex (1, 6, 7), true, ((mkRat (62271) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 41, 163], ⟨areaIndex (3, 4, 8), true, ((mkRat (156129) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [34, 38, 166], ⟨areaIndex (3, 5, 9), true, ((mkRat (15181) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 7, 8⟩), [24, 3, 160, 1, 53], ⟨areaIndex (1, 4, 7), true, ((mkRat (5883) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 5, 7⟩), [34, 175, 21, 164, 68], ⟨areaIndex (3, 6, 7), true, ((mkRat (1263) 12500))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [158, 16, 34, 3, 21, 99, 56], ⟨areaIndex (1, 5, 6), true, ((mkRat (132417) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [33, 2, 174, 158, 172, 23, 54], ⟨areaIndex (1, 5, 9), true, ((mkRat (167277) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [181, 2, 15], ⟨areaIndex (0, 1, 9), true, ((mkRat (353277) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [34, 21, 180], ⟨areaIndex (1, 3, 5), true, ((mkRat (318417) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (7, 8, 4, 1, 5) true)) ⟨areaIndex (5, 7, 8), areaIndex (1, 5, 7), areaIndex (1, 7, 8), (mkRat (1023) 1000)⟩, [45, 167], ⟨areaIndex (1, 7, 8), true, ((mkRat (99709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 183, 70, 2, 173, 24, 176], ⟨areaIndex (4, 5, 8), true, ((mkRat (46207) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 183, 70, 2, 174, 110, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (24811) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 28, 84, 182, 173, 24, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (63319) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [168, 181, 15, 2, 16, 175, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (386) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [56, 179, 16, 153, 15, 177, 46], ⟨areaIndex (5, 6, 9), true, ((mkRat (23531) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [58, 185, 14, 10, 52, 178, 184], ⟨areaIndex (1, 5, 7), false, ((mkRat (164349) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [190, 46, 28, 181, 51, 52], ⟨areaIndex (0, 1, 9), false, ((mkRat (665351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [62, 43, 40, 33, 21, 143, 175], ⟨areaIndex (1, 6, 9), true, ((mkRat (125441) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [64, 165, 122, 34, 5, 10, 173], ⟨areaIndex (0, 4, 6), true, ((mkRat (345361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [66, 46, 43, 186, 193, 13, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (63473) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 153, 194], ⟨areaIndex (0, 3, 9), true, ((mkRat (188453) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [185, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (83407) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [186, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (48061) 125000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [28, 192, 48], ⟨areaIndex (1, 6, 7), true, ((mkRat (311441) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 41, 187], ⟨areaIndex (3, 4, 8), true, ((mkRat (156319) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [34, 38, 189], ⟨areaIndex (3, 5, 9), true, ((mkRat (60731) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 5, 7⟩), [34, 198, 21, 188, 68], ⟨areaIndex (3, 6, 7), true, ((mkRat (101081) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [183, 16, 34, 3, 21, 99, 56], ⟨areaIndex (1, 5, 6), true, ((mkRat (5297) 40000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [33, 2, 197, 183, 195, 23, 54], ⟨areaIndex (1, 5, 9), true, ((mkRat (33611) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [203, 2, 15], ⟨areaIndex (0, 1, 9), true, ((mkRat (70811) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [34, 21, 202], ⟨areaIndex (1, 3, 5), true, ((mkRat (12737) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 205, 70, 2, 196, 24, 199], ⟨areaIndex (4, 5, 8), true, ((mkRat (46317) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 205, 70, 2, 197, 110, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (199321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 28, 84, 204, 196, 24, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (126787) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [191, 203, 15, 2, 16, 198, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (30883) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [56, 201, 16, 153, 15, 200, 46], ⟨areaIndex (5, 6, 9), true, ((mkRat (117659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [62, 43, 40, 33, 21, 143, 198], ⟨areaIndex (1, 6, 9), true, ((mkRat (125453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [64, 165, 122, 34, 5, 10, 196], ⟨areaIndex (0, 4, 6), true, ((mkRat (86383) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [66, 46, 43, 207, 212, 13, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (126969) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 153, 213], ⟨areaIndex (0, 3, 9), true, ((mkRat (376929) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [206, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (83517) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [207, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (385321) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [28, 211, 48], ⟨areaIndex (1, 6, 7), true, ((mkRat (311453) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 41, 208], ⟨areaIndex (3, 4, 8), true, ((mkRat (312787) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [34, 38, 210], ⟨areaIndex (3, 5, 9), true, ((mkRat (303659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 5, 7⟩), [34, 217, 21, 209, 68], ⟨areaIndex (3, 6, 7), true, ((mkRat (101087) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [33, 2, 216, 205, 214, 23, 54], ⟨areaIndex (1, 5, 9), true, ((mkRat (168329) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [221, 2, 15], ⟨areaIndex (0, 1, 9), true, ((mkRat (354329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 205, 70, 2, 215, 24, 218], ⟨areaIndex (4, 5, 8), true, ((mkRat (231797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 205, 70, 2, 216, 110, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (99809) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 28, 84, 222, 215, 24, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (31711) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [191, 221, 15, 2, 16, 217, 48], ⟨areaIndex (5, 6, 7), true, ((mkRat (61767) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [56, 220, 16, 153, 15, 219, 46], ⟨areaIndex (5, 6, 9), true, ((mkRat (5883) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [64, 165, 122, 34, 5, 10, 215], ⟨areaIndex (0, 4, 6), true, ((mkRat (345599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [66, 46, 43, 224, 228, 13, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (63489) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 153, 229], ⟨areaIndex (0, 3, 9), true, ((mkRat (188469) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [223, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (417797) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [224, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (192809) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 41, 225], ⟨areaIndex (3, 4, 8), true, ((mkRat (78211) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [34, 220, 226], ⟨areaIndex (3, 5, 7), true, ((mkRat (317621) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [34, 38, 227], ⟨areaIndex (3, 5, 9), true, ((mkRat (15183) 50000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [33, 2, 232, 205, 230, 23, 54], ⟨areaIndex (1, 5, 9), true, ((mkRat (6737) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [236, 2, 15], ⟨areaIndex (0, 1, 9), true, ((mkRat (14177) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 205, 70, 2, 231, 24, 233], ⟨areaIndex (4, 5, 8), true, ((mkRat (231879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 205, 70, 2, 232, 110, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (49931) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 28, 84, 237, 231, 24, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (63433) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [64, 165, 122, 34, 5, 10, 231], ⟨areaIndex (0, 4, 6), true, ((mkRat (43203) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [66, 46, 43, 239, 241, 13, 16], ⟨areaIndex (0, 6, 9), true, ((mkRat (126981) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [38, 153, 242], ⟨areaIndex (0, 3, 9), true, ((mkRat (376941) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [238, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (417879) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [239, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (96431) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 41, 240], ⟨areaIndex (3, 4, 8), true, ((mkRat (156433) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [33, 2, 245, 205, 243, 23, 54], ⟨areaIndex (1, 5, 9), true, ((mkRat (8423) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [247, 2, 15], ⟨areaIndex (0, 1, 9), true, ((mkRat (17723) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 205, 70, 2, 244, 24, 246], ⟨areaIndex (4, 5, 8), true, ((mkRat (23191) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 205, 70, 2, 245, 110, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (99881) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [52, 28, 84, 248, 244, 24, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (203) 1600))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [249, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (41791) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [250, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (192881) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 41, 251], ⟨areaIndex (3, 4, 8), true, ((mkRat (2503) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [50, 205, 70, 2, 252, 24, 254], ⟨areaIndex (4, 5, 8), true, ((mkRat (115961) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [50, 205, 70, 2, 253, 110, 33], ⟨areaIndex (4, 5, 9), true, ((mkRat (6243) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [255, 10, 14], ⟨areaIndex (0, 4, 8), true, ((mkRat (208961) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [256, 10, 15], ⟨areaIndex (0, 4, 9), true, ((mkRat (24111) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [64, 165, 122, 34, 5, 10, 257], ⟨areaIndex (0, 4, 6), true, ((mkRat (345639) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 3 (0, 1, 7) false, [((mkRat (-347) 500), []), (1, [0, 8])]⟩,
    ⟨.endpoint 257 (0, 4, 8) false, [((mkRat (-208961) 500000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 159 (2, 3, 4) true, [((mkRat (686919) 1000000), []), (-1, [1]), (1, [1, 2]), (-1, [2, 3])]⟩,
    ⟨.endpoint 42 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 24 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 234 (3, 5, 7) false, [((mkRat (-317621) 1000000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 41 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 34 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 10 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 14 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 21 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 28 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 259 (0, 4, 6) false, [((mkRat (-345639) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 258 (0, 4, 9) false, [((mkRat (-24111) 62500), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 205 (1, 3, 5) false, [((mkRat (-12737) 40000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 35 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 235 (3, 5, 9) false, [((mkRat (-15183) 50000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 122 (3, 6, 8) false, [((mkRat (-42549) 250000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.endpoint 39 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 1, true, ((mkRat (8751) 20000))⟩,
    ⟨1, 8, true, ((mkRat (389049) 500000))⟩,
    ⟨2, 10, true, ((mkRat (51289) 100000))⟩,
    ⟨3, 3, true, ((mkRat (104269) 1000000))⟩,
    ⟨4, 1, false, ((mkRat (844187) 1000000))⟩,
    ⟨5, 9, false, ((mkRat (109999) 125000))⟩,
    ⟨6, 0, false, ((mkRat (445949) 500000))⟩,
    ⟨7, 9, true, ((mkRat (234781) 500000))⟩,
    ⟨8, 12, false, ((mkRat (846123) 1000000))⟩,
    ⟨9, 7, true, ((mkRat (60703) 250000))⟩,
    ⟨10, 4, true, ((mkRat (116623) 1000000))⟩,
    ⟨11, 5, true, ((mkRat (226683) 1000000))⟩,
    ⟨12, 7, false, ((mkRat (68599) 125000))⟩,
    ⟨13, 13, false, ((mkRat (396863) 500000))⟩,
    ⟨14, 6, true, ((mkRat (92739) 250000))⟩,
    ⟨15, 12, true, ((mkRat (87037) 200000))⟩,
    ⟨16, 5, false, ((mkRat (247123) 500000))⟩,
    ⟨17, 2, false, ((mkRat (21243) 100000))⟩,
    ⟨17, 4, false, ((mkRat (204353) 1000000))⟩,
    ⟨17, 11, true, ((mkRat (911617) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (474113) 1000000))⟩,
    ⟨19, 6, false, ((mkRat (39537) 50000))⟩,
    ⟨0, 1, true, ((mkRat (437791) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (22033) 200000))⟩,
    ⟨1, 8, true, ((mkRat (155623) 200000))⟩,
    ⟨2, 10, true, ((mkRat (20519) 40000))⟩,
    ⟨4, 1, false, ((mkRat (844077) 1000000))⟩,
    ⟨20, 10, false, ((mkRat (439597) 500000))⟩,
    ⟨6, 0, false, ((mkRat (891881) 1000000))⟩,
    ⟨7, 9, true, ((mkRat (234859) 500000))⟩,
    ⟨8, 12, false, ((mkRat (211519) 250000))⟩,
    ⟨9, 7, true, ((mkRat (60761) 250000))⟩,
    ⟨10, 4, true, ((mkRat (29159) 250000))⟩,
    ⟨11, 5, true, ((mkRat (56679) 250000))⟩,
    ⟨12, 7, false, ((mkRat (109367) 200000))⟩,
    ⟨13, 13, false, ((mkRat (198427) 250000))⟩,
    ⟨14, 6, true, ((mkRat (18549) 50000))⟩,
    ⟨15, 12, true, ((mkRat (435211) 1000000))⟩,
    ⟨16, 5, false, ((mkRat (7722) 15625))⟩,
    ⟨17, 2, false, ((mkRat (212411) 1000000))⟩,
    ⟨17, 4, false, ((mkRat (204257) 1000000))⟩,
    ⟨17, 11, true, ((mkRat (911737) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (474227) 1000000))⟩,
    ⟨19, 6, false, ((mkRat (395347) 500000))⟩,
    ⟨21, 3, false, ((mkRat (195447) 500000))⟩,
    ⟨0, 1, true, ((mkRat (43783) 100000))⟩,
    ⟨0, 2, true, ((mkRat (110179) 1000000))⟩,
    ⟨1, 8, true, ((mkRat (77813) 100000))⟩,
    ⟨2, 10, true, ((mkRat (512987) 1000000))⟩,
    ⟨4, 1, false, ((mkRat (844059) 1000000))⟩,
    ⟨6, 0, false, ((mkRat (178373) 200000))⟩,
    ⟨7, 9, true, ((mkRat (469737) 1000000))⟩,
    ⟨8, 12, false, ((mkRat (42303) 50000))⟩,
    ⟨9, 7, true, ((mkRat (24307) 100000))⟩,
    ⟨11, 5, true, ((mkRat (226731) 1000000))⟩,
    ⟨12, 7, false, ((mkRat (273401) 500000))⟩,
    ⟨13, 13, false, ((mkRat (396849) 500000))⟩,
    ⟨15, 12, true, ((mkRat (435223) 1000000))⟩,
    ⟨16, 5, false, ((mkRat (30887) 62500))⟩,
    ⟨17, 4, false, ((mkRat (40849) 200000))⟩,
    ⟨17, 11, true, ((mkRat (911751) 1000000))⟩,
    ⟨18, 13, true, ((mkRat (118561) 250000))⟩],
    [((mkRat (347) 500), (mkRat (178373) 200000)), ((mkRat (43783) 100000), (mkRat (844059) 1000000)), ((mkRat (110179) 1000000), (mkRat (212411) 1000000)), ((mkRat (104269) 1000000), (mkRat (195447) 500000)), ((mkRat (29159) 250000), (mkRat (40849) 200000)), ((mkRat (226731) 1000000), (mkRat (30887) 62500)), ((mkRat (18549) 50000), (mkRat (395347) 500000)), ((mkRat (24307) 100000), (mkRat (273401) 500000)), ((mkRat (77813) 100000), 1), ((mkRat (469737) 1000000), (mkRat (109999) 125000)), ((mkRat (512987) 1000000), (mkRat (439597) 500000)), ((mkRat (911751) 1000000), 1), ((mkRat (435223) 1000000), (mkRat (42303) 50000)), ((mkRat (118561) 250000), (mkRat (396849) 500000))]⟩⟩

def bittt_node_rmmppppmmmmpppmmmmStage0Input : Box := [((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (496059) 1000000)), ((mkRat (183829) 500000), (mkRat (792861) 1000000)), ((mkRat (237893) 1000000), (mkRat (137437) 250000)), ((mkRat (388683) 500000), 1), ((mkRat (9259) 20000), (mkRat (880161) 1000000)), ((mkRat (511561) 1000000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (108471) 250000), (mkRat (211857) 250000)), ((mkRat (234323) 500000), (mkRat (794297) 1000000))]

def bittt_node_rmmppppmmmmpppmmmmStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))

def bittt_node_rmmppppmmmmpppmmmmStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmmmStage0Facts1 : List SFact := bittt_node_rmmppppmmmmpppmmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmStage0Facts0
theorem bittt_node_rmmppppmmmmpppmmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts0 bittt_node_rmmppppmmmmpppmmmmStage0SignData1 = some bittt_node_rmmppppmmmmpppmmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmmmStage0Facts2 : List SFact := bittt_node_rmmppppmmmmpppmmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmStage0Facts1
theorem bittt_node_rmmppppmmmmpppmmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts1 bittt_node_rmmppppmmmmpppmmmmStage0SignData2 = some bittt_node_rmmppppmmmmpppmmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmmmStage0Facts3 : List SFact := bittt_node_rmmppppmmmmpppmmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmStage0Facts2
theorem bittt_node_rmmppppmmmmpppmmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts2 bittt_node_rmmppppmmmmpppmmmmStage0SignData3 = some bittt_node_rmmppppmmmmpppmmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmmmStage0Facts4 : List SFact := bittt_node_rmmppppmmmmpppmmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmStage0Facts3
theorem bittt_node_rmmppppmmmmpppmmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts3 bittt_node_rmmppppmmmmpppmmmmStage0SignData4 = some bittt_node_rmmppppmmmmpppmmmmStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmStage0SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmStage0.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppmmmmStage0Facts5 : List SFact := bittt_node_rmmppppmmmmpppmmmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmStage0Facts4
theorem bittt_node_rmmppppmmmmpppmmmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts4 bittt_node_rmmppppmmmmpppmmmmStage0SignData5 = some bittt_node_rmmppppmmmmpppmmmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts0 bittt_node_rmmppppmmmmpppmmmmStage0.signs = some bittt_node_rmmppppmmmmpppmmmmStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmStage0SignData1 ++ (bittt_node_rmmppppmmmmpppmmmmStage0SignData2 ++ (bittt_node_rmmppppmmmmpppmmmmStage0SignData3 ++ (bittt_node_rmmppppmmmmpppmmmmStage0SignData4 ++ (bittt_node_rmmppppmmmmpppmmmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts0 steps = some bittt_node_rmmppppmmmmpppmmmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmStage0Signs4_checked (bittt_node_rmmppppmmmmpppmmmmStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmmmStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Seeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Seeds8_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmStage0.area.seeds (64,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Seeds_checked : bittt_node_rmmppppmmmmpppmmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmStage0Seeds0_checked, bittt_node_rmmppppmmmmpppmmmmStage0Seeds1_checked, bittt_node_rmmppppmmmmpppmmmmStage0Seeds2_checked, bittt_node_rmmppppmmmmpppmmmmStage0Seeds3_checked, bittt_node_rmmppppmmmmpppmmmmStage0Seeds4_checked, bittt_node_rmmppppmmmmpppmmmmStage0Seeds5_checked, bittt_node_rmmppppmmmmpppmmmmStage0Seeds6_checked, bittt_node_rmmppppmmmmpppmmmmStage0Seeds7_checked, bittt_node_rmmppppmmmmpppmmmmStage0Seeds8_checked]

def bittt_node_rmmppppmmmmpppmmmmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (915969524779) 1000000000000))⟩,
    ⟨35, true, ((mkRat (181114914193) 1000000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (718891292591) 1000000000000))⟩,
    ⟨39, true, ((mkRat (72088711393) 250000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (178077649183) 1000000000000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (361253060927) 1000000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (279) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (357484048043) 1000000000000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (446379) 500000))⟩,
    ⟨15, false, ((mkRat (93318654603) 500000000000))⟩,
    ⟨17, false, ((mkRat (446379) 500000))⟩,
    ⟨18, false, ((mkRat (392884494261) 500000000000))⟩,
    ⟨23, false, ((mkRat (94967578629) 500000000000))⟩,
    ⟨34, false, ((mkRat (989148819439) 1000000000000))⟩,
    ⟨35, false, ((mkRat (96784766469) 200000000000))⟩,
    ⟨37, false, ((mkRat (399591780573) 500000000000))⟩,
    ⟨38, false, ((mkRat (946711202191) 1000000000000))⟩,
    ⟨48, false, ((mkRat (392883338663) 500000000000))⟩,
    ⟨135, false, ((mkRat (117589716907) 200000000000))⟩,
    ⟨138, false, ((mkRat (825145063129) 1000000000000))⟩,
    ⟨157, false, ((mkRat (133139702497) 200000000000))⟩,
    ⟨347, false, ((mkRat (86894711169) 125000000000))⟩,
    ⟨357, false, ((mkRat (17139820299) 25000000000))⟩,
    ⟨358, false, ((mkRat (97114964239) 125000000000))⟩,
    ⟨457, false, ((mkRat (346130778767) 500000000000))⟩,
    ⟨345, false, ((mkRat (357517) 500000))⟩,
    ⟨156, false, ((mkRat (401949) 1000000))⟩,
    ⟨359, false, ((mkRat (14773) 25000))⟩,
    ⟨35, true, ((mkRat (38699) 200000))⟩,
    ⟨48, true, ((mkRat (62837) 200000))⟩,
    ⟨57, true, ((mkRat (2879) 25000))⟩,
    ⟨147, true, ((mkRat (18629) 200000))⟩,
    ⟨346, true, ((mkRat (7123) 62500))⟩,
    ⟨139, true, ((mkRat (58581) 500000))⟩,
    ⟨36, true, ((mkRat (5999) 40000))⟩,
    ⟨368, true, ((mkRat (41729) 250000))⟩,
    ⟨458, true, ((mkRat (202073) 1000000))⟩,
    ⟨158, true, ((mkRat (93917) 500000))⟩,
    ⟨159, true, ((mkRat (57971) 500000))⟩,
    ⟨68, true, ((mkRat (167787) 1000000))⟩,
    ⟨156, true, ((mkRat (126627) 1000000))⟩,
    ⟨456, true, ((mkRat (69391) 500000))⟩,
    ⟨459, true, ((mkRat (65417) 500000))⟩,
    ⟨79, true, ((mkRat (30087) 250000))⟩,
    ⟨16, true, ((mkRat (312627) 1000000))⟩,
    ⟨19, true, ((mkRat (150971) 500000))⟩,
    ⟨19, false, ((mkRat (67941) 100000))⟩,
    ⟨345, false, ((mkRat (351327) 500000))⟩,
    ⟨48, true, ((mkRat (388073) 1000000))⟩,
    ⟨49, true, ((mkRat (158417) 500000))⟩,
    ⟨78, true, ((mkRat (76587) 250000))⟩,
    ⟨135, true, ((mkRat (312627) 1000000))⟩,
    ⟨159, true, ((mkRat (66021) 500000))⟩,
    ⟨178, true, ((mkRat (19489) 200000))⟩,
    ⟨345, true, ((mkRat (359351) 1000000))⟩,
    ⟨458, true, ((mkRat (26963) 125000))⟩,
    ⟨459, true, ((mkRat (85691) 500000))⟩,
    ⟨346, true, ((mkRat (125333) 1000000))⟩,
    ⟨489, true, ((mkRat (61869) 500000))⟩,
    ⟨57, true, ((mkRat (29599) 250000))⟩,
    ⟨567, true, ((mkRat (5923) 50000))⟩,
    ⟨568, true, ((mkRat (98921) 500000))⟩,
    ⟨569, true, ((mkRat (28661) 250000))⟩,
    ⟨146, true, ((mkRat (54039) 500000))⟩,
    ⟨157, false, ((mkRat (5271) 8000))⟩,
    ⟨19, false, ((mkRat (667077) 1000000))⟩,
    ⟨36, true, ((mkRat (155747) 1000000))⟩,
    ⟨169, true, ((mkRat (1199) 10000))⟩,
    ⟨46, true, ((mkRat (337889) 1000000))⟩,
    ⟨146, true, ((mkRat (14333) 125000))⟩,
    ⟨149, true, ((mkRat (6449) 62500))⟩,
    ⟨69, true, ((mkRat (62949) 500000))⟩,
    ⟨138, true, ((mkRat (188907) 500000))⟩,
    ⟨39, true, ((mkRat (74929) 200000))⟩,
    ⟨48, true, ((mkRat (50213) 125000))⟩,
    ⟨49, true, ((mkRat (178691) 500000))⟩,
    ⟨167, true, ((mkRat (3059) 10000))⟩,
    ⟨348, true, ((mkRat (154869) 500000))⟩,
    ⟨359, true, ((mkRat (75161) 250000))⟩,
    ⟨147, true, ((mkRat (93671) 1000000))⟩,
    ⟨346, true, ((mkRat (31621) 250000))⟩,
    ⟨139, true, ((mkRat (132697) 1000000))⟩,
    ⟨36, true, ((mkRat (4877) 31250))⟩,
    ⟨368, true, ((mkRat (2649) 15625))⟩,
    ⟨367, true, ((mkRat (19637) 200000))⟩,
    ⟨156, true, ((mkRat (130917) 1000000))⟩,
    ⟨456, true, ((mkRat (28263) 200000))⟩,
    ⟨159, true, ((mkRat (156921) 1000000))⟩,
    ⟨16, true, ((mkRat (316917) 1000000))⟩,
    ⟨19, true, ((mkRat (342921) 1000000))⟩,
    ⟨135, true, ((mkRat (316917) 1000000))⟩,
    ⟨137, true, ((mkRat (318697) 1000000))⟩,
    ⟨357, true, ((mkRat (61929) 200000))⟩,
    ⟨178, true, ((mkRat (49653) 500000))⟩,
    ⟨458, true, ((mkRat (225163) 1000000))⟩,
    ⟨459, true, ((mkRat (189059) 1000000))⟩,
    ⟨346, true, ((mkRat (126547) 1000000))⟩,
    ⟨489, true, ((mkRat (62579) 500000))⟩,
    ⟨567, true, ((mkRat (122681) 1000000))⟩,
    ⟨568, true, ((mkRat (199259) 1000000))⟩,
    ⟨569, true, ((mkRat (117163) 1000000))⟩,
    ⟨157, false, ((mkRat (20581) 31250))⟩,
    ⟨367, true, ((mkRat (99389) 1000000))⟩,
    ⟨19, false, ((mkRat (33349) 50000))⟩,
    ⟨36, true, ((mkRat (156081) 1000000))⟩,
    ⟨169, true, ((mkRat (6219) 50000))⟩,
    ⟨46, true, ((mkRat (170511) 500000))⟩,
    ⟨146, true, ((mkRat (5741) 50000))⟩,
    ⟨69, true, ((mkRat (126319) 1000000))⟩,
    ⟨39, true, ((mkRat (1877) 5000))⟩,
    ⟨48, true, ((mkRat (411163) 1000000))⟩,
    ⟨49, true, ((mkRat (375059) 1000000))⟩,
    ⟨167, true, ((mkRat (15519) 50000))⟩,
    ⟨348, true, ((mkRat (155579) 500000))⟩,
    ⟨357, true, ((mkRat (31507) 100000))⟩,
    ⟨359, true, ((mkRat (303163) 1000000))⟩,
    ⟨147, true, ((mkRat (23473) 250000))⟩,
    ⟨346, true, ((mkRat (126551) 1000000))⟩,
    ⟨139, true, ((mkRat (132833) 1000000))⟩,
    ⟨36, true, ((mkRat (78041) 500000))⟩,
    ⟨367, true, ((mkRat (100247) 1000000))⟩,
    ⟨156, true, ((mkRat (16427) 125000))⟩,
    ⟨159, true, ((mkRat (32841) 200000))⟩,
    ⟨19, true, ((mkRat (70041) 200000))⟩,
    ⟨135, true, ((mkRat (39677) 125000))⟩,
    ⟨137, true, ((mkRat (318833) 1000000))⟩,
    ⟨234, true, ((mkRat (312551) 1000000))⟩,
    ⟨357, true, ((mkRat (39491) 125000))⟩,
    ⟨178, true, ((mkRat (12423) 125000))⟩,
    ⟨458, true, ((mkRat (228847) 1000000))⟩,
    ⟨459, true, ((mkRat (48873) 250000))⟩,
    ⟨489, true, ((mkRat (126143) 1000000))⟩,
    ⟨567, true, ((mkRat (12331) 100000))⟩,
    ⟨568, true, ((mkRat (199263) 1000000))⟩,
    ⟨569, true, ((mkRat (7341) 62500))⟩,
    ⟨157, false, ((mkRat (658557) 1000000))⟩,
    ⟨367, true, ((mkRat (25101) 250000))⟩,
    ⟨19, false, ((mkRat (83371) 125000))⟩,
    ⟨169, true, ((mkRat (1) 8))⟩,
    ⟨46, true, ((mkRat (171079) 500000))⟩,
    ⟨69, true, ((mkRat (15809) 125000))⟩,
    ⟨39, true, ((mkRat (187777) 500000))⟩,
    ⟨48, true, ((mkRat (414847) 1000000))⟩,
    ⟨49, true, ((mkRat (95373) 250000))⟩,
    ⟨167, true, ((mkRat (311) 1000))⟩,
    ⟨348, true, ((mkRat (312143) 1000000))⟩,
    ⟨357, true, ((mkRat (158357) 500000))⟩,
    ⟨359, true, ((mkRat (9483) 31250))⟩,
    ⟨139, true, ((mkRat (132861) 1000000))⟩,
    ⟨367, true, ((mkRat (6283) 62500))⟩,
    ⟨156, true, ((mkRat (65737) 500000))⟩,
    ⟨159, true, ((mkRat (166473) 1000000))⟩,
    ⟨19, true, ((mkRat (352473) 1000000))⟩,
    ⟨24, false, ((mkRat (866533) 1000000))⟩,
    ⟨135, true, ((mkRat (158737) 500000))⟩,
    ⟨137, true, ((mkRat (318861) 1000000))⟩,
    ⟨357, true, ((mkRat (158419) 500000))⟩,
    ⟨458, true, ((mkRat (5757) 25000))⟩,
    ⟨459, true, ((mkRat (98899) 500000))⟩,
    ⟨489, true, ((mkRat (126527) 1000000))⟩,
    ⟨567, true, ((mkRat (123397) 1000000))⟩,
    ⟨569, true, ((mkRat (11749) 100000))⟩,
    ⟨367, true, ((mkRat (100553) 1000000))⟩,
    ⟨169, true, ((mkRat (125083) 1000000))⟩,
    ⟨46, true, ((mkRat (342599) 1000000))⟩,
    ⟨69, true, ((mkRat (126531) 1000000))⟩,
    ⟨39, true, ((mkRat (375613) 1000000))⟩,
    ⟨48, true, ((mkRat (10407) 25000))⟩,
    ⟨49, true, ((mkRat (191899) 500000))⟩,
    ⟨167, true, ((mkRat (311083) 1000000))⟩,
    ⟨348, true, ((mkRat (312527) 1000000))⟩,
    ⟨357, true, ((mkRat (6339) 20000))⟩,
    ⟨359, true, ((mkRat (30349) 100000))⟩,
    ⟨139, true, ((mkRat (16609) 125000))⟩,
    ⟨367, true, ((mkRat (10057) 100000))⟩,
    ⟨156, true, ((mkRat (131481) 1000000))⟩,
    ⟨159, true, ((mkRat (167241) 1000000))⟩,
    ⟨19, true, ((mkRat (353241) 1000000))⟩,
    ⟨135, true, ((mkRat (317481) 1000000))⟩,
    ⟨137, true, ((mkRat (39859) 125000))⟩,
    ⟨357, true, ((mkRat (316967) 1000000))⟩,
    ⟨458, true, ((mkRat (14427) 62500))⟩,
    ⟨459, true, ((mkRat (9931) 50000))⟩,
    ⟨489, true, ((mkRat (31669) 250000))⟩,
    ⟨567, true, ((mkRat (7713) 62500))⟩,
    ⟨569, true, ((mkRat (58747) 500000))⟩,
    ⟨367, true, ((mkRat (4023) 40000))⟩,
    ⟨169, true, ((mkRat (62547) 500000))⟩,
    ⟨46, true, ((mkRat (342771) 1000000))⟩,
    ⟨69, true, ((mkRat (63277) 500000))⟩,
    ⟨39, true, ((mkRat (93909) 250000))⟩,
    ⟨48, true, ((mkRat (6513) 15625))⟩,
    ⟨49, true, ((mkRat (19231) 50000))⟩,
    ⟨167, true, ((mkRat (155547) 500000))⟩,
    ⟨348, true, ((mkRat (78169) 250000))⟩,
    ⟨357, true, ((mkRat (316983) 1000000))⟩,
    ⟨359, true, ((mkRat (151747) 500000))⟩,
    ⟨139, true, ((mkRat (33219) 250000))⟩,
    ⟨367, true, ((mkRat (100577) 1000000))⟩,
    ⟨156, true, ((mkRat (65741) 500000))⟩,
    ⟨159, true, ((mkRat (16751) 100000))⟩,
    ⟨19, true, ((mkRat (35351) 100000))⟩,
    ⟨135, true, ((mkRat (158741) 500000))⟩,
    ⟨137, true, ((mkRat (79719) 250000))⟩,
    ⟨357, true, ((mkRat (63397) 200000))⟩,
    ⟨458, true, ((mkRat (57761) 250000))⟩,
    ⟨459, true, ((mkRat (3108) 15625))⟩,
    ⟨489, true, ((mkRat (63367) 500000))⟩,
    ⟨567, true, ((mkRat (12341) 100000))⟩,
    ⟨367, true, ((mkRat (50289) 500000))⟩,
    ⟨46, true, ((mkRat (342837) 1000000))⟩,
    ⟨69, true, ((mkRat (126563) 1000000))⟩,
    ⟨39, true, ((mkRat (75129) 200000))⟩,
    ⟨48, true, ((mkRat (104261) 250000))⟩,
    ⟨49, true, ((mkRat (24057) 62500))⟩,
    ⟨348, true, ((mkRat (156367) 500000))⟩,
    ⟨357, true, ((mkRat (79247) 250000))⟩,
    ⟨367, true, ((mkRat (100579) 1000000))⟩,
    ⟨159, true, ((mkRat (33521) 200000))⟩,
    ⟨19, true, ((mkRat (70721) 200000))⟩,
    ⟨357, true, ((mkRat (316989) 1000000))⟩,
    ⟨458, true, ((mkRat (115563) 500000))⟩,
    ⟨459, true, ((mkRat (24877) 125000))⟩,
    ⟨489, true, ((mkRat (31689) 250000))⟩,
    ⟨46, true, ((mkRat (171431) 500000))⟩,
    ⟨69, true, ((mkRat (126567) 1000000))⟩,
    ⟨39, true, ((mkRat (375649) 1000000))⟩,
    ⟨48, true, ((mkRat (208563) 500000))⟩,
    ⟨49, true, ((mkRat (48127) 125000))⟩,
    ⟨348, true, ((mkRat (78189) 250000))⟩,
    ⟨159, true, ((mkRat (167639) 1000000))⟩,
    ⟨19, true, ((mkRat (353639) 1000000))⟩,
    ⟨458, true, ((mkRat (231157) 1000000))⟩,
    ⟨459, true, ((mkRat (199053) 1000000))⟩,
    ⟨489, true, ((mkRat (31691) 250000))⟩,
    ⟨48, true, ((mkRat (417157) 1000000))⟩,
    ⟨49, true, ((mkRat (385053) 1000000))⟩,
    ⟨348, true, ((mkRat (78191) 250000))⟩,
    ⟨458, true, ((mkRat (231169) 1000000))⟩,
    ⟨459, true, ((mkRat (99533) 500000))⟩,
    ⟨48, true, ((mkRat (417169) 1000000))⟩,
    ⟨49, true, ((mkRat (192533) 500000))⟩,
    ⟨46, true, ((mkRat (342877) 1000000))⟩]
theorem bittt_node_rmmppppmmmmpppmmmmStage0Records_eq : bittt_node_rmmppppmmmmpppmmmmStage0Records = bittt_node_rmmppppmmmmpppmmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmmmmStage0Area0_checked :
    bittt_node_rmmppppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Area1_checked :
    bittt_node_rmmppppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Area2_checked :
    bittt_node_rmmppppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Area3_checked :
    bittt_node_rmmppppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Area4_checked :
    bittt_node_rmmppppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Area5_checked :
    bittt_node_rmmppppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Area6_checked :
    bittt_node_rmmppppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Area7_checked :
    bittt_node_rmmppppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Area8_checked :
    bittt_node_rmmppppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Area9_checked :
    bittt_node_rmmppppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Area10_checked :
    bittt_node_rmmppppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Area11_checked :
    bittt_node_rmmppppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Area12_checked :
    bittt_node_rmmppppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Area13_checked :
    bittt_node_rmmppppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Area14_checked :
    bittt_node_rmmppppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Area15_checked :
    bittt_node_rmmppppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Area16_checked :
    bittt_node_rmmppppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Area17_checked :
    bittt_node_rmmppppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Area18_checked :
    bittt_node_rmmppppmmmmpppmmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmStage0Records (216,2) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Area_checked :
    bittt_node_rmmppppmmmmpppmmmmStage0.area.check .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 2)] bittt_node_rmmppppmmmmpppmmmmStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmStage0Area0_checked, bittt_node_rmmppppmmmmpppmmmmStage0Area1_checked, bittt_node_rmmppppmmmmpppmmmmStage0Area2_checked, bittt_node_rmmppppmmmmpppmmmmStage0Area3_checked, bittt_node_rmmppppmmmmpppmmmmStage0Area4_checked, bittt_node_rmmppppmmmmpppmmmmStage0Area5_checked, bittt_node_rmmppppmmmmpppmmmmStage0Area6_checked, bittt_node_rmmppppmmmmpppmmmmStage0Area7_checked, bittt_node_rmmppppmmmmpppmmmmStage0Area8_checked, bittt_node_rmmppppmmmmpppmmmmStage0Area9_checked, bittt_node_rmmppppmmmmpppmmmmStage0Area10_checked, bittt_node_rmmppppmmmmpppmmmmStage0Area11_checked, bittt_node_rmmppppmmmmpppmmmmStage0Area12_checked, bittt_node_rmmppppmmmmpppmmmmStage0Area13_checked, bittt_node_rmmppppmmmmpppmmmmStage0Area14_checked, bittt_node_rmmppppmmmmpppmmmmStage0Area15_checked, bittt_node_rmmppppmmmmpppmmmmStage0Area16_checked, bittt_node_rmmppppmmmmpppmmmmStage0Area17_checked, bittt_node_rmmppppmmmmpppmmmmStage0Area18_checked]

theorem bittt_node_rmmppppmmmmpppmmmmStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Factors2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Factors_checked : bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmStage0Factors0_checked, bittt_node_rmmppppmmmmpppmmmmStage0Factors1_checked, bittt_node_rmmppppmmmmpppmmmmStage0Factors2_checked]

def bittt_node_rmmppppmmmmpppmmmmStage0CutData1 : List Cut := (bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppmmmmStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (845079) 1000000)), ((mkRat (3439) 31250), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (496059) 1000000)), ((mkRat (183829) 500000), (mkRat (792861) 1000000)), ((mkRat (237893) 1000000), (mkRat (137437) 250000)), ((mkRat (388683) 500000), 1), ((mkRat (9259) 20000), (mkRat (880011) 1000000)), ((mkRat (511561) 1000000), (mkRat (879239) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (108471) 250000), (mkRat (211857) 250000)), ((mkRat (234323) 500000), (mkRat (794297) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0CutData1 = some bittt_node_rmmppppmmmmpppmmmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmStage0CutData2 : List Cut := (bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmpppmmmmStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (7141) 8000)), ((mkRat (43713) 100000), (mkRat (845079) 1000000)), ((mkRat (3439) 31250), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (225833) 1000000), (mkRat (496059) 1000000)), ((mkRat (183829) 500000), (mkRat (792861) 1000000)), ((mkRat (303) 1250), (mkRat (137437) 250000)), ((mkRat (388683) 500000), 1), ((mkRat (468833) 1000000), (mkRat (880011) 1000000)), ((mkRat (511561) 1000000), (mkRat (879239) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (108471) 250000), (mkRat (846841) 1000000)), ((mkRat (234323) 500000), (mkRat (794297) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmmStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmStage0CutBox1 bittt_node_rmmppppmmmmpppmmmmStage0CutData2 = some bittt_node_rmmppppmmmmpppmmmmStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmStage0CutData3 : List Cut := (bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmpppmmmmStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (7141) 8000)), ((mkRat (43713) 100000), (mkRat (845079) 1000000)), ((mkRat (3439) 31250), (mkRat (212697) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (225833) 1000000), (mkRat (247971) 500000)), ((mkRat (368127) 1000000), (mkRat (792861) 1000000)), ((mkRat (303) 1250), (mkRat (17177) 31250)), ((mkRat (388683) 500000), 1), ((mkRat (468833) 1000000), (mkRat (880011) 1000000)), ((mkRat (511561) 1000000), (mkRat (879239) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (108471) 250000), (mkRat (846841) 1000000)), ((mkRat (234323) 500000), (mkRat (99269) 125000))]
theorem bittt_node_rmmppppmmmmpppmmmmStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmStage0CutBox2 bittt_node_rmmppppmmmmpppmmmmStage0CutData3 = some bittt_node_rmmppppmmmmpppmmmmStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmStage0CutData4 : List Cut := (bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmpppmmmmStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (7141) 8000)), ((mkRat (43713) 100000), (mkRat (845079) 1000000)), ((mkRat (3439) 31250), (mkRat (212697) 1000000)), ((mkRat (104169) 1000000), (mkRat (195487) 500000)), ((mkRat (23299) 200000), (mkRat (25559) 125000)), ((mkRat (225833) 1000000), (mkRat (247971) 500000)), ((mkRat (368127) 1000000), (mkRat (791541) 1000000)), ((mkRat (303) 1250), (mkRat (17177) 31250)), ((mkRat (388683) 500000), 1), ((mkRat (468833) 1000000), (mkRat (880011) 1000000)), ((mkRat (511561) 1000000), (mkRat (879239) 1000000)), ((mkRat (911381) 1000000), 1), ((mkRat (108471) 250000), (mkRat (846841) 1000000)), ((mkRat (473631) 1000000), (mkRat (99269) 125000))]
theorem bittt_node_rmmppppmmmmpppmmmmStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmStage0CutBox3 bittt_node_rmmppppmmmmpppmmmmStage0CutData4 = some bittt_node_rmmppppmmmmpppmmmmStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmStage0CutData5 : List Cut := (bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmpppmmmmStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (7141) 8000)), ((mkRat (437241) 1000000), (mkRat (845079) 1000000)), ((mkRat (3439) 31250), (mkRat (212697) 1000000)), ((mkRat (104187) 1000000), (mkRat (195487) 500000)), ((mkRat (23299) 200000), (mkRat (25559) 125000)), ((mkRat (225833) 1000000), (mkRat (247971) 500000)), ((mkRat (368127) 1000000), (mkRat (791541) 1000000)), ((mkRat (303) 1250), (mkRat (17177) 31250)), ((mkRat (388741) 500000), 1), ((mkRat (468833) 1000000), (mkRat (880011) 1000000)), ((mkRat (256053) 500000), (mkRat (175843) 200000)), ((mkRat (911381) 1000000), 1), ((mkRat (108471) 250000), (mkRat (846841) 1000000)), ((mkRat (473631) 1000000), (mkRat (99269) 125000))]
theorem bittt_node_rmmppppmmmmpppmmmmStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmStage0CutBox4 bittt_node_rmmppppmmmmpppmmmmStage0CutData5 = some bittt_node_rmmppppmmmmpppmmmmStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmStage0CutData6 : List Cut := (bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmmpppmmmmStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (445959) 500000)), ((mkRat (437241) 1000000), (mkRat (845023) 1000000)), ((mkRat (3439) 31250), (mkRat (212697) 1000000)), ((mkRat (104187) 1000000), (mkRat (195487) 500000)), ((mkRat (7283) 62500), (mkRat (25559) 125000)), ((mkRat (225833) 1000000), (mkRat (247971) 500000)), ((mkRat (368127) 1000000), (mkRat (791541) 1000000)), ((mkRat (242629) 1000000), (mkRat (17177) 31250)), ((mkRat (388741) 500000), 1), ((mkRat (468833) 1000000), (mkRat (880011) 1000000)), ((mkRat (256053) 500000), (mkRat (175843) 200000)), ((mkRat (911381) 1000000), 1), ((mkRat (108471) 250000), (mkRat (169231) 200000)), ((mkRat (473631) 1000000), (mkRat (99269) 125000))]
theorem bittt_node_rmmppppmmmmpppmmmmStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmStage0CutBox5 bittt_node_rmmppppmmmmpppmmmmStage0CutData6 = some bittt_node_rmmppppmmmmpppmmmmStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmStage0CutData7 : List Cut := (bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmmmpppmmmmStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (445959) 500000)), ((mkRat (437241) 1000000), (mkRat (845023) 1000000)), ((mkRat (3439) 31250), (mkRat (212697) 1000000)), ((mkRat (104187) 1000000), (mkRat (195487) 500000)), ((mkRat (7283) 62500), (mkRat (25559) 125000)), ((mkRat (226567) 1000000), (mkRat (247971) 500000)), ((mkRat (73631) 200000), (mkRat (791541) 1000000)), ((mkRat (242629) 1000000), (mkRat (548879) 1000000)), ((mkRat (388741) 500000), 1), ((mkRat (468833) 1000000), (mkRat (880011) 1000000)), ((mkRat (256053) 500000), (mkRat (175843) 200000)), ((mkRat (911381) 1000000), 1), ((mkRat (108603) 250000), (mkRat (169231) 200000)), ((mkRat (473631) 1000000), (mkRat (99219) 125000))]
theorem bittt_node_rmmppppmmmmpppmmmmStage0Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmStage0CutBox6 bittt_node_rmmppppmmmmpppmmmmStage0CutData7 = some bittt_node_rmmppppmmmmpppmmmmStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmStage0CutData8 : List Cut := (bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmmmmpppmmmmStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (445959) 500000)), ((mkRat (437241) 1000000), (mkRat (845023) 1000000)), ((mkRat (3439) 31250), (mkRat (212547) 1000000)), ((mkRat (104187) 1000000), (mkRat (195487) 500000)), ((mkRat (7283) 62500), (mkRat (204369) 1000000)), ((mkRat (226567) 1000000), (mkRat (61911) 125000)), ((mkRat (73631) 200000), (mkRat (791541) 1000000)), ((mkRat (242629) 1000000), (mkRat (548879) 1000000)), ((mkRat (388741) 500000), 1), ((mkRat (468833) 1000000), (mkRat (880011) 1000000)), ((mkRat (256053) 500000), (mkRat (175843) 200000)), ((mkRat (182303) 200000), 1), ((mkRat (108603) 250000), (mkRat (169231) 200000)), ((mkRat (236931) 500000), (mkRat (99219) 125000))]
theorem bittt_node_rmmppppmmmmpppmmmmStage0Cut8_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmStage0CutBox7 bittt_node_rmmppppmmmmpppmmmmStage0CutData8 = some bittt_node_rmmppppmmmmpppmmmmStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmStage0CutData9 : List Cut := (bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.updates.drop 40).take 1
def bittt_node_rmmppppmmmmpppmmmmStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (445959) 500000)), ((mkRat (437241) 1000000), (mkRat (845023) 1000000)), ((mkRat (3439) 31250), (mkRat (212547) 1000000)), ((mkRat (104187) 1000000), (mkRat (195487) 500000)), ((mkRat (7283) 62500), (mkRat (204369) 1000000)), ((mkRat (226567) 1000000), (mkRat (61911) 125000)), ((mkRat (73631) 200000), (mkRat (395753) 500000)), ((mkRat (242629) 1000000), (mkRat (548879) 1000000)), ((mkRat (388741) 500000), 1), ((mkRat (468833) 1000000), (mkRat (880011) 1000000)), ((mkRat (256053) 500000), (mkRat (175843) 200000)), ((mkRat (182303) 200000), 1), ((mkRat (108603) 250000), (mkRat (169231) 200000)), ((mkRat (236931) 500000), (mkRat (99219) 125000))]
theorem bittt_node_rmmppppmmmmpppmmmmStage0Cut9_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmStage0CutBox8 bittt_node_rmmppppmmmmpppmmmmStage0CutData9 = some bittt_node_rmmppppmmmmpppmmmmStage0CutBox9 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.updates = some bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmStage0CutData1 ++ (bittt_node_rmmppppmmmmpppmmmmStage0CutData2 ++ (bittt_node_rmmppppmmmmpppmmmmStage0CutData3 ++ (bittt_node_rmmppppmmmmpppmmmmStage0CutData4 ++ (bittt_node_rmmppppmmmmpppmmmmStage0CutData5 ++ (bittt_node_rmmppppmmmmpppmmmmStage0CutData6 ++ (bittt_node_rmmppppmmmmpppmmmmStage0CutData7 ++ (bittt_node_rmmppppmmmmpppmmmmStage0CutData8 ++ (bittt_node_rmmppppmmmmpppmmmmStage0CutData9))))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppmmmmStage0CutBox9 = bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmStage0Input updates = some bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmStage0Cut8_checked (bittt_node_rmmppppmmmmpppmmmmStage0Cut9_checked))))))))))

theorem bittt_node_rmmppppmmmmpppmmmmStage0Coordinate_checked :
    bittt_node_rmmppppmmmmpppmmmmStage0.coordinate.check .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input bittt_node_rmmppppmmmmpppmmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmmmmStage0Factors_checked bittt_node_rmmppppmmmmpppmmmmStage0Cuts_checked

theorem bittt_node_rmmppppmmmmpppmmmmStage0_checked : bittt_node_rmmppppmmmmpppmmmmStage0.check .bittt bittt_node_rmmppppmmmmpppmmmmStage0Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmmmmStage0Signs_checked bittt_node_rmmppppmmmmpppmmmmStage0Area_checked (bittt_node_rmmppppmmmmpppmmmmStage0Records_eq ▸ bittt_node_rmmppppmmmmpppmmmmStage0Coordinate_checked)

def bittt_node_rmmppppmmmmpppmmmmStage1Input : Box := [((mkRat (347) 500), (mkRat (445959) 500000)), ((mkRat (437241) 1000000), (mkRat (845023) 1000000)), ((mkRat (3439) 31250), (mkRat (212547) 1000000)), ((mkRat (104187) 1000000), (mkRat (195487) 500000)), ((mkRat (7283) 62500), (mkRat (204369) 1000000)), ((mkRat (226567) 1000000), (mkRat (61911) 125000)), ((mkRat (73631) 200000), (mkRat (395753) 500000)), ((mkRat (242629) 1000000), (mkRat (548879) 1000000)), ((mkRat (388741) 500000), 1), ((mkRat (468833) 1000000), (mkRat (880011) 1000000)), ((mkRat (256053) 500000), (mkRat (175843) 200000)), ((mkRat (182303) 200000), 1), ((mkRat (108603) 250000), (mkRat (169231) 200000)), ((mkRat (236931) 500000), (mkRat (99219) 125000))]

def bittt_node_rmmppppmmmmpppmmmmStage1Facts0 : List SFact := (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))

def bittt_node_rmmppppmmmmpppmmmmStage1SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmmmStage1Facts1 : List SFact := bittt_node_rmmppppmmmmpppmmmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmStage1Facts0
theorem bittt_node_rmmppppmmmmpppmmmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts0 bittt_node_rmmppppmmmmpppmmmmStage1SignData1 = some bittt_node_rmmppppmmmmpppmmmmStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmStage1SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmmmStage1Facts2 : List SFact := bittt_node_rmmppppmmmmpppmmmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmStage1Facts1
theorem bittt_node_rmmppppmmmmpppmmmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts1 bittt_node_rmmppppmmmmpppmmmmStage1SignData2 = some bittt_node_rmmppppmmmmpppmmmmStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmStage1SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmmmStage1Facts3 : List SFact := bittt_node_rmmppppmmmmpppmmmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmStage1Facts2
theorem bittt_node_rmmppppmmmmpppmmmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts2 bittt_node_rmmppppmmmmpppmmmmStage1SignData3 = some bittt_node_rmmppppmmmmpppmmmmStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmStage1SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmStage1.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmmmStage1Facts4 : List SFact := bittt_node_rmmppppmmmmpppmmmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmStage1Facts3
theorem bittt_node_rmmppppmmmmpppmmmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts3 bittt_node_rmmppppmmmmpppmmmmStage1SignData4 = some bittt_node_rmmppppmmmmpppmmmmStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmStage1SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmmmStage1.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppmmmmStage1Facts5 : List SFact := bittt_node_rmmppppmmmmpppmmmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmmStage1Facts4
theorem bittt_node_rmmppppmmmmpppmmmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts4 bittt_node_rmmppppmmmmpppmmmmStage1SignData5 = some bittt_node_rmmppppmmmmpppmmmmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts0 bittt_node_rmmppppmmmmpppmmmmStage1.signs = some bittt_node_rmmppppmmmmpppmmmmStage1Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmStage1SignData1 ++ (bittt_node_rmmppppmmmmpppmmmmStage1SignData2 ++ (bittt_node_rmmppppmmmmpppmmmmStage1SignData3 ++ (bittt_node_rmmppppmmmmpppmmmmStage1SignData4 ++ (bittt_node_rmmppppmmmmpppmmmmStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts0 steps = some bittt_node_rmmppppmmmmpppmmmmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmmStage1Signs4_checked (bittt_node_rmmppppmmmmpppmmmmStage1Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmmmStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Seeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Seeds8_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmStage1.area.seeds (64,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Seeds_checked : bittt_node_rmmppppmmmmpppmmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmStage1Seeds0_checked, bittt_node_rmmppppmmmmpppmmmmStage1Seeds1_checked, bittt_node_rmmppppmmmmpppmmmmStage1Seeds2_checked, bittt_node_rmmppppmmmmpppmmmmStage1Seeds3_checked, bittt_node_rmmppppmmmmpppmmmmStage1Seeds4_checked, bittt_node_rmmppppmmmmpppmmmmStage1Seeds5_checked, bittt_node_rmmppppmmmmpppmmmmStage1Seeds6_checked, bittt_node_rmmppppmmmmpppmmmmStage1Seeds7_checked, bittt_node_rmmppppmmmmpppmmmmStage1Seeds8_checked]

def bittt_node_rmmppppmmmmpppmmmmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (458449824611) 500000000000))⟩,
    ⟨35, true, ((mkRat (183128982157) 1000000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (144928097879) 200000000000))⟩,
    ⟨39, true, ((mkRat (58802858643) 200000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (178863626377) 1000000000000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (183753482663) 500000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (279) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (45371299949) 125000000000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (445959) 500000))⟩,
    ⟨15, false, ((mkRat (91140194871) 500000000000))⟩,
    ⟨17, false, ((mkRat (445959) 500000))⟩,
    ⟨18, false, ((mkRat (78418768437) 100000000000))⟩,
    ⟨34, false, ((mkRat (30891700907) 31250000000))⟩,
    ⟨35, false, ((mkRat (471156569) 976562500))⟩,
    ⟨37, false, ((mkRat (1551661447) 1953125000))⟩,
    ⟨38, false, ((mkRat (14744433733) 15625000000))⟩,
    ⟨48, false, ((mkRat (156849397339) 200000000000))⟩,
    ⟨135, false, ((mkRat (36636578507) 62500000000))⟩,
    ⟨138, false, ((mkRat (10242741971) 12500000000))⟩,
    ⟨157, false, ((mkRat (41497718819) 62500000000))⟩,
    ⟨347, false, ((mkRat (689742864919) 1000000000000))⟩,
    ⟨357, false, ((mkRat (42515046971) 62500000000))⟩,
    ⟨358, false, ((mkRat (772173925929) 1000000000000))⟩,
    ⟨359, false, ((mkRat (586107474733) 1000000000000))⟩,
    ⟨457, false, ((mkRat (34568527589) 50000000000))⟩,
    ⟨345, false, ((mkRat (356203) 500000))⟩,
    ⟨156, false, ((mkRat (200093) 500000))⟩,
    ⟨57, true, ((mkRat (1803) 15625))⟩,
    ⟨35, true, ((mkRat (97331) 500000))⟩,
    ⟨48, true, ((mkRat (316423) 1000000))⟩,
    ⟨147, true, ((mkRat (93333) 1000000))⟩,
    ⟨346, true, ((mkRat (57127) 500000))⟩,
    ⟨139, true, ((mkRat (118489) 1000000))⟩,
    ⟨36, true, ((mkRat (75457) 500000))⟩,
    ⟨368, true, ((mkRat (168411) 1000000))⟩,
    ⟨458, true, ((mkRat (101871) 500000))⟩,
    ⟨158, true, ((mkRat (189171) 1000000))⟩,
    ⟨159, true, ((mkRat (116139) 1000000))⟩,
    ⟨68, true, ((mkRat (42373) 250000))⟩,
    ⟨156, true, ((mkRat (127409) 1000000))⟩,
    ⟨456, true, ((mkRat (70163) 500000))⟩,
    ⟨459, true, ((mkRat (1319) 10000))⟩,
    ⟨79, true, ((mkRat (381) 3125))⟩,
    ⟨16, true, ((mkRat (313409) 1000000))⟩,
    ⟨19, true, ((mkRat (302139) 1000000))⟩,
    ⟨19, false, ((mkRat (338499) 500000))⟩,
    ⟨345, false, ((mkRat (700873) 1000000))⟩,
    ⟨48, true, ((mkRat (194871) 500000))⟩,
    ⟨49, true, ((mkRat (3179) 10000))⟩,
    ⟨78, true, ((mkRat (3849) 12500))⟩,
    ⟨135, true, ((mkRat (313409) 1000000))⟩,
    ⟨159, true, ((mkRat (133847) 1000000))⟩,
    ⟨178, true, ((mkRat (97919) 1000000))⟩,
    ⟨458, true, ((mkRat (43333) 200000))⟩,
    ⟨459, true, ((mkRat (172027) 1000000))⟩,
    ⟨346, true, ((mkRat (31467) 250000))⟩,
    ⟨489, true, ((mkRat (123941) 1000000))⟩,
    ⟨57, true, ((mkRat (118821) 1000000))⟩,
    ⟨567, true, ((mkRat (118551) 1000000))⟩,
    ⟨568, true, ((mkRat (99343) 500000))⟩,
    ⟨569, true, ((mkRat (114773) 1000000))⟩,
    ⟨146, true, ((mkRat (54211) 500000))⟩,
    ⟨157, false, ((mkRat (657703) 1000000))⟩,
    ⟨19, false, ((mkRat (665457) 1000000))⟩,
    ⟨36, true, ((mkRat (156623) 1000000))⟩,
    ⟨169, true, ((mkRat (60079) 500000))⟩,
    ⟨46, true, ((mkRat (170367) 500000))⟩,
    ⟨146, true, ((mkRat (115093) 1000000))⟩,
    ⟨149, true, ((mkRat (103341) 1000000))⟩,
    ⟨69, true, ((mkRat (31581) 250000))⟩,
    ⟨138, true, ((mkRat (189381) 500000))⟩,
    ⟨39, true, ((mkRat (375947) 1000000))⟩,
    ⟨48, true, ((mkRat (80533) 200000))⟩,
    ⟨49, true, ((mkRat (358027) 1000000))⟩,
    ⟨167, true, ((mkRat (153079) 500000))⟩,
    ⟨348, true, ((mkRat (309941) 1000000))⟩,
    ⟨359, true, ((mkRat (300773) 1000000))⟩,
    ⟨147, true, ((mkRat (23479) 250000))⟩,
    ⟨346, true, ((mkRat (127013) 1000000))⟩,
    ⟨36, true, ((mkRat (156941) 1000000))⟩,
    ⟨368, true, ((mkRat (42549) 250000))⟩,
    ⟨367, true, ((mkRat (49349) 500000))⟩,
    ⟨156, true, ((mkRat (65919) 500000))⟩,
    ⟨456, true, ((mkRat (142727) 1000000))⟩,
    ⟨159, true, ((mkRat (39407) 250000))⟩,
    ⟨16, true, ((mkRat (158919) 500000))⟩,
    ⟨19, true, ((mkRat (85907) 250000))⟩,
    ⟨135, true, ((mkRat (158919) 500000))⟩,
    ⟨178, true, ((mkRat (49813) 500000))⟩,
    ⟨458, true, ((mkRat (22597) 100000))⟩,
    ⟨459, true, ((mkRat (1897) 10000))⟩,
    ⟨346, true, ((mkRat (127077) 1000000))⟩,
    ⟨489, true, ((mkRat (15661) 125000))⟩,
    ⟨567, true, ((mkRat (122789) 1000000))⟩,
    ⟨568, true, ((mkRat (200097) 1000000))⟩,
    ⟨569, true, ((mkRat (58661) 500000))⟩,
    ⟨157, false, ((mkRat (657431) 1000000))⟩,
    ⟨19, false, ((mkRat (665363) 1000000))⟩,
    ⟨36, true, ((mkRat (156959) 1000000))⟩,
    ⟨169, true, ((mkRat (124719) 1000000))⟩,
    ⟨46, true, ((mkRat (85949) 250000))⟩,
    ⟨146, true, ((mkRat (461) 4000))⟩,
    ⟨69, true, ((mkRat (25347) 200000))⟩,
    ⟨39, true, ((mkRat (188347) 500000))⟩,
    ⟨48, true, ((mkRat (41197) 100000))⟩,
    ⟨49, true, ((mkRat (3757) 10000))⟩,
    ⟨167, true, ((mkRat (310719) 1000000))⟩,
    ⟨348, true, ((mkRat (38911) 125000))⟩,
    ⟨359, true, ((mkRat (151661) 500000))⟩,
    ⟨147, true, ((mkRat (94119) 1000000))⟩,
    ⟨346, true, ((mkRat (127081) 1000000))⟩,
    ⟨36, true, ((mkRat (981) 6250))⟩,
    ⟨367, true, ((mkRat (100743) 1000000))⟩,
    ⟨156, true, ((mkRat (132357) 1000000))⟩,
    ⟨159, true, ((mkRat (20623) 125000))⟩,
    ⟨19, true, ((mkRat (43873) 125000))⟩,
    ⟨135, true, ((mkRat (318357) 1000000))⟩,
    ⟨234, true, ((mkRat (313081) 1000000))⟩,
    ⟨178, true, ((mkRat (997) 10000))⟩,
    ⟨458, true, ((mkRat (57403) 250000))⟩,
    ⟨459, true, ((mkRat (98081) 500000))⟩,
    ⟨489, true, ((mkRat (63129) 500000))⟩,
    ⟨567, true, ((mkRat (123431) 1000000))⟩,
    ⟨568, true, ((mkRat (100051) 500000))⟩,
    ⟨569, true, ((mkRat (5881) 50000))⟩,
    ⟨157, false, ((mkRat (328699) 500000))⟩,
    ⟨19, false, ((mkRat (83169) 125000))⟩,
    ⟨169, true, ((mkRat (25071) 200000))⟩,
    ⟨46, true, ((mkRat (172461) 500000))⟩,
    ⟨69, true, ((mkRat (126887) 1000000))⟩,
    ⟨39, true, ((mkRat (376847) 1000000))⟩,
    ⟨48, true, ((mkRat (103903) 250000))⟩,
    ⟨49, true, ((mkRat (191081) 500000))⟩,
    ⟨167, true, ((mkRat (62271) 200000))⟩,
    ⟨348, true, ((mkRat (156129) 500000))⟩,
    ⟨359, true, ((mkRat (15181) 50000))⟩,
    ⟨147, true, ((mkRat (5883) 62500))⟩,
    ⟨367, true, ((mkRat (1263) 12500))⟩,
    ⟨156, true, ((mkRat (132417) 1000000))⟩,
    ⟨159, true, ((mkRat (167277) 1000000))⟩,
    ⟨19, true, ((mkRat (353277) 1000000))⟩,
    ⟨135, true, ((mkRat (318417) 1000000))⟩,
    ⟨178, true, ((mkRat (99709) 1000000))⟩,
    ⟨458, true, ((mkRat (46207) 200000))⟩,
    ⟨459, true, ((mkRat (24811) 125000))⟩,
    ⟨489, true, ((mkRat (63319) 500000))⟩,
    ⟨567, true, ((mkRat (386) 3125))⟩,
    ⟨569, true, ((mkRat (23531) 200000))⟩,
    ⟨157, false, ((mkRat (164349) 250000))⟩,
    ⟨19, false, ((mkRat (665351) 1000000))⟩,
    ⟨169, true, ((mkRat (125441) 1000000))⟩,
    ⟨46, true, ((mkRat (345361) 1000000))⟩,
    ⟨69, true, ((mkRat (63473) 500000))⟩,
    ⟨39, true, ((mkRat (188453) 500000))⟩,
    ⟨48, true, ((mkRat (83407) 200000))⟩,
    ⟨49, true, ((mkRat (48061) 125000))⟩,
    ⟨167, true, ((mkRat (311441) 1000000))⟩,
    ⟨348, true, ((mkRat (156319) 500000))⟩,
    ⟨359, true, ((mkRat (60731) 200000))⟩,
    ⟨367, true, ((mkRat (101081) 1000000))⟩,
    ⟨156, true, ((mkRat (5297) 40000))⟩,
    ⟨159, true, ((mkRat (33611) 200000))⟩,
    ⟨19, true, ((mkRat (70811) 200000))⟩,
    ⟨135, true, ((mkRat (12737) 40000))⟩,
    ⟨458, true, ((mkRat (46317) 200000))⟩,
    ⟨459, true, ((mkRat (199321) 1000000))⟩,
    ⟨489, true, ((mkRat (126787) 1000000))⟩,
    ⟨567, true, ((mkRat (30883) 250000))⟩,
    ⟨569, true, ((mkRat (117659) 1000000))⟩,
    ⟨169, true, ((mkRat (125453) 1000000))⟩,
    ⟨46, true, ((mkRat (86383) 250000))⟩,
    ⟨69, true, ((mkRat (126969) 1000000))⟩,
    ⟨39, true, ((mkRat (376929) 1000000))⟩,
    ⟨48, true, ((mkRat (83517) 200000))⟩,
    ⟨49, true, ((mkRat (385321) 1000000))⟩,
    ⟨167, true, ((mkRat (311453) 1000000))⟩,
    ⟨348, true, ((mkRat (312787) 1000000))⟩,
    ⟨359, true, ((mkRat (303659) 1000000))⟩,
    ⟨367, true, ((mkRat (101087) 1000000))⟩,
    ⟨159, true, ((mkRat (168329) 1000000))⟩,
    ⟨19, true, ((mkRat (354329) 1000000))⟩,
    ⟨458, true, ((mkRat (231797) 1000000))⟩,
    ⟨459, true, ((mkRat (99809) 500000))⟩,
    ⟨489, true, ((mkRat (31711) 250000))⟩,
    ⟨567, true, ((mkRat (61767) 500000))⟩,
    ⟨569, true, ((mkRat (5883) 50000))⟩,
    ⟨46, true, ((mkRat (345599) 1000000))⟩,
    ⟨69, true, ((mkRat (63489) 500000))⟩,
    ⟨39, true, ((mkRat (188469) 500000))⟩,
    ⟨48, true, ((mkRat (417797) 1000000))⟩,
    ⟨49, true, ((mkRat (192809) 500000))⟩,
    ⟨348, true, ((mkRat (78211) 250000))⟩,
    ⟨357, true, ((mkRat (317621) 1000000))⟩,
    ⟨359, true, ((mkRat (15183) 50000))⟩,
    ⟨159, true, ((mkRat (6737) 40000))⟩,
    ⟨19, true, ((mkRat (14177) 40000))⟩,
    ⟨458, true, ((mkRat (231879) 1000000))⟩,
    ⟨459, true, ((mkRat (49931) 250000))⟩,
    ⟨489, true, ((mkRat (63433) 500000))⟩,
    ⟨46, true, ((mkRat (43203) 125000))⟩,
    ⟨69, true, ((mkRat (126981) 1000000))⟩,
    ⟨39, true, ((mkRat (376941) 1000000))⟩,
    ⟨48, true, ((mkRat (417879) 1000000))⟩,
    ⟨49, true, ((mkRat (96431) 250000))⟩,
    ⟨348, true, ((mkRat (156433) 500000))⟩,
    ⟨159, true, ((mkRat (8423) 50000))⟩,
    ⟨19, true, ((mkRat (17723) 50000))⟩,
    ⟨458, true, ((mkRat (23191) 100000))⟩,
    ⟨459, true, ((mkRat (99881) 500000))⟩,
    ⟨489, true, ((mkRat (203) 1600))⟩,
    ⟨48, true, ((mkRat (41791) 100000))⟩,
    ⟨49, true, ((mkRat (192881) 500000))⟩,
    ⟨348, true, ((mkRat (2503) 8000))⟩,
    ⟨458, true, ((mkRat (115961) 500000))⟩,
    ⟨459, true, ((mkRat (6243) 31250))⟩,
    ⟨48, true, ((mkRat (208961) 500000))⟩,
    ⟨49, true, ((mkRat (24111) 62500))⟩,
    ⟨46, true, ((mkRat (345639) 1000000))⟩]
theorem bittt_node_rmmppppmmmmpppmmmmStage1Records_eq : bittt_node_rmmppppmmmmpppmmmmStage1Records = bittt_node_rmmppppmmmmpppmmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmmmmStage1Area0_checked :
    bittt_node_rmmppppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Area1_checked :
    bittt_node_rmmppppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Area2_checked :
    bittt_node_rmmppppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Area3_checked :
    bittt_node_rmmppppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Area4_checked :
    bittt_node_rmmppppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Area5_checked :
    bittt_node_rmmppppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Area6_checked :
    bittt_node_rmmppppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Area7_checked :
    bittt_node_rmmppppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Area8_checked :
    bittt_node_rmmppppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Area9_checked :
    bittt_node_rmmppppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Area10_checked :
    bittt_node_rmmppppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Area11_checked :
    bittt_node_rmmppppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Area12_checked :
    bittt_node_rmmppppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Area13_checked :
    bittt_node_rmmppppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Area14_checked :
    bittt_node_rmmppppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Area15_checked :
    bittt_node_rmmppppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Area16_checked :
    bittt_node_rmmppppmmmmpppmmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmStage1Records (192,1) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Area_checked :
    bittt_node_rmmppppmmmmpppmmmmStage1.area.check .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmmmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 1)] bittt_node_rmmppppmmmmpppmmmmStage1Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmStage1Area0_checked, bittt_node_rmmppppmmmmpppmmmmStage1Area1_checked, bittt_node_rmmppppmmmmpppmmmmStage1Area2_checked, bittt_node_rmmppppmmmmpppmmmmStage1Area3_checked, bittt_node_rmmppppmmmmpppmmmmStage1Area4_checked, bittt_node_rmmppppmmmmpppmmmmStage1Area5_checked, bittt_node_rmmppppmmmmpppmmmmStage1Area6_checked, bittt_node_rmmppppmmmmpppmmmmStage1Area7_checked, bittt_node_rmmppppmmmmpppmmmmStage1Area8_checked, bittt_node_rmmppppmmmmpppmmmmStage1Area9_checked, bittt_node_rmmppppmmmmpppmmmmStage1Area10_checked, bittt_node_rmmppppmmmmpppmmmmStage1Area11_checked, bittt_node_rmmppppmmmmpppmmmmStage1Area12_checked, bittt_node_rmmppppmmmmpppmmmmStage1Area13_checked, bittt_node_rmmppppmmmmpppmmmmStage1Area14_checked, bittt_node_rmmppppmmmmpppmmmmStage1Area15_checked, bittt_node_rmmppppmmmmpppmmmmStage1Area16_checked]

theorem bittt_node_rmmppppmmmmpppmmmmStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Factors2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.factors (16,6)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Factors_checked : bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmmStage1Factors0_checked, bittt_node_rmmppppmmmmpppmmmmStage1Factors1_checked, bittt_node_rmmppppmmmmpppmmmmStage1Factors2_checked]

def bittt_node_rmmppppmmmmpppmmmmStage1CutData1 : List Cut := (bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppmmmmStage1CutBox1 : Box := [((mkRat (347) 500), (mkRat (445959) 500000)), ((mkRat (8751) 20000), (mkRat (844187) 1000000)), ((mkRat (3439) 31250), (mkRat (212547) 1000000)), ((mkRat (104269) 1000000), (mkRat (195487) 500000)), ((mkRat (7283) 62500), (mkRat (204369) 1000000)), ((mkRat (226567) 1000000), (mkRat (61911) 125000)), ((mkRat (73631) 200000), (mkRat (395753) 500000)), ((mkRat (242629) 1000000), (mkRat (548879) 1000000)), ((mkRat (389049) 500000), 1), ((mkRat (468833) 1000000), (mkRat (880011) 1000000)), ((mkRat (51289) 100000), (mkRat (175843) 200000)), ((mkRat (182303) 200000), 1), ((mkRat (108603) 250000), (mkRat (169231) 200000)), ((mkRat (236931) 500000), (mkRat (99219) 125000))]
theorem bittt_node_rmmppppmmmmpppmmmmStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1CutData1 = some bittt_node_rmmppppmmmmpppmmmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmStage1CutData2 : List Cut := (bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmpppmmmmStage1CutBox2 : Box := [((mkRat (347) 500), (mkRat (445949) 500000)), ((mkRat (8751) 20000), (mkRat (844187) 1000000)), ((mkRat (3439) 31250), (mkRat (212547) 1000000)), ((mkRat (104269) 1000000), (mkRat (195487) 500000)), ((mkRat (7283) 62500), (mkRat (204369) 1000000)), ((mkRat (226567) 1000000), (mkRat (61911) 125000)), ((mkRat (73631) 200000), (mkRat (395753) 500000)), ((mkRat (60703) 250000), (mkRat (548879) 1000000)), ((mkRat (389049) 500000), 1), ((mkRat (234781) 500000), (mkRat (109999) 125000)), ((mkRat (51289) 100000), (mkRat (175843) 200000)), ((mkRat (182303) 200000), 1), ((mkRat (108603) 250000), (mkRat (846123) 1000000)), ((mkRat (236931) 500000), (mkRat (99219) 125000))]
theorem bittt_node_rmmppppmmmmpppmmmmStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmStage1CutBox1 bittt_node_rmmppppmmmmpppmmmmStage1CutData2 = some bittt_node_rmmppppmmmmpppmmmmStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmStage1CutData3 : List Cut := (bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmpppmmmmStage1CutBox3 : Box := [((mkRat (347) 500), (mkRat (445949) 500000)), ((mkRat (8751) 20000), (mkRat (844187) 1000000)), ((mkRat (3439) 31250), (mkRat (212547) 1000000)), ((mkRat (104269) 1000000), (mkRat (195487) 500000)), ((mkRat (116623) 1000000), (mkRat (204369) 1000000)), ((mkRat (226683) 1000000), (mkRat (61911) 125000)), ((mkRat (92739) 250000), (mkRat (395753) 500000)), ((mkRat (60703) 250000), (mkRat (68599) 125000)), ((mkRat (389049) 500000), 1), ((mkRat (234781) 500000), (mkRat (109999) 125000)), ((mkRat (51289) 100000), (mkRat (175843) 200000)), ((mkRat (182303) 200000), 1), ((mkRat (108603) 250000), (mkRat (846123) 1000000)), ((mkRat (236931) 500000), (mkRat (396863) 500000))]
theorem bittt_node_rmmppppmmmmpppmmmmStage1Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmStage1CutBox2 bittt_node_rmmppppmmmmpppmmmmStage1CutData3 = some bittt_node_rmmppppmmmmpppmmmmStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmStage1CutData4 : List Cut := (bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmpppmmmmStage1CutBox4 : Box := [((mkRat (347) 500), (mkRat (445949) 500000)), ((mkRat (8751) 20000), (mkRat (844187) 1000000)), ((mkRat (3439) 31250), (mkRat (21243) 100000)), ((mkRat (104269) 1000000), (mkRat (195487) 500000)), ((mkRat (116623) 1000000), (mkRat (204353) 1000000)), ((mkRat (226683) 1000000), (mkRat (247123) 500000)), ((mkRat (92739) 250000), (mkRat (395753) 500000)), ((mkRat (60703) 250000), (mkRat (68599) 125000)), ((mkRat (389049) 500000), 1), ((mkRat (234781) 500000), (mkRat (109999) 125000)), ((mkRat (51289) 100000), (mkRat (175843) 200000)), ((mkRat (911617) 1000000), 1), ((mkRat (87037) 200000), (mkRat (846123) 1000000)), ((mkRat (236931) 500000), (mkRat (396863) 500000))]
theorem bittt_node_rmmppppmmmmpppmmmmStage1Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmStage1CutBox3 bittt_node_rmmppppmmmmpppmmmmStage1CutData4 = some bittt_node_rmmppppmmmmpppmmmmStage1CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmStage1CutData5 : List Cut := (bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmpppmmmmStage1CutBox5 : Box := [((mkRat (347) 500), (mkRat (445949) 500000)), ((mkRat (437791) 1000000), (mkRat (844187) 1000000)), ((mkRat (22033) 200000), (mkRat (21243) 100000)), ((mkRat (104269) 1000000), (mkRat (195487) 500000)), ((mkRat (116623) 1000000), (mkRat (204353) 1000000)), ((mkRat (226683) 1000000), (mkRat (247123) 500000)), ((mkRat (92739) 250000), (mkRat (39537) 50000)), ((mkRat (60703) 250000), (mkRat (68599) 125000)), ((mkRat (155623) 200000), 1), ((mkRat (234781) 500000), (mkRat (109999) 125000)), ((mkRat (51289) 100000), (mkRat (175843) 200000)), ((mkRat (911617) 1000000), 1), ((mkRat (87037) 200000), (mkRat (846123) 1000000)), ((mkRat (474113) 1000000), (mkRat (396863) 500000))]
theorem bittt_node_rmmppppmmmmpppmmmmStage1Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmStage1CutBox4 bittt_node_rmmppppmmmmpppmmmmStage1CutData5 = some bittt_node_rmmppppmmmmpppmmmmStage1CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmStage1CutData6 : List Cut := (bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmmpppmmmmStage1CutBox6 : Box := [((mkRat (347) 500), (mkRat (891881) 1000000)), ((mkRat (437791) 1000000), (mkRat (844077) 1000000)), ((mkRat (22033) 200000), (mkRat (21243) 100000)), ((mkRat (104269) 1000000), (mkRat (195487) 500000)), ((mkRat (116623) 1000000), (mkRat (204353) 1000000)), ((mkRat (226683) 1000000), (mkRat (247123) 500000)), ((mkRat (92739) 250000), (mkRat (39537) 50000)), ((mkRat (60703) 250000), (mkRat (68599) 125000)), ((mkRat (155623) 200000), 1), ((mkRat (234859) 500000), (mkRat (109999) 125000)), ((mkRat (20519) 40000), (mkRat (439597) 500000)), ((mkRat (911617) 1000000), 1), ((mkRat (87037) 200000), (mkRat (846123) 1000000)), ((mkRat (474113) 1000000), (mkRat (396863) 500000))]
theorem bittt_node_rmmppppmmmmpppmmmmStage1Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmStage1CutBox5 bittt_node_rmmppppmmmmpppmmmmStage1CutData6 = some bittt_node_rmmppppmmmmpppmmmmStage1CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmStage1CutData7 : List Cut := (bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmmmpppmmmmStage1CutBox7 : Box := [((mkRat (347) 500), (mkRat (891881) 1000000)), ((mkRat (437791) 1000000), (mkRat (844077) 1000000)), ((mkRat (22033) 200000), (mkRat (21243) 100000)), ((mkRat (104269) 1000000), (mkRat (195487) 500000)), ((mkRat (29159) 250000), (mkRat (204353) 1000000)), ((mkRat (56679) 250000), (mkRat (247123) 500000)), ((mkRat (92739) 250000), (mkRat (39537) 50000)), ((mkRat (60761) 250000), (mkRat (109367) 200000)), ((mkRat (155623) 200000), 1), ((mkRat (234859) 500000), (mkRat (109999) 125000)), ((mkRat (20519) 40000), (mkRat (439597) 500000)), ((mkRat (911617) 1000000), 1), ((mkRat (87037) 200000), (mkRat (211519) 250000)), ((mkRat (474113) 1000000), (mkRat (396863) 500000))]
theorem bittt_node_rmmppppmmmmpppmmmmStage1Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmStage1CutBox6 bittt_node_rmmppppmmmmpppmmmmStage1CutData7 = some bittt_node_rmmppppmmmmpppmmmmStage1CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmStage1CutData8 : List Cut := (bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmmmmpppmmmmStage1CutBox8 : Box := [((mkRat (347) 500), (mkRat (891881) 1000000)), ((mkRat (437791) 1000000), (mkRat (844077) 1000000)), ((mkRat (22033) 200000), (mkRat (212411) 1000000)), ((mkRat (104269) 1000000), (mkRat (195487) 500000)), ((mkRat (29159) 250000), (mkRat (204353) 1000000)), ((mkRat (56679) 250000), (mkRat (7722) 15625)), ((mkRat (18549) 50000), (mkRat (39537) 50000)), ((mkRat (60761) 250000), (mkRat (109367) 200000)), ((mkRat (155623) 200000), 1), ((mkRat (234859) 500000), (mkRat (109999) 125000)), ((mkRat (20519) 40000), (mkRat (439597) 500000)), ((mkRat (911617) 1000000), 1), ((mkRat (435211) 1000000), (mkRat (211519) 250000)), ((mkRat (474113) 1000000), (mkRat (198427) 250000))]
theorem bittt_node_rmmppppmmmmpppmmmmStage1Cut8_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmStage1CutBox7 bittt_node_rmmppppmmmmpppmmmmStage1CutData8 = some bittt_node_rmmppppmmmmpppmmmmStage1CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmStage1CutData9 : List Cut := (bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmmmmpppmmmmStage1CutBox9 : Box := [((mkRat (347) 500), (mkRat (891881) 1000000)), ((mkRat (437791) 1000000), (mkRat (844077) 1000000)), ((mkRat (22033) 200000), (mkRat (212411) 1000000)), ((mkRat (104269) 1000000), (mkRat (195447) 500000)), ((mkRat (29159) 250000), (mkRat (204257) 1000000)), ((mkRat (56679) 250000), (mkRat (7722) 15625)), ((mkRat (18549) 50000), (mkRat (395347) 500000)), ((mkRat (60761) 250000), (mkRat (109367) 200000)), ((mkRat (155623) 200000), 1), ((mkRat (234859) 500000), (mkRat (109999) 125000)), ((mkRat (20519) 40000), (mkRat (439597) 500000)), ((mkRat (911737) 1000000), 1), ((mkRat (435211) 1000000), (mkRat (211519) 250000)), ((mkRat (474227) 1000000), (mkRat (198427) 250000))]
theorem bittt_node_rmmppppmmmmpppmmmmStage1Cut9_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmStage1CutBox8 bittt_node_rmmppppmmmmpppmmmmStage1CutData9 = some bittt_node_rmmppppmmmmpppmmmmStage1CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmStage1CutData10 : List Cut := (bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmmmmpppmmmmStage1CutBox10 : Box := [((mkRat (347) 500), (mkRat (891881) 1000000)), ((mkRat (43783) 100000), (mkRat (844059) 1000000)), ((mkRat (110179) 1000000), (mkRat (212411) 1000000)), ((mkRat (104269) 1000000), (mkRat (195447) 500000)), ((mkRat (29159) 250000), (mkRat (204257) 1000000)), ((mkRat (56679) 250000), (mkRat (7722) 15625)), ((mkRat (18549) 50000), (mkRat (395347) 500000)), ((mkRat (60761) 250000), (mkRat (109367) 200000)), ((mkRat (77813) 100000), 1), ((mkRat (234859) 500000), (mkRat (109999) 125000)), ((mkRat (512987) 1000000), (mkRat (439597) 500000)), ((mkRat (911737) 1000000), 1), ((mkRat (435211) 1000000), (mkRat (211519) 250000)), ((mkRat (474227) 1000000), (mkRat (198427) 250000))]
theorem bittt_node_rmmppppmmmmpppmmmmStage1Cut10_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmStage1CutBox9 bittt_node_rmmppppmmmmpppmmmmStage1CutData10 = some bittt_node_rmmppppmmmmpppmmmmStage1CutBox10 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmStage1CutData11 : List Cut := (bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppmmmmpppmmmmStage1CutBox11 : Box := [((mkRat (347) 500), (mkRat (178373) 200000)), ((mkRat (43783) 100000), (mkRat (844059) 1000000)), ((mkRat (110179) 1000000), (mkRat (212411) 1000000)), ((mkRat (104269) 1000000), (mkRat (195447) 500000)), ((mkRat (29159) 250000), (mkRat (204257) 1000000)), ((mkRat (226731) 1000000), (mkRat (7722) 15625)), ((mkRat (18549) 50000), (mkRat (395347) 500000)), ((mkRat (24307) 100000), (mkRat (109367) 200000)), ((mkRat (77813) 100000), 1), ((mkRat (469737) 1000000), (mkRat (109999) 125000)), ((mkRat (512987) 1000000), (mkRat (439597) 500000)), ((mkRat (911737) 1000000), 1), ((mkRat (435211) 1000000), (mkRat (42303) 50000)), ((mkRat (474227) 1000000), (mkRat (198427) 250000))]
theorem bittt_node_rmmppppmmmmpppmmmmStage1Cut11_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmStage1CutBox10 bittt_node_rmmppppmmmmpppmmmmStage1CutData11 = some bittt_node_rmmppppmmmmpppmmmmStage1CutBox11 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmStage1CutData12 : List Cut := (bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppmmmmpppmmmmStage1CutBox12 : Box := [((mkRat (347) 500), (mkRat (178373) 200000)), ((mkRat (43783) 100000), (mkRat (844059) 1000000)), ((mkRat (110179) 1000000), (mkRat (212411) 1000000)), ((mkRat (104269) 1000000), (mkRat (195447) 500000)), ((mkRat (29159) 250000), (mkRat (40849) 200000)), ((mkRat (226731) 1000000), (mkRat (30887) 62500)), ((mkRat (18549) 50000), (mkRat (395347) 500000)), ((mkRat (24307) 100000), (mkRat (273401) 500000)), ((mkRat (77813) 100000), 1), ((mkRat (469737) 1000000), (mkRat (109999) 125000)), ((mkRat (512987) 1000000), (mkRat (439597) 500000)), ((mkRat (911737) 1000000), 1), ((mkRat (435223) 1000000), (mkRat (42303) 50000)), ((mkRat (474227) 1000000), (mkRat (396849) 500000))]
theorem bittt_node_rmmppppmmmmpppmmmmStage1Cut12_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmStage1CutBox11 bittt_node_rmmppppmmmmpppmmmmStage1CutData12 = some bittt_node_rmmppppmmmmpppmmmmStage1CutBox12 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmmStage1CutData13 : List Cut := (bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.updates.drop 60).take 2
def bittt_node_rmmppppmmmmpppmmmmStage1CutBox13 : Box := [((mkRat (347) 500), (mkRat (178373) 200000)), ((mkRat (43783) 100000), (mkRat (844059) 1000000)), ((mkRat (110179) 1000000), (mkRat (212411) 1000000)), ((mkRat (104269) 1000000), (mkRat (195447) 500000)), ((mkRat (29159) 250000), (mkRat (40849) 200000)), ((mkRat (226731) 1000000), (mkRat (30887) 62500)), ((mkRat (18549) 50000), (mkRat (395347) 500000)), ((mkRat (24307) 100000), (mkRat (273401) 500000)), ((mkRat (77813) 100000), 1), ((mkRat (469737) 1000000), (mkRat (109999) 125000)), ((mkRat (512987) 1000000), (mkRat (439597) 500000)), ((mkRat (911751) 1000000), 1), ((mkRat (435223) 1000000), (mkRat (42303) 50000)), ((mkRat (118561) 250000), (mkRat (396849) 500000))]
theorem bittt_node_rmmppppmmmmpppmmmmStage1Cut13_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmStage1CutBox12 bittt_node_rmmppppmmmmpppmmmmStage1CutData13 = some bittt_node_rmmppppmmmmpppmmmmStage1CutBox13 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.updates = some bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppmmmmStage1CutData1 ++ (bittt_node_rmmppppmmmmpppmmmmStage1CutData2 ++ (bittt_node_rmmppppmmmmpppmmmmStage1CutData3 ++ (bittt_node_rmmppppmmmmpppmmmmStage1CutData4 ++ (bittt_node_rmmppppmmmmpppmmmmStage1CutData5 ++ (bittt_node_rmmppppmmmmpppmmmmStage1CutData6 ++ (bittt_node_rmmppppmmmmpppmmmmStage1CutData7 ++ (bittt_node_rmmppppmmmmpppmmmmStage1CutData8 ++ (bittt_node_rmmppppmmmmpppmmmmStage1CutData9 ++ (bittt_node_rmmppppmmmmpppmmmmStage1CutData10 ++ (bittt_node_rmmppppmmmmpppmmmmStage1CutData11 ++ (bittt_node_rmmppppmmmmpppmmmmStage1CutData12 ++ (bittt_node_rmmppppmmmmpppmmmmStage1CutData13))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppmmmmStage1CutBox13 = bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmStage1Input updates = some bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmStage1Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmStage1Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmStage1Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmStage1Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmStage1Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmStage1Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmStage1Cut9_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmStage1Cut10_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmStage1Cut11_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmmStage1Cut12_checked (bittt_node_rmmppppmmmmpppmmmmStage1Cut13_checked))))))))))))))

theorem bittt_node_rmmppppmmmmpppmmmmStage1Coordinate_checked :
    bittt_node_rmmppppmmmmpppmmmmStage1.coordinate.check .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input bittt_node_rmmppppmmmmpppmmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmmmmStage1Factors_checked bittt_node_rmmppppmmmmpppmmmmStage1Cuts_checked

theorem bittt_node_rmmppppmmmmpppmmmmStage1_checked : bittt_node_rmmppppmmmmpppmmmmStage1.check .bittt bittt_node_rmmppppmmmmpppmmmmStage1Input (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmmmmStage1Signs_checked bittt_node_rmmppppmmmmpppmmmmStage1Area_checked (bittt_node_rmmppppmmmmpppmmmmStage1Records_eq ▸ bittt_node_rmmppppmmmmpppmmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
