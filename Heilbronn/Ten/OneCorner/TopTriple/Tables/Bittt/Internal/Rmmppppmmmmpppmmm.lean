module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppppmmmmpppmmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmpppmmmStage0 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-181114914193) 1000000000000)),
    .box (0, 3, 6) true ((mkRat (-69211029389) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-36024948819) 125000000000)),
    .box (0, 4, 6) false ((mkRat (-14712584553) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-85217460009) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (84365631) 50000000000)),
    .box (1, 3, 5) false ((mkRat (-51053700633) 1000000000000)),
    .box (1, 5, 6) true ((mkRat (31713718339) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-1988656541) 25000000000)),
    .box (1, 5, 8) true ((mkRat (-27692970657) 250000000000)),
    .box (1, 5, 9) true ((mkRat (-26502402241) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-2954533109) 20000000000)),
    .box (1, 8, 9) false ((mkRat (50887117281) 1000000000000)),
    .box (2, 4, 5) true ((mkRat (-27526905941) 500000000000)),
    .box (2, 5, 7) false ((mkRat (-21584799937) 125000000000)),
    .box (2, 5, 8) false ((mkRat (-109698683813) 500000000000)),
    .box (2, 5, 9) false ((mkRat (-15176115873) 200000000000)),
    .box (3, 4, 5) true ((mkRat (-168180624447) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-196507881159) 500000000000)),
    .box (3, 5, 9) false ((mkRat (-25012709443) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (30230748019) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-23592629099) 125000000000)),
    .box (4, 5, 9) true ((mkRat (-4037678493) 100000000000)),
    .box (4, 6, 7) true ((mkRat (44404873599) 500000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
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
    (.floor (0, 3, 4) true, ((mkRat (915969524779) 1000000000000))),
    (.floor (0, 3, 5) true, ((mkRat (181114914193) 1000000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (718891292591) 1000000000000))),
    (.floor (0, 3, 9) true, ((mkRat (36024948819) 125000000000))),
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
    (.floor (1, 3, 8) true, ((mkRat (349011574913) 1000000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (168180624447) 500000000000))),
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
    (.cap (0, 3, 4) true .box, ((mkRat (989148819439) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (101500566469) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (12545613591) 15625000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (948586452529) 1000000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (392883338663) 500000000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (117589716907) 200000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (825145063129) 1000000000000))),
    (.cap (1, 5, 7) true .box, ((mkRat (133139702497) 200000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (86894711169) 125000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (17139820299) 25000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (97114964239) 125000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (346130778767) 500000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [51, 5, 9], ⟨areaIndex (3, 4, 5), false, ((mkRat (357517) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [56, 31, 20], ⟨areaIndex (1, 5, 6), false, ((mkRat (401949) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [61, 38, 44], ⟨areaIndex (3, 5, 9), false, ((mkRat (14773) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 13, 7, 9, 55], ⟨areaIndex (0, 3, 5), true, ((mkRat (38699) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 13, 7, 9, 52], ⟨areaIndex (0, 4, 8), true, ((mkRat (74897) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [10, 13, 9, 16, 55], ⟨areaIndex (0, 5, 7), true, ((mkRat (2879) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 7, 8⟩), [23, 3, 26, 1, 50], ⟨areaIndex (1, 4, 7), true, ((mkRat (18629) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [18, 6, 20, 4, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (7123) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [30, 0, 18, 8, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (58567) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [70, 66, 31, 4, 63], ⟨areaIndex (0, 3, 6), true, ((mkRat (5999) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 8⟩), [32, 20, 31, 21, 56], ⟨areaIndex (3, 6, 8), true, ((mkRat (8249) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [28, 13, 32, 9, 52], ⟨areaIndex (4, 5, 8), true, ((mkRat (188813) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [19, 67, 32, 1, 21, 9, 51], ⟨areaIndex (1, 5, 8), true, ((mkRat (91283) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 9), [19, 11, 33, 1, 71, 9, 51], ⟨areaIndex (1, 5, 9), true, ((mkRat (115939) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 5 7 8), [42, 72, 36, 12, 32, 15, 60], ⟨areaIndex (0, 6, 8), true, ((mkRat (167787) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [19, 15, 31, 3, 20, 68, 53], ⟨areaIndex (1, 5, 6), true, ((mkRat (63019) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [28, 15, 31, 10, 70, 68, 53], ⟨areaIndex (4, 5, 6), true, ((mkRat (13569) 100000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [19, 41, 32, 24, 75, 30, 57], ⟨areaIndex (4, 5, 9), true, ((mkRat (407) 3125))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [66, 46, 13, 37, 7, 43, 61], ⟨areaIndex (0, 7, 9), true, ((mkRat (30087) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [78, 2, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (156019) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [76, 2, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (301939) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [27, 49, 81], ⟨areaIndex (0, 1, 9), false, ((mkRat (67941) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [51, 66, 9], ⟨areaIndex (3, 4, 5), false, ((mkRat (351327) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [74, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (374813) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [80, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (3953) 12500))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [81, 17, 46], ⟨areaIndex (0, 7, 8), true, ((mkRat (76587) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [31, 20, 78], ⟨areaIndex (1, 3, 5), true, ((mkRat (156019) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 1, 4, 9, 3) false)) ⟨areaIndex (1, 3, 5), areaIndex (3, 5, 9), areaIndex (1, 5, 9), (mkRat (1023) 1000)⟩, [89, 65], ⟨areaIndex (1, 5, 9), true, ((mkRat (65897) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (7, 8, 4, 1, 5) true)) ⟨areaIndex (5, 7, 8), areaIndex (1, 5, 7), areaIndex (1, 7, 8), (mkRat (1023) 1000)⟩, [42, 58], ⟨areaIndex (1, 7, 8), true, ((mkRat (19489) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [47, 89, 66, 2, 4, 18], ⟨areaIndex (3, 4, 5), true, ((mkRat (358747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 89, 66, 2, 86, 23, 29], ⟨areaIndex (4, 5, 8), true, ((mkRat (1687) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 89, 66, 2, 87, 24, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (171027) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [47, 20, 72, 82, 4, 18], ⟨areaIndex (3, 4, 6), true, ((mkRat (125333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [49, 27, 81, 83, 86, 23, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (30589) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 7, false⟩, [50, 75, 13, 2, 3, 88], ⟨areaIndex (0, 5, 7), true, ((mkRat (29599) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [84, 90, 14, 2, 15, 25, 45], ⟨areaIndex (5, 6, 7), true, ((mkRat (5923) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [53, 34, 15, 72, 13, 32, 42], ⟨areaIndex (5, 6, 8), true, ((mkRat (98677) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [54, 73, 77, 72, 1, 18, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (6753) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [55, 93, 13, 9, 49, 69, 91], ⟨areaIndex (1, 5, 7), false, ((mkRat (5271) 8000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [101, 43, 27, 90, 48, 49], ⟨areaIndex (0, 1, 9), false, ((mkRat (667077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [85, 79, 31, 95, 4, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (155747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [59, 40, 37, 30, 20, 100, 25], ⟨areaIndex (1, 6, 9), true, ((mkRat (14987) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [61, 99, 73, 31, 4, 9, 86], ⟨areaIndex (0, 4, 6), true, ((mkRat (67157) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [61, 99, 73, 31, 18, 22, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (114611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [61, 44, 38, 33, 18, 22, 23], ⟨areaIndex (1, 4, 9), true, ((mkRat (6449) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [62, 43, 40, 94, 105, 12, 15], ⟨areaIndex (0, 6, 9), true, ((mkRat (7851) 62500))⟩⟩,
    ⟨.support (.pentagon ⟨(3, 8, 4, 1, 5), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 5, 8) false [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (1, 3, 8) true .box), ((mkRat (825145063129) 1000000000000))⟩, ⟨.seed (.cost (1, 3, 5) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 5, 8) true .box), ((mkRat (152407962547) 250000000000))⟩⟩) ⟨areaIndex (3, 5, 8), areaIndex (1, 3, 5), areaIndex (1, 3, 8), (mkRat (20164) 15625)⟩, [32, 56], ⟨areaIndex (1, 3, 8), true, ((mkRat (188907) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [35, 103, 108], ⟨areaIndex (0, 3, 9), true, ((mkRat (374363) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [93, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (127) 320))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [94, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (357027) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [27, 104, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (38237) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 38, 96], ⟨areaIndex (3, 4, 8), true, ((mkRat (77089) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 7, 8⟩), [23, 3, 91, 1, 50], ⟨areaIndex (1, 4, 7), true, ((mkRat (93671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [18, 103, 20, 4, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (31621) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [30, 0, 18, 110, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (132647) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [116, 66, 31, 4, 85], ⟨areaIndex (0, 3, 6), true, ((mkRat (4877) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 8⟩), [32, 20, 31, 109, 56], ⟨areaIndex (3, 6, 8), true, ((mkRat (2649) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 5, 7⟩), [31, 113, 20, 98, 64], ⟨areaIndex (3, 6, 7), true, ((mkRat (12273) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [89, 15, 31, 3, 20, 97, 53], ⟨areaIndex (1, 5, 6), true, ((mkRat (407) 3125))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [92, 15, 31, 10, 116, 97, 53], ⟨areaIndex (4, 5, 6), true, ((mkRat (140587) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [30, 2, 112, 89, 110, 22, 51], ⟨areaIndex (1, 5, 9), true, ((mkRat (156569) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [121, 2, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (3953) 12500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [123, 2, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (342569) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [31, 20, 121], ⟨areaIndex (1, 3, 5), true, ((mkRat (3953) 12500))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [37, 117, 27], ⟨areaIndex (1, 3, 7), true, ((mkRat (318647) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [31, 120, 98], ⟨areaIndex (3, 5, 7), true, ((mkRat (77411) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (7, 8, 4, 1, 5) true)) ⟨areaIndex (5, 7, 8), areaIndex (1, 5, 7), areaIndex (1, 7, 8), (mkRat (1023) 1000)⟩, [42, 101], ⟨areaIndex (1, 7, 8), true, ((mkRat (49653) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 126, 66, 2, 111, 23, 114], ⟨areaIndex (4, 5, 8), true, ((mkRat (8923) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 126, 66, 2, 112, 107, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (188733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [47, 20, 118, 124, 4, 18], ⟨areaIndex (3, 4, 6), true, ((mkRat (126547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [49, 27, 81, 125, 111, 23, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (24931) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [102, 123, 14, 2, 15, 113, 45], ⟨areaIndex (5, 6, 7), true, ((mkRat (3067) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [53, 120, 15, 118, 13, 32, 42], ⟨areaIndex (5, 6, 8), true, ((mkRat (39753) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [55, 130, 13, 9, 49, 115, 129], ⟨areaIndex (1, 5, 7), false, ((mkRat (20581) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 3, 7, false⟩, [56, 31, 121, 20, 127, 128], ⟨areaIndex (3, 6, 7), true, ((mkRat (99381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [136, 43, 27, 123, 48, 49], ⟨areaIndex (0, 1, 9), false, ((mkRat (33349) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [85, 122, 31, 132, 4, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (156081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [59, 40, 37, 30, 20, 106, 113], ⟨areaIndex (1, 6, 9), true, ((mkRat (31093) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [61, 135, 119, 31, 4, 9, 111], ⟨areaIndex (0, 4, 6), true, ((mkRat (339921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [61, 135, 119, 31, 18, 22, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (57383) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [62, 43, 40, 131, 141, 12, 15], ⟨areaIndex (0, 6, 9), true, ((mkRat (126171) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [35, 139, 143], ⟨areaIndex (0, 3, 9), true, ((mkRat (93813) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [130, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (16363) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [131, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (374733) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [27, 140, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (77593) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 38, 133], ⟨areaIndex (3, 4, 8), true, ((mkRat (62131) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [31, 137, 134], ⟨areaIndex (3, 5, 7), true, ((mkRat (315061) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 7, 8⟩), [23, 3, 129, 1, 50], ⟨areaIndex (1, 4, 7), true, ((mkRat (23473) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [18, 139, 20, 4, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (126551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [30, 0, 18, 144, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (132807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [151, 66, 31, 4, 85], ⟨areaIndex (0, 3, 6), true, ((mkRat (78041) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 7⟩), [149, 20, 31, 127, 56], ⟨areaIndex (3, 6, 7), true, ((mkRat (50119) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [126, 15, 31, 3, 20, 97, 53], ⟨areaIndex (1, 5, 6), true, ((mkRat (65363) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [30, 2, 146, 126, 144, 22, 51], ⟨areaIndex (1, 5, 9), true, ((mkRat (16383) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [156, 2, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (34983) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [31, 20, 155], ⟨areaIndex (1, 3, 5), true, ((mkRat (158363) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [37, 152, 27], ⟨areaIndex (1, 3, 7), true, ((mkRat (318807) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [31, 154, 134], ⟨areaIndex (3, 5, 7), true, ((mkRat (157959) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (7, 8, 4, 1, 5) true)) ⟨areaIndex (5, 7, 8), areaIndex (1, 5, 7), areaIndex (1, 7, 8), (mkRat (1023) 1000)⟩, [42, 136], ⟨areaIndex (1, 7, 8), true, ((mkRat (12423) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 158, 66, 2, 145, 23, 148], ⟨areaIndex (4, 5, 8), true, ((mkRat (7119) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 158, 66, 2, 146, 107, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (97579) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [49, 27, 81, 157, 145, 23, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (62963) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [138, 156, 14, 2, 15, 147, 45], ⟨areaIndex (5, 6, 7), true, ((mkRat (123309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [53, 154, 15, 153, 13, 32, 42], ⟨areaIndex (5, 6, 8), true, ((mkRat (198769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [55, 162, 13, 9, 49, 150, 161], ⟨areaIndex (1, 5, 7), false, ((mkRat (658557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 3, 7, false⟩, [56, 31, 155, 20, 159, 160], ⟨areaIndex (3, 6, 7), true, ((mkRat (50199) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [167, 43, 27, 156, 48, 49], ⟨areaIndex (0, 1, 9), false, ((mkRat (83371) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [59, 40, 37, 30, 20, 142, 147], ⟨areaIndex (1, 6, 9), true, ((mkRat (1953) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [61, 166, 119, 31, 4, 9, 145], ⟨areaIndex (0, 4, 6), true, ((mkRat (68277) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [62, 43, 40, 163, 171, 12, 15], ⟨areaIndex (0, 6, 9), true, ((mkRat (3949) 31250))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [35, 153, 172], ⟨areaIndex (0, 3, 9), true, ((mkRat (7509) 20000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [162, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (25863) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [163, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (190579) 500000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [27, 170, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (19437) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 38, 164], ⟨areaIndex (3, 4, 8), true, ((mkRat (155963) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [31, 168, 165], ⟨areaIndex (3, 5, 7), true, ((mkRat (316707) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [30, 0, 18, 173, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (66421) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 7⟩), [178, 20, 31, 159, 56], ⟨areaIndex (3, 6, 7), true, ((mkRat (100523) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [158, 15, 31, 3, 20, 97, 53], ⟨areaIndex (1, 5, 6), true, ((mkRat (130783) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [30, 2, 175, 158, 173, 22, 51], ⟨areaIndex (1, 5, 9), true, ((mkRat (16609) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [182, 2, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (35209) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [31, 20, 181], ⟨areaIndex (1, 3, 5), true, ((mkRat (316783) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [37, 179, 27], ⟨areaIndex (1, 3, 7), true, ((mkRat (159421) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [31, 180, 165], ⟨areaIndex (3, 5, 7), true, ((mkRat (9901) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 184, 66, 2, 174, 23, 177], ⟨areaIndex (4, 5, 8), true, ((mkRat (5741) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 184, 66, 2, 175, 107, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (12341) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [49, 27, 81, 183, 174, 23, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (126419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [169, 182, 14, 2, 15, 176, 45], ⟨areaIndex (5, 6, 7), true, ((mkRat (30849) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 3, 7, false⟩, [56, 31, 181, 20, 185, 186], ⟨areaIndex (3, 6, 7), true, ((mkRat (100549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [59, 40, 37, 30, 20, 142, 176], ⟨areaIndex (1, 6, 9), true, ((mkRat (5003) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [61, 166, 119, 31, 4, 9, 174], ⟨areaIndex (0, 4, 6), true, ((mkRat (5343) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [62, 43, 40, 188, 193, 12, 15], ⟨areaIndex (0, 6, 9), true, ((mkRat (31611) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [35, 153, 194], ⟨areaIndex (0, 3, 9), true, ((mkRat (187763) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [187, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (10391) 25000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [188, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (11983) 31250))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [27, 192, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (12443) 40000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 38, 189], ⟨areaIndex (3, 4, 8), true, ((mkRat (312419) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [31, 191, 190], ⟨areaIndex (3, 5, 7), true, ((mkRat (63389) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [30, 0, 18, 195, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (16607) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 7⟩), [200, 20, 31, 185, 56], ⟨areaIndex (3, 6, 7), true, ((mkRat (50283) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [184, 15, 31, 3, 20, 97, 53], ⟨areaIndex (1, 5, 6), true, ((mkRat (130789) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [30, 2, 197, 184, 195, 22, 51], ⟨areaIndex (1, 5, 9), true, ((mkRat (33371) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [204, 2, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (70571) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [31, 20, 203], ⟨areaIndex (1, 3, 5), true, ((mkRat (316789) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [37, 201, 27], ⟨areaIndex (1, 3, 7), true, ((mkRat (39857) 125000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [31, 202, 190], ⟨areaIndex (3, 5, 7), true, ((mkRat (158481) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 206, 66, 2, 196, 23, 199], ⟨areaIndex (4, 5, 8), true, ((mkRat (230343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 206, 66, 2, 197, 107, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (198273) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [49, 27, 81, 205, 196, 23, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (126609) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [169, 204, 14, 2, 15, 198, 45], ⟨areaIndex (5, 6, 7), true, ((mkRat (123407) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 3, 7, false⟩, [56, 31, 203, 20, 207, 208], ⟨areaIndex (3, 6, 7), true, ((mkRat (100571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [59, 40, 37, 30, 20, 142, 198], ⟨areaIndex (1, 6, 9), true, ((mkRat (62543) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [61, 166, 119, 31, 4, 9, 196], ⟨areaIndex (0, 4, 6), true, ((mkRat (342171) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [62, 43, 40, 210, 215, 12, 15], ⟨areaIndex (0, 6, 9), true, ((mkRat (63237) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [35, 153, 216], ⟨areaIndex (0, 3, 9), true, ((mkRat (93889) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [209, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (416343) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [210, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (384273) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [27, 214, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (155543) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 38, 211], ⟨areaIndex (3, 4, 8), true, ((mkRat (312609) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [31, 213, 212], ⟨areaIndex (3, 5, 7), true, ((mkRat (158489) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [30, 0, 18, 217, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (132861) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 7⟩), [222, 20, 31, 207, 56], ⟨areaIndex (3, 6, 7), true, ((mkRat (50287) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [206, 15, 31, 3, 20, 97, 53], ⟨areaIndex (1, 5, 6), true, ((mkRat (13079) 100000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [30, 2, 219, 206, 217, 22, 51], ⟨areaIndex (1, 5, 9), true, ((mkRat (83561) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [226, 2, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (176561) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [31, 20, 225], ⟨areaIndex (1, 3, 5), true, ((mkRat (31679) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [37, 223, 27], ⟨areaIndex (1, 3, 7), true, ((mkRat (318861) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [31, 224, 212], ⟨areaIndex (3, 5, 7), true, ((mkRat (316981) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 228, 66, 2, 218, 23, 221], ⟨areaIndex (4, 5, 8), true, ((mkRat (230613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 228, 66, 2, 219, 107, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (198563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [49, 27, 81, 227, 218, 23, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (126683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [169, 226, 14, 2, 15, 220, 45], ⟨areaIndex (5, 6, 7), true, ((mkRat (123409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 3, 7, false⟩, [56, 31, 225, 20, 229, 230], ⟨areaIndex (3, 6, 7), true, ((mkRat (4023) 40000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [61, 166, 119, 31, 4, 9, 218], ⟨areaIndex (0, 4, 6), true, ((mkRat (68451) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [62, 43, 40, 232, 236, 12, 15], ⟨areaIndex (0, 6, 9), true, ((mkRat (25297) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [35, 153, 237], ⟨areaIndex (0, 3, 9), true, ((mkRat (375567) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [231, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (416613) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [232, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (384563) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 38, 233], ⟨areaIndex (3, 4, 8), true, ((mkRat (312683) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [31, 235, 234], ⟨areaIndex (3, 5, 7), true, ((mkRat (39623) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 7⟩), [242, 20, 31, 229, 56], ⟨areaIndex (3, 6, 7), true, ((mkRat (3143) 31250))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [30, 2, 240, 228, 238, 22, 51], ⟨areaIndex (1, 5, 9), true, ((mkRat (10451) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [244, 2, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (5519) 15625))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [31, 243, 234], ⟨areaIndex (3, 5, 7), true, ((mkRat (63397) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 228, 66, 2, 239, 23, 241], ⟨areaIndex (4, 5, 8), true, ((mkRat (57679) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 228, 66, 2, 240, 107, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (99333) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [49, 27, 81, 245, 239, 23, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (126711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [61, 166, 119, 31, 4, 9, 239], ⟨areaIndex (0, 4, 6), true, ((mkRat (21393) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [62, 43, 40, 248, 250, 12, 15], ⟨areaIndex (0, 6, 9), true, ((mkRat (126489) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [35, 153, 251], ⟨areaIndex (0, 3, 9), true, ((mkRat (375571) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [247, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (104179) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [248, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (192333) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 38, 249], ⟨areaIndex (3, 4, 8), true, ((mkRat (312711) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [30, 2, 254, 228, 252, 22, 51], ⟨areaIndex (1, 5, 9), true, ((mkRat (669) 4000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [256, 2, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (1413) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 228, 66, 2, 253, 23, 255], ⟨areaIndex (4, 5, 8), true, ((mkRat (57689) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 228, 66, 2, 254, 107, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (198703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [49, 27, 81, 257, 253, 23, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (63361) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [258, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (104189) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [259, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (384703) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 38, 260], ⟨areaIndex (3, 4, 8), true, ((mkRat (156361) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 228, 66, 2, 261, 23, 263], ⟨areaIndex (4, 5, 8), true, ((mkRat (230771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 228, 66, 2, 262, 107, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (49679) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [61, 166, 119, 31, 4, 9, 261], ⟨areaIndex (0, 4, 6), true, ((mkRat (68461) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [62, 43, 40, 265, 266, 12, 15], ⟨areaIndex (0, 6, 9), true, ((mkRat (31623) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [35, 153, 267], ⟨areaIndex (0, 3, 9), true, ((mkRat (187787) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [264, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (416771) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [265, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (96179) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [30, 2, 270, 228, 268, 22, 51], ⟨areaIndex (1, 5, 9), true, ((mkRat (83633) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [271, 2, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (176633) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [49, 27, 81, 272, 269, 23, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (126727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [61, 166, 119, 31, 4, 9, 269], ⟨areaIndex (0, 4, 6), true, ((mkRat (342307) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 3 (0, 1, 7) false, [((mkRat (-347) 500), []), (1, [0, 8])]⟩,
    ⟨.endpoint 269 (0, 4, 8) false, [((mkRat (-416771) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 246 (3, 5, 7) false, [((mkRat (-63397) 200000), []), (1, [2, 4]), (-1, [2, 8]), (-1, [4, 9]), (-1, [5]), (1, [5, 8]), (1, [9])]⟩,
    ⟨.endpoint 273 (4, 8, 9) false, [((mkRat (-126727) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 27 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 274 (0, 4, 6) false, [((mkRat (-342307) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 270 (0, 4, 9) false, [((mkRat (-96179) 250000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 228 (1, 3, 5) false, [((mkRat (-31679) 100000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 20 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩],
    [⟨0, 8, true, ((mkRat (388683) 500000))⟩,
    ⟨1, 10, true, ((mkRat (511163) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (9259) 20000))⟩,
    ⟨3, 13, false, ((mkRat (83669) 100000))⟩,
    ⟨4, 13, false, ((mkRat (397219) 500000))⟩,
    ⟨5, 6, true, ((mkRat (22943) 62500))⟩,
    ⟨6, 12, true, ((mkRat (216759) 500000))⟩,
    ⟨7, 5, false, ((mkRat (496751) 1000000))⟩,
    ⟨8, 7, false, ((mkRat (68767) 125000))⟩,
    ⟨4, 13, false, ((mkRat (794297) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (496751) 1000000)), ((mkRat (22943) 62500), (mkRat (792861) 1000000)), ((mkRat (237893) 1000000), (mkRat (68767) 125000)), ((mkRat (388683) 500000), 1), ((mkRat (9259) 20000), (mkRat (880161) 1000000)), ((mkRat (511163) 1000000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (216759) 500000), (mkRat (105931) 125000)), ((mkRat (93699) 200000), (mkRat (794297) 1000000))]⟩⟩

def bittt_node_rmmppppmmmmpppmmmStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-181114914193) 1000000000000)),
    .box (0, 3, 6) true ((mkRat (-69211029389) 1000000000000)),
    .box (0, 3, 9) true ((mkRat (-36024948819) 125000000000)),
    .box (0, 4, 6) false ((mkRat (-18725029243) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-119793719613) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-826247529) 100000000000)),
    .box (1, 3, 5) false ((mkRat (-73940700633) 1000000000000)),
    .box (1, 5, 6) true ((mkRat (22944620187) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-26258011571) 250000000000)),
    .box (1, 5, 8) true ((mkRat (-125540338857) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (-38367593197) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (18608826759) 250000000000)),
    .box (1, 6, 8) true ((mkRat (-3785355117) 25000000000)),
    .box (1, 8, 9) false ((mkRat (-738360481) 200000000000)),
    .box (2, 4, 5) true ((mkRat (-62674290289) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-91170457531) 500000000000)),
    .box (2, 5, 8) false ((mkRat (-111684344597) 500000000000)),
    .box (2, 5, 9) false ((mkRat (-18436514151) 200000000000)),
    .box (3, 4, 5) true ((mkRat (-356864132991) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-81921242697) 200000000000)),
    .box (3, 5, 9) false ((mkRat (-646844353) 15625000000)),
    .box (3, 6, 8) false ((mkRat (405347317) 7812500000)),
    .box (4, 5, 7) true ((mkRat (-214719649201) 1000000000000)),
    .box (4, 5, 9) true ((mkRat (-11528361349) 200000000000)),
    .box (4, 6, 7) true ((mkRat (2094216981) 31250000000)),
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
    (.floor (0, 3, 4) true, ((mkRat (915969524779) 1000000000000))),
    (.floor (0, 3, 5) true, ((mkRat (181114914193) 1000000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (718891292591) 1000000000000))),
    (.floor (0, 3, 9) true, ((mkRat (36024948819) 125000000000))),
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
    (.floor (1, 3, 8) true, ((mkRat (360982418141) 1000000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (356864132991) 1000000000000))),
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
    (.cap (0, 3, 4) true .box, ((mkRat (989148819439) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (96923166469) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (399591780573) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (946752661453) 1000000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (392883338663) 500000000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (117589716907) 200000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (825145063129) 1000000000000))),
    (.cap (1, 5, 7) true .box, ((mkRat (133139702497) 200000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (86894711169) 125000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (17139820299) 25000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (97114964239) 125000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (346130778767) 500000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [51, 5, 9], ⟨areaIndex (3, 4, 5), false, ((mkRat (357517) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [56, 31, 20], ⟨areaIndex (1, 5, 6), false, ((mkRat (401949) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [61, 38, 44], ⟨areaIndex (3, 5, 9), false, ((mkRat (14773) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 13, 7, 9, 55], ⟨areaIndex (0, 3, 5), true, ((mkRat (38699) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [4, 13, 7, 9, 52], ⟨areaIndex (0, 4, 8), true, ((mkRat (313737) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [10, 13, 9, 16, 55], ⟨areaIndex (0, 5, 7), true, ((mkRat (2879) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 7, 8⟩), [23, 3, 26, 1, 50], ⟨areaIndex (1, 4, 7), true, ((mkRat (18629) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [18, 6, 20, 4, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (7123) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [30, 0, 18, 8, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (58567) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [70, 66, 31, 4, 63], ⟨areaIndex (0, 3, 6), true, ((mkRat (5999) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 8⟩), [32, 20, 31, 21, 56], ⟨areaIndex (3, 6, 8), true, ((mkRat (83437) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [28, 13, 32, 9, 52], ⟨areaIndex (4, 5, 8), true, ((mkRat (40333) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [19, 67, 32, 1, 21, 9, 51], ⟨areaIndex (1, 5, 8), true, ((mkRat (93841) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 9), [19, 11, 33, 1, 71, 9, 51], ⟨areaIndex (1, 5, 9), true, ((mkRat (115939) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 3 5 7 8), [42, 72, 36, 12, 32, 15, 60], ⟨areaIndex (0, 6, 8), true, ((mkRat (167787) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [19, 15, 31, 3, 20, 68, 53], ⟨areaIndex (1, 5, 6), true, ((mkRat (126627) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [28, 15, 31, 10, 70, 68, 53], ⟨areaIndex (4, 5, 6), true, ((mkRat (13871) 100000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [19, 41, 32, 24, 75, 30, 57], ⟨areaIndex (4, 5, 9), true, ((mkRat (130817) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [66, 46, 13, 37, 7, 43, 61], ⟨areaIndex (0, 7, 9), true, ((mkRat (30087) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [78, 2, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (312627) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [76, 2, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (301939) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [27, 49, 81], ⟨areaIndex (0, 1, 9), false, ((mkRat (67941) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [51, 66, 9], ⟨areaIndex (3, 4, 5), false, ((mkRat (351327) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [74, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (77533) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [80, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (316817) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [81, 17, 46], ⟨areaIndex (0, 7, 8), true, ((mkRat (76587) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [31, 20, 78], ⟨areaIndex (1, 3, 5), true, ((mkRat (312627) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 1, 4, 9, 3) false)) ⟨areaIndex (1, 3, 5), areaIndex (3, 5, 9), areaIndex (1, 5, 9), (mkRat (1023) 1000)⟩, [89, 65], ⟨areaIndex (1, 5, 9), true, ((mkRat (66021) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (7, 8, 4, 1, 5) true)) ⟨areaIndex (5, 7, 8), areaIndex (1, 5, 7), areaIndex (1, 7, 8), (mkRat (1023) 1000)⟩, [42, 58], ⟨areaIndex (1, 7, 8), true, ((mkRat (19489) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 3, 4, false⟩, [47, 89, 66, 2, 4, 18], ⟨areaIndex (3, 4, 5), true, ((mkRat (359351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 89, 66, 2, 86, 23, 29], ⟨areaIndex (4, 5, 8), true, ((mkRat (107781) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 89, 66, 2, 87, 24, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (10711) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [47, 20, 72, 82, 4, 18], ⟨areaIndex (3, 4, 6), true, ((mkRat (125333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [49, 27, 81, 83, 86, 23, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (24739) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 7, false⟩, [50, 75, 13, 2, 3, 88], ⟨areaIndex (0, 5, 7), true, ((mkRat (29599) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [84, 90, 14, 2, 15, 25, 45], ⟨areaIndex (5, 6, 7), true, ((mkRat (5923) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [53, 34, 15, 72, 13, 32, 42], ⟨areaIndex (5, 6, 8), true, ((mkRat (98921) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [53, 34, 15, 72, 14, 33, 43], ⟨areaIndex (5, 6, 9), true, ((mkRat (28661) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [54, 73, 77, 72, 1, 18, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (108077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [55, 93, 13, 9, 49, 69, 91], ⟨areaIndex (1, 5, 7), false, ((mkRat (5271) 8000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [102, 43, 27, 90, 48, 49], ⟨areaIndex (0, 1, 9), false, ((mkRat (667077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [85, 79, 31, 95, 4, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (155747) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [59, 40, 37, 30, 20, 101, 25], ⟨areaIndex (1, 6, 9), true, ((mkRat (1199) 10000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [61, 99, 73, 31, 4, 9, 86], ⟨areaIndex (0, 4, 6), true, ((mkRat (4223) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [61, 99, 73, 31, 18, 22, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (14333) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [61, 44, 38, 33, 18, 22, 23], ⟨areaIndex (1, 4, 9), true, ((mkRat (6449) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [62, 43, 40, 94, 106, 12, 15], ⟨areaIndex (0, 6, 9), true, ((mkRat (31473) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(3, 8, 4, 1, 5), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 5, 8) false [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (1, 3, 8) true .box), ((mkRat (825145063129) 1000000000000))⟩, ⟨.seed (.cost (1, 3, 5) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 5, 8) true .box), ((mkRat (152407962547) 250000000000))⟩⟩) ⟨areaIndex (3, 5, 8), areaIndex (1, 3, 5), areaIndex (1, 3, 8), (mkRat (20164) 15625)⟩, [32, 56], ⟨areaIndex (1, 3, 8), true, ((mkRat (188907) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [35, 104, 109], ⟨areaIndex (0, 3, 9), true, ((mkRat (374639) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [93, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (200781) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [94, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (5584) 15625))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [27, 105, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (3059) 10000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 38, 96], ⟨areaIndex (3, 4, 8), true, ((mkRat (61939) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [31, 35, 100], ⟨areaIndex (3, 5, 9), true, ((mkRat (75161) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 7, 8⟩), [23, 3, 91, 1, 50], ⟨areaIndex (1, 4, 7), true, ((mkRat (93671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [18, 104, 20, 4, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (31621) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [30, 0, 18, 111, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (16587) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [118, 66, 31, 4, 85], ⟨areaIndex (0, 3, 6), true, ((mkRat (4877) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 8⟩), [32, 20, 31, 110, 56], ⟨areaIndex (3, 6, 8), true, ((mkRat (2649) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 3, 5, 7⟩), [31, 114, 20, 98, 64], ⟨areaIndex (3, 6, 7), true, ((mkRat (19637) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [89, 15, 31, 3, 20, 97, 53], ⟨areaIndex (1, 5, 6), true, ((mkRat (130917) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [92, 15, 31, 10, 118, 97, 53], ⟨areaIndex (4, 5, 6), true, ((mkRat (28263) 200000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [30, 2, 113, 89, 111, 22, 51], ⟨areaIndex (1, 5, 9), true, ((mkRat (78459) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [123, 2, 12], ⟨areaIndex (0, 1, 6), true, ((mkRat (316917) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [125, 2, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (171459) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [31, 20, 123], ⟨areaIndex (1, 3, 5), true, ((mkRat (316917) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [37, 119, 27], ⟨areaIndex (1, 3, 7), true, ((mkRat (39837) 125000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [31, 122, 98], ⟨areaIndex (3, 5, 7), true, ((mkRat (61929) 200000))⟩⟩,
    ⟨.support (.relation (.supportPent (7, 8, 4, 1, 5) true)) ⟨areaIndex (5, 7, 8), areaIndex (1, 5, 7), areaIndex (1, 7, 8), (mkRat (1023) 1000)⟩, [42, 102], ⟨areaIndex (1, 7, 8), true, ((mkRat (49653) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 128, 66, 2, 112, 23, 115], ⟨areaIndex (4, 5, 8), true, ((mkRat (56277) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 128, 66, 2, 113, 108, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (189057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [47, 20, 120, 126, 4, 18], ⟨areaIndex (3, 4, 6), true, ((mkRat (126547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [49, 27, 81, 127, 112, 23, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (125143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [103, 125, 14, 2, 15, 114, 45], ⟨areaIndex (5, 6, 7), true, ((mkRat (122681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [53, 122, 15, 120, 13, 32, 42], ⟨areaIndex (5, 6, 8), true, ((mkRat (199259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [53, 122, 15, 120, 14, 116, 43], ⟨areaIndex (5, 6, 9), true, ((mkRat (117163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [55, 132, 13, 9, 49, 117, 131], ⟨areaIndex (1, 5, 7), false, ((mkRat (20581) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 3, 7, false⟩, [56, 31, 123, 20, 129, 130], ⟨areaIndex (3, 6, 7), true, ((mkRat (99389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [139, 43, 27, 125, 48, 49], ⟨areaIndex (0, 1, 9), false, ((mkRat (33349) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [85, 124, 31, 134, 4, 66], ⟨areaIndex (0, 3, 6), true, ((mkRat (156081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [59, 40, 37, 30, 20, 107, 114], ⟨areaIndex (1, 6, 9), true, ((mkRat (6219) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [61, 137, 121, 31, 4, 9, 112], ⟨areaIndex (0, 4, 6), true, ((mkRat (68201) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 4, true⟩, [61, 137, 121, 31, 18, 22, 23], ⟨areaIndex (1, 4, 6), true, ((mkRat (5741) 50000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [62, 43, 40, 133, 144, 12, 15], ⟨areaIndex (0, 6, 9), true, ((mkRat (126317) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [35, 142, 146], ⟨areaIndex (0, 3, 9), true, ((mkRat (187699) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [132, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (102777) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [133, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (375057) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [27, 143, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (15519) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 38, 135], ⟨areaIndex (3, 4, 8), true, ((mkRat (311143) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [31, 140, 136], ⟨areaIndex (3, 5, 7), true, ((mkRat (31507) 100000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [31, 35, 138], ⟨areaIndex (3, 5, 9), true, ((mkRat (303163) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 4, 7, 8⟩), [23, 3, 131, 1, 50], ⟨areaIndex (1, 4, 7), true, ((mkRat (23473) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [18, 142, 20, 4, 47], ⟨areaIndex (3, 4, 6), true, ((mkRat (126551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [30, 0, 18, 147, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (132833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [155, 66, 31, 4, 85], ⟨areaIndex (0, 3, 6), true, ((mkRat (78041) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 7⟩), [152, 20, 31, 129, 56], ⟨areaIndex (3, 6, 7), true, ((mkRat (100247) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [128, 15, 31, 3, 20, 97, 53], ⟨areaIndex (1, 5, 6), true, ((mkRat (16427) 125000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [30, 2, 149, 128, 147, 22, 51], ⟨areaIndex (1, 5, 9), true, ((mkRat (41051) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [160, 2, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (87551) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [31, 20, 159], ⟨areaIndex (1, 3, 5), true, ((mkRat (39677) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [37, 156, 27], ⟨areaIndex (1, 3, 7), true, ((mkRat (318833) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [31, 158, 136], ⟨areaIndex (3, 5, 7), true, ((mkRat (39491) 125000))⟩⟩,
    ⟨.support (.relation (.supportPent (7, 8, 4, 1, 5) true)) ⟨areaIndex (5, 7, 8), areaIndex (1, 5, 7), areaIndex (1, 7, 8), (mkRat (1023) 1000)⟩, [42, 139], ⟨areaIndex (1, 7, 8), true, ((mkRat (12423) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 162, 66, 2, 148, 23, 151], ⟨areaIndex (4, 5, 8), true, ((mkRat (114413) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 162, 66, 2, 149, 108, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (195491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [49, 27, 81, 161, 148, 23, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (126137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [141, 160, 14, 2, 15, 150, 45], ⟨areaIndex (5, 6, 7), true, ((mkRat (12331) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [53, 158, 15, 157, 13, 32, 42], ⟨areaIndex (5, 6, 8), true, ((mkRat (199263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [53, 158, 15, 157, 14, 153, 43], ⟨areaIndex (5, 6, 9), true, ((mkRat (7341) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [55, 166, 13, 9, 49, 154, 165], ⟨areaIndex (1, 5, 7), false, ((mkRat (658557) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 3, 7, false⟩, [56, 31, 159, 20, 163, 164], ⟨areaIndex (3, 6, 7), true, ((mkRat (25101) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [172, 43, 27, 160, 48, 49], ⟨areaIndex (0, 1, 9), false, ((mkRat (83371) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 6, false⟩, [59, 40, 37, 30, 20, 145, 150], ⟨areaIndex (1, 6, 9), true, ((mkRat (1) 8))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [61, 170, 121, 31, 4, 9, 148], ⟨areaIndex (0, 4, 6), true, ((mkRat (42769) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [62, 43, 40, 167, 176, 12, 15], ⟨areaIndex (0, 6, 9), true, ((mkRat (126471) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [35, 157, 177], ⟨areaIndex (0, 3, 9), true, ((mkRat (375553) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [166, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (207413) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [167, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (381491) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 7) 9), [27, 175, 45], ⟨areaIndex (1, 6, 7), true, ((mkRat (311) 1000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 38, 168], ⟨areaIndex (3, 4, 8), true, ((mkRat (312137) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [31, 173, 169], ⟨areaIndex (3, 5, 7), true, ((mkRat (158357) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [31, 35, 171], ⟨areaIndex (3, 5, 9), true, ((mkRat (9483) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [30, 0, 18, 178, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (132861) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 7⟩), [183, 20, 31, 163, 56], ⟨areaIndex (3, 6, 7), true, ((mkRat (6283) 62500))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [162, 15, 31, 3, 20, 97, 53], ⟨areaIndex (1, 5, 6), true, ((mkRat (65737) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [30, 2, 180, 162, 178, 22, 51], ⟨areaIndex (1, 5, 9), true, ((mkRat (166473) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [188, 2, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (352473) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [31, 20, 187], ⟨areaIndex (1, 3, 5), true, ((mkRat (158737) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [37, 185, 27], ⟨areaIndex (1, 3, 7), true, ((mkRat (318861) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [31, 186, 169], ⟨areaIndex (3, 5, 7), true, ((mkRat (158419) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 190, 66, 2, 179, 23, 182], ⟨areaIndex (4, 5, 8), true, ((mkRat (3598) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 190, 66, 2, 180, 108, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (197797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [49, 27, 81, 189, 179, 23, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (5061) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [174, 188, 14, 2, 15, 181, 45], ⟨areaIndex (5, 6, 7), true, ((mkRat (123397) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [53, 186, 15, 157, 14, 184, 43], ⟨areaIndex (5, 6, 9), true, ((mkRat (11749) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 3, 7, false⟩, [56, 31, 187, 20, 191, 192], ⟨areaIndex (3, 6, 7), true, ((mkRat (100553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [61, 170, 121, 31, 4, 9, 179], ⟨areaIndex (0, 4, 6), true, ((mkRat (342597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [62, 43, 40, 194, 199, 12, 15], ⟨areaIndex (0, 6, 9), true, ((mkRat (126531) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [35, 157, 200], ⟨areaIndex (0, 3, 9), true, ((mkRat (375613) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [193, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (26017) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [194, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (383797) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 38, 195], ⟨areaIndex (3, 4, 8), true, ((mkRat (12501) 40000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [31, 198, 196], ⟨areaIndex (3, 5, 7), true, ((mkRat (6339) 20000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [31, 35, 197], ⟨areaIndex (3, 5, 9), true, ((mkRat (30349) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 7⟩), [205, 20, 31, 191, 56], ⟨areaIndex (3, 6, 7), true, ((mkRat (10057) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [190, 15, 31, 3, 20, 97, 53], ⟨areaIndex (1, 5, 6), true, ((mkRat (131481) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [30, 2, 203, 190, 201, 22, 51], ⟨areaIndex (1, 5, 9), true, ((mkRat (167241) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [209, 2, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (353241) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [31, 20, 208], ⟨areaIndex (1, 3, 5), true, ((mkRat (317481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 211, 66, 2, 202, 23, 204], ⟨areaIndex (4, 5, 8), true, ((mkRat (230829) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 211, 66, 2, 203, 108, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (198619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [49, 27, 81, 210, 202, 23, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (5067) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [53, 207, 15, 157, 14, 206, 43], ⟨areaIndex (5, 6, 9), true, ((mkRat (58747) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [61, 170, 121, 31, 4, 9, 202], ⟨areaIndex (0, 4, 6), true, ((mkRat (34277) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [62, 43, 40, 213, 216, 12, 15], ⟨areaIndex (0, 6, 9), true, ((mkRat (63277) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [35, 157, 217], ⟨areaIndex (0, 3, 9), true, ((mkRat (93909) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [212, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (416829) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [213, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (384619) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 38, 214], ⟨areaIndex (3, 4, 8), true, ((mkRat (12507) 40000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [31, 35, 215], ⟨areaIndex (3, 5, 9), true, ((mkRat (151747) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [211, 15, 31, 3, 20, 97, 53], ⟨areaIndex (1, 5, 6), true, ((mkRat (65741) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [30, 2, 220, 211, 218, 22, 51], ⟨areaIndex (1, 5, 9), true, ((mkRat (16751) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [224, 2, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (35351) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [31, 20, 223], ⟨areaIndex (1, 3, 5), true, ((mkRat (158741) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 226, 66, 2, 219, 23, 221], ⟨areaIndex (4, 5, 8), true, ((mkRat (231043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 226, 66, 2, 220, 108, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (3108) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [49, 27, 81, 225, 219, 23, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (126733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [61, 170, 121, 31, 4, 9, 219], ⟨areaIndex (0, 4, 6), true, ((mkRat (342837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [62, 43, 40, 228, 230, 12, 15], ⟨areaIndex (0, 6, 9), true, ((mkRat (126563) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [35, 157, 231], ⟨areaIndex (0, 3, 9), true, ((mkRat (75129) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [227, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (417043) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [228, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (24057) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 38, 229], ⟨areaIndex (3, 4, 8), true, ((mkRat (312733) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [30, 2, 234, 226, 232, 22, 51], ⟨areaIndex (1, 5, 9), true, ((mkRat (33521) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [236, 2, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (70721) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 226, 66, 2, 233, 23, 235], ⟨areaIndex (4, 5, 8), true, ((mkRat (1849) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 226, 66, 2, 234, 108, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (24877) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [49, 27, 81, 237, 233, 23, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (31689) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [61, 170, 121, 31, 4, 9, 233], ⟨areaIndex (0, 4, 6), true, ((mkRat (171431) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [62, 43, 40, 239, 241, 12, 15], ⟨areaIndex (0, 6, 9), true, ((mkRat (126567) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [35, 157, 242], ⟨areaIndex (0, 3, 9), true, ((mkRat (375649) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [238, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (3337) 8000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [239, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (48127) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 38, 240], ⟨areaIndex (3, 4, 8), true, ((mkRat (78189) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [30, 2, 245, 226, 243, 22, 51], ⟨areaIndex (1, 5, 9), true, ((mkRat (167639) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [247, 2, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (353639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 226, 66, 2, 244, 23, 246], ⟨areaIndex (4, 5, 8), true, ((mkRat (231157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 226, 66, 2, 245, 108, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (199053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [49, 27, 81, 248, 244, 23, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (31691) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [249, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (417157) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [250, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (385053) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [30, 38, 251], ⟨areaIndex (3, 4, 8), true, ((mkRat (78191) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 226, 66, 2, 252, 23, 254], ⟨areaIndex (4, 5, 8), true, ((mkRat (231169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 226, 66, 2, 253, 108, 30], ⟨areaIndex (4, 5, 9), true, ((mkRat (99533) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [255, 9, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (417169) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [256, 9, 14], ⟨areaIndex (0, 4, 9), true, ((mkRat (192533) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [61, 170, 121, 31, 4, 9, 257], ⟨areaIndex (0, 4, 6), true, ((mkRat (342877) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 257 (0, 4, 8) false, [((mkRat (-417169) 1000000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 259 (0, 4, 6) false, [((mkRat (-342877) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 258 (0, 4, 9) false, [((mkRat (-192533) 500000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 226 (1, 3, 5) false, [((mkRat (-158741) 500000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 222 (3, 5, 9) false, [((mkRat (-151747) 500000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 38 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 20 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩],
    [⟨0, 10, true, ((mkRat (511561) 1000000))⟩,
    ⟨1, 6, true, ((mkRat (183829) 500000))⟩,
    ⟨2, 12, true, ((mkRat (108467) 250000))⟩,
    ⟨3, 5, false, ((mkRat (496059) 1000000))⟩,
    ⟨4, 13, true, ((mkRat (234323) 500000))⟩,
    ⟨5, 12, false, ((mkRat (211857) 250000))⟩,
    ⟨6, 7, false, ((mkRat (137437) 250000))⟩,
    ⟨2, 12, true, ((mkRat (108471) 250000))⟩],
    [((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (496059) 1000000)), ((mkRat (183829) 500000), (mkRat (792861) 1000000)), ((mkRat (237893) 1000000), (mkRat (137437) 250000)), ((mkRat (388683) 500000), 1), ((mkRat (9259) 20000), (mkRat (880161) 1000000)), ((mkRat (511561) 1000000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (108471) 250000), (mkRat (211857) 250000)), ((mkRat (234323) 500000), (mkRat (794297) 1000000))]⟩⟩

def bittt_node_rmmppppmmmmpppmmmStage0Input : Box := [((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (259819) 500000)), ((mkRat (18249) 50000), (mkRat (792861) 1000000)), ((mkRat (237893) 1000000), (mkRat (55157) 100000)), ((mkRat (11586) 15625), 1), ((mkRat (57007) 125000), (mkRat (880161) 1000000)), ((mkRat (493559) 1000000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (422373) 1000000), (mkRat (105931) 125000)), ((mkRat (93699) 200000), (mkRat (853621) 1000000))]

def bittt_node_rmmppppmmmmpppmmmStage0Facts0 : List SFact := (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))

def bittt_node_rmmppppmmmmpppmmmStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmmStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmmStage0Facts1 : List SFact := bittt_node_rmmppppmmmmpppmmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmStage0Facts0
theorem bittt_node_rmmppppmmmmpppmmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts0 bittt_node_rmmppppmmmmpppmmmStage0SignData1 = some bittt_node_rmmppppmmmmpppmmmStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmmStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmmStage0Facts2 : List SFact := bittt_node_rmmppppmmmmpppmmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmStage0Facts1
theorem bittt_node_rmmppppmmmmpppmmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts1 bittt_node_rmmppppmmmmpppmmmStage0SignData2 = some bittt_node_rmmppppmmmmpppmmmStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmmStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmmStage0Facts3 : List SFact := bittt_node_rmmppppmmmmpppmmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmStage0Facts2
theorem bittt_node_rmmppppmmmmpppmmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts2 bittt_node_rmmppppmmmmpppmmmStage0SignData3 = some bittt_node_rmmppppmmmmpppmmmStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmmStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmmStage0Facts4 : List SFact := bittt_node_rmmppppmmmmpppmmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmStage0Facts3
theorem bittt_node_rmmppppmmmmpppmmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts3 bittt_node_rmmppppmmmmpppmmmStage0SignData4 = some bittt_node_rmmppppmmmmpppmmmStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmStage0SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmmStage0.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppmmmStage0Facts5 : List SFact := bittt_node_rmmppppmmmmpppmmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmStage0Facts4
theorem bittt_node_rmmppppmmmmpppmmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts4 bittt_node_rmmppppmmmmpppmmmStage0SignData5 = some bittt_node_rmmppppmmmmpppmmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts0 bittt_node_rmmppppmmmmpppmmmStage0.signs = some bittt_node_rmmppppmmmmpppmmmStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmmStage0SignData1 ++ (bittt_node_rmmppppmmmmpppmmmStage0SignData2 ++ (bittt_node_rmmppppmmmmpppmmmStage0SignData3 ++ (bittt_node_rmmppppmmmmpppmmmStage0SignData4 ++ (bittt_node_rmmppppmmmmpppmmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts0 steps = some bittt_node_rmmppppmmmmpppmmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmmStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmStage0Signs4_checked (bittt_node_rmmppppmmmmpppmmmStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmmStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Seeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmStage0.area.seeds (56,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Seeds_checked : bittt_node_rmmppppmmmmpppmmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmStage0Seeds0_checked, bittt_node_rmmppppmmmmpppmmmStage0Seeds1_checked, bittt_node_rmmppppmmmmpppmmmStage0Seeds2_checked, bittt_node_rmmppppmmmmpppmmmStage0Seeds3_checked, bittt_node_rmmppppmmmmpppmmmStage0Seeds4_checked, bittt_node_rmmppppmmmmpppmmmStage0Seeds5_checked, bittt_node_rmmppppmmmmpppmmmStage0Seeds6_checked, bittt_node_rmmppppmmmmpppmmmStage0Seeds7_checked]

def bittt_node_rmmppppmmmmpppmmmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (915969524779) 1000000000000))⟩,
    ⟨35, true, ((mkRat (181114914193) 1000000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (718891292591) 1000000000000))⟩,
    ⟨39, true, ((mkRat (36024948819) 125000000000))⟩,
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
    ⟨138, true, ((mkRat (349011574913) 1000000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (279) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (168180624447) 500000000000))⟩,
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
    ⟨34, false, ((mkRat (989148819439) 1000000000000))⟩,
    ⟨35, false, ((mkRat (101500566469) 200000000000))⟩,
    ⟨37, false, ((mkRat (12545613591) 15625000000))⟩,
    ⟨38, false, ((mkRat (948586452529) 1000000000000))⟩,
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
    ⟨48, true, ((mkRat (74897) 250000))⟩,
    ⟨57, true, ((mkRat (2879) 25000))⟩,
    ⟨147, true, ((mkRat (18629) 200000))⟩,
    ⟨346, true, ((mkRat (7123) 62500))⟩,
    ⟨139, true, ((mkRat (58567) 500000))⟩,
    ⟨36, true, ((mkRat (5999) 40000))⟩,
    ⟨368, true, ((mkRat (8249) 50000))⟩,
    ⟨458, true, ((mkRat (188813) 1000000))⟩,
    ⟨158, true, ((mkRat (91283) 500000))⟩,
    ⟨159, true, ((mkRat (115939) 1000000))⟩,
    ⟨68, true, ((mkRat (167787) 1000000))⟩,
    ⟨156, true, ((mkRat (63019) 500000))⟩,
    ⟨456, true, ((mkRat (13569) 100000))⟩,
    ⟨459, true, ((mkRat (407) 3125))⟩,
    ⟨79, true, ((mkRat (30087) 250000))⟩,
    ⟨16, true, ((mkRat (156019) 500000))⟩,
    ⟨19, true, ((mkRat (301939) 1000000))⟩,
    ⟨19, false, ((mkRat (67941) 100000))⟩,
    ⟨345, false, ((mkRat (351327) 500000))⟩,
    ⟨48, true, ((mkRat (374813) 1000000))⟩,
    ⟨49, true, ((mkRat (3953) 12500))⟩,
    ⟨78, true, ((mkRat (76587) 250000))⟩,
    ⟨135, true, ((mkRat (156019) 500000))⟩,
    ⟨159, true, ((mkRat (65897) 500000))⟩,
    ⟨178, true, ((mkRat (19489) 200000))⟩,
    ⟨345, true, ((mkRat (358747) 1000000))⟩,
    ⟨458, true, ((mkRat (1687) 8000))⟩,
    ⟨459, true, ((mkRat (171027) 1000000))⟩,
    ⟨346, true, ((mkRat (125333) 1000000))⟩,
    ⟨489, true, ((mkRat (30589) 250000))⟩,
    ⟨57, true, ((mkRat (29599) 250000))⟩,
    ⟨567, true, ((mkRat (5923) 50000))⟩,
    ⟨568, true, ((mkRat (98677) 500000))⟩,
    ⟨146, true, ((mkRat (6753) 62500))⟩,
    ⟨157, false, ((mkRat (5271) 8000))⟩,
    ⟨19, false, ((mkRat (667077) 1000000))⟩,
    ⟨36, true, ((mkRat (155747) 1000000))⟩,
    ⟨169, true, ((mkRat (14987) 125000))⟩,
    ⟨46, true, ((mkRat (67157) 200000))⟩,
    ⟨146, true, ((mkRat (114611) 1000000))⟩,
    ⟨149, true, ((mkRat (6449) 62500))⟩,
    ⟨69, true, ((mkRat (7851) 62500))⟩,
    ⟨138, true, ((mkRat (188907) 500000))⟩,
    ⟨39, true, ((mkRat (374363) 1000000))⟩,
    ⟨48, true, ((mkRat (127) 320))⟩,
    ⟨49, true, ((mkRat (357027) 1000000))⟩,
    ⟨167, true, ((mkRat (38237) 125000))⟩,
    ⟨348, true, ((mkRat (77089) 250000))⟩,
    ⟨147, true, ((mkRat (93671) 1000000))⟩,
    ⟨346, true, ((mkRat (31621) 250000))⟩,
    ⟨139, true, ((mkRat (132647) 1000000))⟩,
    ⟨36, true, ((mkRat (4877) 31250))⟩,
    ⟨368, true, ((mkRat (2649) 15625))⟩,
    ⟨367, true, ((mkRat (12273) 125000))⟩,
    ⟨156, true, ((mkRat (407) 3125))⟩,
    ⟨456, true, ((mkRat (140587) 1000000))⟩,
    ⟨159, true, ((mkRat (156569) 1000000))⟩,
    ⟨16, true, ((mkRat (3953) 12500))⟩,
    ⟨19, true, ((mkRat (342569) 1000000))⟩,
    ⟨135, true, ((mkRat (3953) 12500))⟩,
    ⟨137, true, ((mkRat (318647) 1000000))⟩,
    ⟨357, true, ((mkRat (77411) 250000))⟩,
    ⟨178, true, ((mkRat (49653) 500000))⟩,
    ⟨458, true, ((mkRat (8923) 40000))⟩,
    ⟨459, true, ((mkRat (188733) 1000000))⟩,
    ⟨346, true, ((mkRat (126547) 1000000))⟩,
    ⟨489, true, ((mkRat (24931) 200000))⟩,
    ⟨567, true, ((mkRat (3067) 25000))⟩,
    ⟨568, true, ((mkRat (39753) 200000))⟩,
    ⟨157, false, ((mkRat (20581) 31250))⟩,
    ⟨367, true, ((mkRat (99381) 1000000))⟩,
    ⟨19, false, ((mkRat (33349) 50000))⟩,
    ⟨36, true, ((mkRat (156081) 1000000))⟩,
    ⟨169, true, ((mkRat (31093) 250000))⟩,
    ⟨46, true, ((mkRat (339921) 1000000))⟩,
    ⟨146, true, ((mkRat (57383) 500000))⟩,
    ⟨69, true, ((mkRat (126171) 1000000))⟩,
    ⟨39, true, ((mkRat (93813) 250000))⟩,
    ⟨48, true, ((mkRat (16363) 40000))⟩,
    ⟨49, true, ((mkRat (374733) 1000000))⟩,
    ⟨167, true, ((mkRat (77593) 250000))⟩,
    ⟨348, true, ((mkRat (62131) 200000))⟩,
    ⟨357, true, ((mkRat (315061) 1000000))⟩,
    ⟨147, true, ((mkRat (23473) 250000))⟩,
    ⟨346, true, ((mkRat (126551) 1000000))⟩,
    ⟨139, true, ((mkRat (132807) 1000000))⟩,
    ⟨36, true, ((mkRat (78041) 500000))⟩,
    ⟨367, true, ((mkRat (50119) 500000))⟩,
    ⟨156, true, ((mkRat (65363) 500000))⟩,
    ⟨159, true, ((mkRat (16383) 100000))⟩,
    ⟨19, true, ((mkRat (34983) 100000))⟩,
    ⟨135, true, ((mkRat (158363) 500000))⟩,
    ⟨137, true, ((mkRat (318807) 1000000))⟩,
    ⟨357, true, ((mkRat (157959) 500000))⟩,
    ⟨178, true, ((mkRat (12423) 125000))⟩,
    ⟨458, true, ((mkRat (7119) 31250))⟩,
    ⟨459, true, ((mkRat (97579) 500000))⟩,
    ⟨489, true, ((mkRat (62963) 500000))⟩,
    ⟨567, true, ((mkRat (123309) 1000000))⟩,
    ⟨568, true, ((mkRat (198769) 1000000))⟩,
    ⟨157, false, ((mkRat (658557) 1000000))⟩,
    ⟨367, true, ((mkRat (50199) 500000))⟩,
    ⟨19, false, ((mkRat (83371) 125000))⟩,
    ⟨169, true, ((mkRat (1953) 15625))⟩,
    ⟨46, true, ((mkRat (68277) 200000))⟩,
    ⟨69, true, ((mkRat (3949) 31250))⟩,
    ⟨39, true, ((mkRat (7509) 20000))⟩,
    ⟨48, true, ((mkRat (25863) 62500))⟩,
    ⟨49, true, ((mkRat (190579) 500000))⟩,
    ⟨167, true, ((mkRat (19437) 62500))⟩,
    ⟨348, true, ((mkRat (155963) 500000))⟩,
    ⟨357, true, ((mkRat (316707) 1000000))⟩,
    ⟨139, true, ((mkRat (66421) 500000))⟩,
    ⟨367, true, ((mkRat (100523) 1000000))⟩,
    ⟨156, true, ((mkRat (130783) 1000000))⟩,
    ⟨159, true, ((mkRat (16609) 100000))⟩,
    ⟨19, true, ((mkRat (35209) 100000))⟩,
    ⟨135, true, ((mkRat (316783) 1000000))⟩,
    ⟨137, true, ((mkRat (159421) 500000))⟩,
    ⟨357, true, ((mkRat (9901) 31250))⟩,
    ⟨458, true, ((mkRat (5741) 25000))⟩,
    ⟨459, true, ((mkRat (12341) 62500))⟩,
    ⟨489, true, ((mkRat (126419) 1000000))⟩,
    ⟨567, true, ((mkRat (30849) 250000))⟩,
    ⟨367, true, ((mkRat (100549) 1000000))⟩,
    ⟨169, true, ((mkRat (5003) 40000))⟩,
    ⟨46, true, ((mkRat (5343) 15625))⟩,
    ⟨69, true, ((mkRat (31611) 250000))⟩,
    ⟨39, true, ((mkRat (187763) 500000))⟩,
    ⟨48, true, ((mkRat (10391) 25000))⟩,
    ⟨49, true, ((mkRat (11983) 31250))⟩,
    ⟨167, true, ((mkRat (12443) 40000))⟩,
    ⟨348, true, ((mkRat (312419) 1000000))⟩,
    ⟨357, true, ((mkRat (63389) 200000))⟩,
    ⟨139, true, ((mkRat (16607) 125000))⟩,
    ⟨367, true, ((mkRat (50283) 500000))⟩,
    ⟨156, true, ((mkRat (130789) 1000000))⟩,
    ⟨159, true, ((mkRat (33371) 200000))⟩,
    ⟨19, true, ((mkRat (70571) 200000))⟩,
    ⟨135, true, ((mkRat (316789) 1000000))⟩,
    ⟨137, true, ((mkRat (39857) 125000))⟩,
    ⟨357, true, ((mkRat (158481) 500000))⟩,
    ⟨458, true, ((mkRat (230343) 1000000))⟩,
    ⟨459, true, ((mkRat (198273) 1000000))⟩,
    ⟨489, true, ((mkRat (126609) 1000000))⟩,
    ⟨567, true, ((mkRat (123407) 1000000))⟩,
    ⟨367, true, ((mkRat (100571) 1000000))⟩,
    ⟨169, true, ((mkRat (62543) 500000))⟩,
    ⟨46, true, ((mkRat (342171) 1000000))⟩,
    ⟨69, true, ((mkRat (63237) 500000))⟩,
    ⟨39, true, ((mkRat (93889) 250000))⟩,
    ⟨48, true, ((mkRat (416343) 1000000))⟩,
    ⟨49, true, ((mkRat (384273) 1000000))⟩,
    ⟨167, true, ((mkRat (155543) 500000))⟩,
    ⟨348, true, ((mkRat (312609) 1000000))⟩,
    ⟨357, true, ((mkRat (158489) 500000))⟩,
    ⟨139, true, ((mkRat (132861) 1000000))⟩,
    ⟨367, true, ((mkRat (50287) 500000))⟩,
    ⟨156, true, ((mkRat (13079) 100000))⟩,
    ⟨159, true, ((mkRat (83561) 500000))⟩,
    ⟨19, true, ((mkRat (176561) 500000))⟩,
    ⟨135, true, ((mkRat (31679) 100000))⟩,
    ⟨137, true, ((mkRat (318861) 1000000))⟩,
    ⟨357, true, ((mkRat (316981) 1000000))⟩,
    ⟨458, true, ((mkRat (230613) 1000000))⟩,
    ⟨459, true, ((mkRat (198563) 1000000))⟩,
    ⟨489, true, ((mkRat (126683) 1000000))⟩,
    ⟨567, true, ((mkRat (123409) 1000000))⟩,
    ⟨367, true, ((mkRat (4023) 40000))⟩,
    ⟨46, true, ((mkRat (68451) 200000))⟩,
    ⟨69, true, ((mkRat (25297) 200000))⟩,
    ⟨39, true, ((mkRat (375567) 1000000))⟩,
    ⟨48, true, ((mkRat (416613) 1000000))⟩,
    ⟨49, true, ((mkRat (384563) 1000000))⟩,
    ⟨348, true, ((mkRat (312683) 1000000))⟩,
    ⟨357, true, ((mkRat (39623) 125000))⟩,
    ⟨367, true, ((mkRat (3143) 31250))⟩,
    ⟨159, true, ((mkRat (10451) 62500))⟩,
    ⟨19, true, ((mkRat (5519) 15625))⟩,
    ⟨357, true, ((mkRat (63397) 200000))⟩,
    ⟨458, true, ((mkRat (57679) 250000))⟩,
    ⟨459, true, ((mkRat (99333) 500000))⟩,
    ⟨489, true, ((mkRat (126711) 1000000))⟩,
    ⟨46, true, ((mkRat (21393) 62500))⟩,
    ⟨69, true, ((mkRat (126489) 1000000))⟩,
    ⟨39, true, ((mkRat (375571) 1000000))⟩,
    ⟨48, true, ((mkRat (104179) 250000))⟩,
    ⟨49, true, ((mkRat (192333) 500000))⟩,
    ⟨348, true, ((mkRat (312711) 1000000))⟩,
    ⟨159, true, ((mkRat (669) 4000))⟩,
    ⟨19, true, ((mkRat (1413) 4000))⟩,
    ⟨458, true, ((mkRat (57689) 250000))⟩,
    ⟨459, true, ((mkRat (198703) 1000000))⟩,
    ⟨489, true, ((mkRat (63361) 500000))⟩,
    ⟨48, true, ((mkRat (104189) 250000))⟩,
    ⟨49, true, ((mkRat (384703) 1000000))⟩,
    ⟨348, true, ((mkRat (156361) 500000))⟩,
    ⟨458, true, ((mkRat (230771) 1000000))⟩,
    ⟨459, true, ((mkRat (49679) 250000))⟩,
    ⟨46, true, ((mkRat (68461) 200000))⟩,
    ⟨69, true, ((mkRat (31623) 250000))⟩,
    ⟨39, true, ((mkRat (187787) 500000))⟩,
    ⟨48, true, ((mkRat (416771) 1000000))⟩,
    ⟨49, true, ((mkRat (96179) 250000))⟩,
    ⟨159, true, ((mkRat (83633) 500000))⟩,
    ⟨19, true, ((mkRat (176633) 500000))⟩,
    ⟨489, true, ((mkRat (126727) 1000000))⟩,
    ⟨46, true, ((mkRat (342307) 1000000))⟩]
theorem bittt_node_rmmppppmmmmpppmmmStage0Records_eq : bittt_node_rmmppppmmmmpppmmmStage0Records = bittt_node_rmmppppmmmmpppmmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmmmStage0Area0_checked :
    bittt_node_rmmppppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Area1_checked :
    bittt_node_rmmppppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Area2_checked :
    bittt_node_rmmppppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Area3_checked :
    bittt_node_rmmppppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Area4_checked :
    bittt_node_rmmppppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Area5_checked :
    bittt_node_rmmppppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Area6_checked :
    bittt_node_rmmppppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Area7_checked :
    bittt_node_rmmppppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Area8_checked :
    bittt_node_rmmppppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Area9_checked :
    bittt_node_rmmppppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Area10_checked :
    bittt_node_rmmppppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Area11_checked :
    bittt_node_rmmppppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Area12_checked :
    bittt_node_rmmppppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Area13_checked :
    bittt_node_rmmppppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Area14_checked :
    bittt_node_rmmppppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Area15_checked :
    bittt_node_rmmppppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Area16_checked :
    bittt_node_rmmppppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Area17_checked :
    bittt_node_rmmppppmmmmpppmmmStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmStage0Records (204,8) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Area_checked :
    bittt_node_rmmppppmmmmpppmmmStage0.area.check .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 8)] bittt_node_rmmppppmmmmpppmmmStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmStage0Area0_checked, bittt_node_rmmppppmmmmpppmmmStage0Area1_checked, bittt_node_rmmppppmmmmpppmmmStage0Area2_checked, bittt_node_rmmppppmmmmpppmmmStage0Area3_checked, bittt_node_rmmppppmmmmpppmmmStage0Area4_checked, bittt_node_rmmppppmmmmpppmmmStage0Area5_checked, bittt_node_rmmppppmmmmpppmmmStage0Area6_checked, bittt_node_rmmppppmmmmpppmmmStage0Area7_checked, bittt_node_rmmppppmmmmpppmmmStage0Area8_checked, bittt_node_rmmppppmmmmpppmmmStage0Area9_checked, bittt_node_rmmppppmmmmpppmmmStage0Area10_checked, bittt_node_rmmppppmmmmpppmmmStage0Area11_checked, bittt_node_rmmppppmmmmpppmmmStage0Area12_checked, bittt_node_rmmppppmmmmpppmmmStage0Area13_checked, bittt_node_rmmppppmmmmpppmmmStage0Area14_checked, bittt_node_rmmppppmmmmpppmmmStage0Area15_checked, bittt_node_rmmppppmmmmpppmmmStage0Area16_checked, bittt_node_rmmppppmmmmpppmmmStage0Area17_checked]

theorem bittt_node_rmmppppmmmmpppmmmStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmStage0.coordinate.factors (8,1)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Factors_checked : bittt_node_rmmppppmmmmpppmmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmStage0Factors0_checked, bittt_node_rmmppppmmmmpppmmmStage0Factors1_checked]

def bittt_node_rmmppppmmmmpppmmmStage0CutData1 : List Cut := (bittt_node_rmmppppmmmmpppmmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppmmmStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (259819) 500000)), ((mkRat (18249) 50000), (mkRat (792861) 1000000)), ((mkRat (237893) 1000000), (mkRat (55157) 100000)), ((mkRat (388683) 500000), 1), ((mkRat (9259) 20000), (mkRat (880161) 1000000)), ((mkRat (511163) 1000000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (422373) 1000000), (mkRat (105931) 125000)), ((mkRat (93699) 200000), (mkRat (397219) 500000))]
theorem bittt_node_rmmppppmmmmpppmmmStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0CutData1 = some bittt_node_rmmppppmmmmpppmmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmStage0CutData2 : List Cut := (bittt_node_rmmppppmmmmpppmmmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmpppmmmStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (496751) 1000000)), ((mkRat (22943) 62500), (mkRat (792861) 1000000)), ((mkRat (237893) 1000000), (mkRat (68767) 125000)), ((mkRat (388683) 500000), 1), ((mkRat (9259) 20000), (mkRat (880161) 1000000)), ((mkRat (511163) 1000000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (216759) 500000), (mkRat (105931) 125000)), ((mkRat (93699) 200000), (mkRat (794297) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmStage0CutBox1 bittt_node_rmmppppmmmmpppmmmStage0CutData2 = some bittt_node_rmmppppmmmmpppmmmStage0CutBox2 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0.coordinate.updates = some bittt_node_rmmppppmmmmpppmmmStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppmmmStage0CutData1 ++ (bittt_node_rmmppppmmmmpppmmmStage0CutData2)
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppmmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppmmmStage0CutBox2 = bittt_node_rmmppppmmmmpppmmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmStage0Input updates = some bittt_node_rmmppppmmmmpppmmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppmmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmStage0Cut1_checked (bittt_node_rmmppppmmmmpppmmmStage0Cut2_checked)))

theorem bittt_node_rmmppppmmmmpppmmmStage0Coordinate_checked :
    bittt_node_rmmppppmmmmpppmmmStage0.coordinate.check .bittt bittt_node_rmmppppmmmmpppmmmStage0Input bittt_node_rmmppppmmmmpppmmmStage0Facts5 bittt_node_rmmppppmmmmpppmmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmmmStage0Factors_checked bittt_node_rmmppppmmmmpppmmmStage0Cuts_checked

theorem bittt_node_rmmppppmmmmpppmmmStage0_checked : bittt_node_rmmppppmmmmpppmmmStage0.check .bittt bittt_node_rmmppppmmmmpppmmmStage0Input (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmmmStage0Signs_checked bittt_node_rmmppppmmmmpppmmmStage0Area_checked (bittt_node_rmmppppmmmmpppmmmStage0Records_eq ▸ bittt_node_rmmppppmmmmpppmmmStage0Coordinate_checked)

def bittt_node_rmmppppmmmmpppmmmStage1Input : Box := [((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (496751) 1000000)), ((mkRat (22943) 62500), (mkRat (792861) 1000000)), ((mkRat (237893) 1000000), (mkRat (68767) 125000)), ((mkRat (388683) 500000), 1), ((mkRat (9259) 20000), (mkRat (880161) 1000000)), ((mkRat (511163) 1000000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (216759) 500000), (mkRat (105931) 125000)), ((mkRat (93699) 200000), (mkRat (794297) 1000000))]

def bittt_node_rmmppppmmmmpppmmmStage1Facts0 : List SFact := (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))

def bittt_node_rmmppppmmmmpppmmmStage1SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmmStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmmStage1Facts1 : List SFact := bittt_node_rmmppppmmmmpppmmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmStage1Facts0
theorem bittt_node_rmmppppmmmmpppmmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts0 bittt_node_rmmppppmmmmpppmmmStage1SignData1 = some bittt_node_rmmppppmmmmpppmmmStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmStage1SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmmStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmmStage1Facts2 : List SFact := bittt_node_rmmppppmmmmpppmmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmStage1Facts1
theorem bittt_node_rmmppppmmmmpppmmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts1 bittt_node_rmmppppmmmmpppmmmStage1SignData2 = some bittt_node_rmmppppmmmmpppmmmStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmStage1SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmmStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmmStage1Facts3 : List SFact := bittt_node_rmmppppmmmmpppmmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmStage1Facts2
theorem bittt_node_rmmppppmmmmpppmmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts2 bittt_node_rmmppppmmmmpppmmmStage1SignData3 = some bittt_node_rmmppppmmmmpppmmmStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmStage1SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmmStage1.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmmStage1Facts4 : List SFact := bittt_node_rmmppppmmmmpppmmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmStage1Facts3
theorem bittt_node_rmmppppmmmmpppmmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts3 bittt_node_rmmppppmmmmpppmmmStage1SignData4 = some bittt_node_rmmppppmmmmpppmmmStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmStage1SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmmStage1.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppmmmStage1Facts5 : List SFact := bittt_node_rmmppppmmmmpppmmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmStage1Facts4
theorem bittt_node_rmmppppmmmmpppmmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts4 bittt_node_rmmppppmmmmpppmmmStage1SignData5 = some bittt_node_rmmppppmmmmpppmmmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts0 bittt_node_rmmppppmmmmpppmmmStage1.signs = some bittt_node_rmmppppmmmmpppmmmStage1Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmmStage1SignData1 ++ (bittt_node_rmmppppmmmmpppmmmStage1SignData2 ++ (bittt_node_rmmppppmmmmpppmmmStage1SignData3 ++ (bittt_node_rmmppppmmmmpppmmmStage1SignData4 ++ (bittt_node_rmmppppmmmmpppmmmStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts0 steps = some bittt_node_rmmppppmmmmpppmmmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmmStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmStage1Signs4_checked (bittt_node_rmmppppmmmmpppmmmStage1Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmmStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage1Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage1Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage1Seeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmStage1.area.seeds (56,7)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage1Seeds_checked : bittt_node_rmmppppmmmmpppmmmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmStage1Seeds0_checked, bittt_node_rmmppppmmmmpppmmmStage1Seeds1_checked, bittt_node_rmmppppmmmmpppmmmStage1Seeds2_checked, bittt_node_rmmppppmmmmpppmmmStage1Seeds3_checked, bittt_node_rmmppppmmmmpppmmmStage1Seeds4_checked, bittt_node_rmmppppmmmmpppmmmStage1Seeds5_checked, bittt_node_rmmppppmmmmpppmmmStage1Seeds6_checked, bittt_node_rmmppppmmmmpppmmmStage1Seeds7_checked]

def bittt_node_rmmppppmmmmpppmmmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (915969524779) 1000000000000))⟩,
    ⟨35, true, ((mkRat (181114914193) 1000000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (718891292591) 1000000000000))⟩,
    ⟨39, true, ((mkRat (36024948819) 125000000000))⟩,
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
    ⟨138, true, ((mkRat (360982418141) 1000000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (279) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (356864132991) 1000000000000))⟩,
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
    ⟨34, false, ((mkRat (989148819439) 1000000000000))⟩,
    ⟨35, false, ((mkRat (96923166469) 200000000000))⟩,
    ⟨37, false, ((mkRat (399591780573) 500000000000))⟩,
    ⟨38, false, ((mkRat (946752661453) 1000000000000))⟩,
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
    ⟨48, true, ((mkRat (313737) 1000000))⟩,
    ⟨57, true, ((mkRat (2879) 25000))⟩,
    ⟨147, true, ((mkRat (18629) 200000))⟩,
    ⟨346, true, ((mkRat (7123) 62500))⟩,
    ⟨139, true, ((mkRat (58567) 500000))⟩,
    ⟨36, true, ((mkRat (5999) 40000))⟩,
    ⟨368, true, ((mkRat (83437) 500000))⟩,
    ⟨458, true, ((mkRat (40333) 200000))⟩,
    ⟨158, true, ((mkRat (93841) 500000))⟩,
    ⟨159, true, ((mkRat (115939) 1000000))⟩,
    ⟨68, true, ((mkRat (167787) 1000000))⟩,
    ⟨156, true, ((mkRat (126627) 1000000))⟩,
    ⟨456, true, ((mkRat (13871) 100000))⟩,
    ⟨459, true, ((mkRat (130817) 1000000))⟩,
    ⟨79, true, ((mkRat (30087) 250000))⟩,
    ⟨16, true, ((mkRat (312627) 1000000))⟩,
    ⟨19, true, ((mkRat (301939) 1000000))⟩,
    ⟨19, false, ((mkRat (67941) 100000))⟩,
    ⟨345, false, ((mkRat (351327) 500000))⟩,
    ⟨48, true, ((mkRat (77533) 200000))⟩,
    ⟨49, true, ((mkRat (316817) 1000000))⟩,
    ⟨78, true, ((mkRat (76587) 250000))⟩,
    ⟨135, true, ((mkRat (312627) 1000000))⟩,
    ⟨159, true, ((mkRat (66021) 500000))⟩,
    ⟨178, true, ((mkRat (19489) 200000))⟩,
    ⟨345, true, ((mkRat (359351) 1000000))⟩,
    ⟨458, true, ((mkRat (107781) 500000))⟩,
    ⟨459, true, ((mkRat (10711) 62500))⟩,
    ⟨346, true, ((mkRat (125333) 1000000))⟩,
    ⟨489, true, ((mkRat (24739) 200000))⟩,
    ⟨57, true, ((mkRat (29599) 250000))⟩,
    ⟨567, true, ((mkRat (5923) 50000))⟩,
    ⟨568, true, ((mkRat (98921) 500000))⟩,
    ⟨569, true, ((mkRat (28661) 250000))⟩,
    ⟨146, true, ((mkRat (108077) 1000000))⟩,
    ⟨157, false, ((mkRat (5271) 8000))⟩,
    ⟨19, false, ((mkRat (667077) 1000000))⟩,
    ⟨36, true, ((mkRat (155747) 1000000))⟩,
    ⟨169, true, ((mkRat (1199) 10000))⟩,
    ⟨46, true, ((mkRat (4223) 12500))⟩,
    ⟨146, true, ((mkRat (14333) 125000))⟩,
    ⟨149, true, ((mkRat (6449) 62500))⟩,
    ⟨69, true, ((mkRat (31473) 250000))⟩,
    ⟨138, true, ((mkRat (188907) 500000))⟩,
    ⟨39, true, ((mkRat (374639) 1000000))⟩,
    ⟨48, true, ((mkRat (200781) 500000))⟩,
    ⟨49, true, ((mkRat (5584) 15625))⟩,
    ⟨167, true, ((mkRat (3059) 10000))⟩,
    ⟨348, true, ((mkRat (61939) 200000))⟩,
    ⟨359, true, ((mkRat (75161) 250000))⟩,
    ⟨147, true, ((mkRat (93671) 1000000))⟩,
    ⟨346, true, ((mkRat (31621) 250000))⟩,
    ⟨139, true, ((mkRat (16587) 125000))⟩,
    ⟨36, true, ((mkRat (4877) 31250))⟩,
    ⟨368, true, ((mkRat (2649) 15625))⟩,
    ⟨367, true, ((mkRat (19637) 200000))⟩,
    ⟨156, true, ((mkRat (130917) 1000000))⟩,
    ⟨456, true, ((mkRat (28263) 200000))⟩,
    ⟨159, true, ((mkRat (78459) 500000))⟩,
    ⟨16, true, ((mkRat (316917) 1000000))⟩,
    ⟨19, true, ((mkRat (171459) 500000))⟩,
    ⟨135, true, ((mkRat (316917) 1000000))⟩,
    ⟨137, true, ((mkRat (39837) 125000))⟩,
    ⟨357, true, ((mkRat (61929) 200000))⟩,
    ⟨178, true, ((mkRat (49653) 500000))⟩,
    ⟨458, true, ((mkRat (56277) 250000))⟩,
    ⟨459, true, ((mkRat (189057) 1000000))⟩,
    ⟨346, true, ((mkRat (126547) 1000000))⟩,
    ⟨489, true, ((mkRat (125143) 1000000))⟩,
    ⟨567, true, ((mkRat (122681) 1000000))⟩,
    ⟨568, true, ((mkRat (199259) 1000000))⟩,
    ⟨569, true, ((mkRat (117163) 1000000))⟩,
    ⟨157, false, ((mkRat (20581) 31250))⟩,
    ⟨367, true, ((mkRat (99389) 1000000))⟩,
    ⟨19, false, ((mkRat (33349) 50000))⟩,
    ⟨36, true, ((mkRat (156081) 1000000))⟩,
    ⟨169, true, ((mkRat (6219) 50000))⟩,
    ⟨46, true, ((mkRat (68201) 200000))⟩,
    ⟨146, true, ((mkRat (5741) 50000))⟩,
    ⟨69, true, ((mkRat (126317) 1000000))⟩,
    ⟨39, true, ((mkRat (187699) 500000))⟩,
    ⟨48, true, ((mkRat (102777) 250000))⟩,
    ⟨49, true, ((mkRat (375057) 1000000))⟩,
    ⟨167, true, ((mkRat (15519) 50000))⟩,
    ⟨348, true, ((mkRat (311143) 1000000))⟩,
    ⟨357, true, ((mkRat (31507) 100000))⟩,
    ⟨359, true, ((mkRat (303163) 1000000))⟩,
    ⟨147, true, ((mkRat (23473) 250000))⟩,
    ⟨346, true, ((mkRat (126551) 1000000))⟩,
    ⟨139, true, ((mkRat (132833) 1000000))⟩,
    ⟨36, true, ((mkRat (78041) 500000))⟩,
    ⟨367, true, ((mkRat (100247) 1000000))⟩,
    ⟨156, true, ((mkRat (16427) 125000))⟩,
    ⟨159, true, ((mkRat (41051) 250000))⟩,
    ⟨19, true, ((mkRat (87551) 250000))⟩,
    ⟨135, true, ((mkRat (39677) 125000))⟩,
    ⟨137, true, ((mkRat (318833) 1000000))⟩,
    ⟨357, true, ((mkRat (39491) 125000))⟩,
    ⟨178, true, ((mkRat (12423) 125000))⟩,
    ⟨458, true, ((mkRat (114413) 500000))⟩,
    ⟨459, true, ((mkRat (195491) 1000000))⟩,
    ⟨489, true, ((mkRat (126137) 1000000))⟩,
    ⟨567, true, ((mkRat (12331) 100000))⟩,
    ⟨568, true, ((mkRat (199263) 1000000))⟩,
    ⟨569, true, ((mkRat (7341) 62500))⟩,
    ⟨157, false, ((mkRat (658557) 1000000))⟩,
    ⟨367, true, ((mkRat (25101) 250000))⟩,
    ⟨19, false, ((mkRat (83371) 125000))⟩,
    ⟨169, true, ((mkRat (1) 8))⟩,
    ⟨46, true, ((mkRat (42769) 125000))⟩,
    ⟨69, true, ((mkRat (126471) 1000000))⟩,
    ⟨39, true, ((mkRat (375553) 1000000))⟩,
    ⟨48, true, ((mkRat (207413) 500000))⟩,
    ⟨49, true, ((mkRat (381491) 1000000))⟩,
    ⟨167, true, ((mkRat (311) 1000))⟩,
    ⟨348, true, ((mkRat (312137) 1000000))⟩,
    ⟨357, true, ((mkRat (158357) 500000))⟩,
    ⟨359, true, ((mkRat (9483) 31250))⟩,
    ⟨139, true, ((mkRat (132861) 1000000))⟩,
    ⟨367, true, ((mkRat (6283) 62500))⟩,
    ⟨156, true, ((mkRat (65737) 500000))⟩,
    ⟨159, true, ((mkRat (166473) 1000000))⟩,
    ⟨19, true, ((mkRat (352473) 1000000))⟩,
    ⟨135, true, ((mkRat (158737) 500000))⟩,
    ⟨137, true, ((mkRat (318861) 1000000))⟩,
    ⟨357, true, ((mkRat (158419) 500000))⟩,
    ⟨458, true, ((mkRat (3598) 15625))⟩,
    ⟨459, true, ((mkRat (197797) 1000000))⟩,
    ⟨489, true, ((mkRat (5061) 40000))⟩,
    ⟨567, true, ((mkRat (123397) 1000000))⟩,
    ⟨569, true, ((mkRat (11749) 100000))⟩,
    ⟨367, true, ((mkRat (100553) 1000000))⟩,
    ⟨46, true, ((mkRat (342597) 1000000))⟩,
    ⟨69, true, ((mkRat (126531) 1000000))⟩,
    ⟨39, true, ((mkRat (375613) 1000000))⟩,
    ⟨48, true, ((mkRat (26017) 62500))⟩,
    ⟨49, true, ((mkRat (383797) 1000000))⟩,
    ⟨348, true, ((mkRat (12501) 40000))⟩,
    ⟨357, true, ((mkRat (6339) 20000))⟩,
    ⟨359, true, ((mkRat (30349) 100000))⟩,
    ⟨367, true, ((mkRat (10057) 100000))⟩,
    ⟨156, true, ((mkRat (131481) 1000000))⟩,
    ⟨159, true, ((mkRat (167241) 1000000))⟩,
    ⟨19, true, ((mkRat (353241) 1000000))⟩,
    ⟨135, true, ((mkRat (317481) 1000000))⟩,
    ⟨458, true, ((mkRat (230829) 1000000))⟩,
    ⟨459, true, ((mkRat (198619) 1000000))⟩,
    ⟨489, true, ((mkRat (5067) 40000))⟩,
    ⟨569, true, ((mkRat (58747) 500000))⟩,
    ⟨46, true, ((mkRat (34277) 100000))⟩,
    ⟨69, true, ((mkRat (63277) 500000))⟩,
    ⟨39, true, ((mkRat (93909) 250000))⟩,
    ⟨48, true, ((mkRat (416829) 1000000))⟩,
    ⟨49, true, ((mkRat (384619) 1000000))⟩,
    ⟨348, true, ((mkRat (12507) 40000))⟩,
    ⟨359, true, ((mkRat (151747) 500000))⟩,
    ⟨156, true, ((mkRat (65741) 500000))⟩,
    ⟨159, true, ((mkRat (16751) 100000))⟩,
    ⟨19, true, ((mkRat (35351) 100000))⟩,
    ⟨135, true, ((mkRat (158741) 500000))⟩,
    ⟨458, true, ((mkRat (231043) 1000000))⟩,
    ⟨459, true, ((mkRat (3108) 15625))⟩,
    ⟨489, true, ((mkRat (126733) 1000000))⟩,
    ⟨46, true, ((mkRat (342837) 1000000))⟩,
    ⟨69, true, ((mkRat (126563) 1000000))⟩,
    ⟨39, true, ((mkRat (75129) 200000))⟩,
    ⟨48, true, ((mkRat (417043) 1000000))⟩,
    ⟨49, true, ((mkRat (24057) 62500))⟩,
    ⟨348, true, ((mkRat (312733) 1000000))⟩,
    ⟨159, true, ((mkRat (33521) 200000))⟩,
    ⟨19, true, ((mkRat (70721) 200000))⟩,
    ⟨458, true, ((mkRat (1849) 8000))⟩,
    ⟨459, true, ((mkRat (24877) 125000))⟩,
    ⟨489, true, ((mkRat (31689) 250000))⟩,
    ⟨46, true, ((mkRat (171431) 500000))⟩,
    ⟨69, true, ((mkRat (126567) 1000000))⟩,
    ⟨39, true, ((mkRat (375649) 1000000))⟩,
    ⟨48, true, ((mkRat (3337) 8000))⟩,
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
theorem bittt_node_rmmppppmmmmpppmmmStage1Records_eq : bittt_node_rmmppppmmmmpppmmmStage1Records = bittt_node_rmmppppmmmmpppmmmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmmmStage1Area0_checked :
    bittt_node_rmmppppmmmmpppmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage1Area1_checked :
    bittt_node_rmmppppmmmmpppmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage1Area2_checked :
    bittt_node_rmmppppmmmmpppmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage1Area3_checked :
    bittt_node_rmmppppmmmmpppmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage1Area4_checked :
    bittt_node_rmmppppmmmmpppmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage1Area5_checked :
    bittt_node_rmmppppmmmmpppmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage1Area6_checked :
    bittt_node_rmmppppmmmmpppmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage1Area7_checked :
    bittt_node_rmmppppmmmmpppmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage1Area8_checked :
    bittt_node_rmmppppmmmmpppmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage1Area9_checked :
    bittt_node_rmmppppmmmmpppmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage1Area10_checked :
    bittt_node_rmmppppmmmmpppmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage1Area11_checked :
    bittt_node_rmmppppmmmmpppmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage1Area12_checked :
    bittt_node_rmmppppmmmmpppmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage1Area13_checked :
    bittt_node_rmmppppmmmmpppmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage1Area14_checked :
    bittt_node_rmmppppmmmmpppmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage1Area15_checked :
    bittt_node_rmmppppmmmmpppmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage1Area16_checked :
    bittt_node_rmmppppmmmmpppmmmStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmStage1Records (192,5) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage1Area_checked :
    bittt_node_rmmppppmmmmpppmmmStage1.area.check .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmmmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 5)] bittt_node_rmmppppmmmmpppmmmStage1Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmmmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmStage1Area0_checked, bittt_node_rmmppppmmmmpppmmmStage1Area1_checked, bittt_node_rmmppppmmmmpppmmmStage1Area2_checked, bittt_node_rmmppppmmmmpppmmmStage1Area3_checked, bittt_node_rmmppppmmmmpppmmmStage1Area4_checked, bittt_node_rmmppppmmmmpppmmmStage1Area5_checked, bittt_node_rmmppppmmmmpppmmmStage1Area6_checked, bittt_node_rmmppppmmmmpppmmmStage1Area7_checked, bittt_node_rmmppppmmmmpppmmmStage1Area8_checked, bittt_node_rmmppppmmmmpppmmmStage1Area9_checked, bittt_node_rmmppppmmmmpppmmmStage1Area10_checked, bittt_node_rmmppppmmmmpppmmmStage1Area11_checked, bittt_node_rmmppppmmmmpppmmmStage1Area12_checked, bittt_node_rmmppppmmmmpppmmmStage1Area13_checked, bittt_node_rmmppppmmmmpppmmmStage1Area14_checked, bittt_node_rmmppppmmmmpppmmmStage1Area15_checked, bittt_node_rmmppppmmmmpppmmmStage1Area16_checked]

theorem bittt_node_rmmppppmmmmpppmmmStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmStage1.coordinate.factors (0,7)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage1Factors_checked : bittt_node_rmmppppmmmmpppmmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmStage1Records) = true := by
  apply list_all_of_slices [(0, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmStage1Factors0_checked]

def bittt_node_rmmppppmmmmpppmmmStage1CutData1 : List Cut := (bittt_node_rmmppppmmmmpppmmmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppmmmStage1CutBox1 : Box := [((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (496059) 1000000)), ((mkRat (183829) 500000), (mkRat (792861) 1000000)), ((mkRat (237893) 1000000), (mkRat (68767) 125000)), ((mkRat (388683) 500000), 1), ((mkRat (9259) 20000), (mkRat (880161) 1000000)), ((mkRat (511561) 1000000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (108467) 250000), (mkRat (105931) 125000)), ((mkRat (234323) 500000), (mkRat (794297) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1CutData1 = some bittt_node_rmmppppmmmmpppmmmStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmStage1CutData2 : List Cut := (bittt_node_rmmppppmmmmpppmmmStage1.coordinate.updates.drop 5).take 3
def bittt_node_rmmppppmmmmpppmmmStage1CutBox2 : Box := [((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (496059) 1000000)), ((mkRat (183829) 500000), (mkRat (792861) 1000000)), ((mkRat (237893) 1000000), (mkRat (137437) 250000)), ((mkRat (388683) 500000), 1), ((mkRat (9259) 20000), (mkRat (880161) 1000000)), ((mkRat (511561) 1000000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (108471) 250000), (mkRat (211857) 250000)), ((mkRat (234323) 500000), (mkRat (794297) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmStage1CutBox1 bittt_node_rmmppppmmmmpppmmmStage1CutData2 = some bittt_node_rmmppppmmmmpppmmmStage1CutBox2 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1.coordinate.updates = some bittt_node_rmmppppmmmmpppmmmStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppmmmStage1CutData1 ++ (bittt_node_rmmppppmmmmpppmmmStage1CutData2)
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppmmmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppmmmStage1CutBox2 = bittt_node_rmmppppmmmmpppmmmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmStage1Input updates = some bittt_node_rmmppppmmmmpppmmmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppmmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmStage1Cut1_checked (bittt_node_rmmppppmmmmpppmmmStage1Cut2_checked)))

theorem bittt_node_rmmppppmmmmpppmmmStage1Coordinate_checked :
    bittt_node_rmmppppmmmmpppmmmStage1.coordinate.check .bittt bittt_node_rmmppppmmmmpppmmmStage1Input bittt_node_rmmppppmmmmpppmmmStage1Facts5 bittt_node_rmmppppmmmmpppmmmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmmmStage1Factors_checked bittt_node_rmmppppmmmmpppmmmStage1Cuts_checked

theorem bittt_node_rmmppppmmmmpppmmmStage1_checked : bittt_node_rmmppppmmmmpppmmmStage1.check .bittt bittt_node_rmmppppmmmmpppmmmStage1Input (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmmmStage1Signs_checked bittt_node_rmmppppmmmmpppmmmStage1Area_checked (bittt_node_rmmppppmmmmpppmmmStage1Records_eq ▸ bittt_node_rmmppppmmmmpppmmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
