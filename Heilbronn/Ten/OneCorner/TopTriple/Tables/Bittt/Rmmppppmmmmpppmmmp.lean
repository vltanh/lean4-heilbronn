module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppmmmmpppmmmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmpppmmmpStage0 : Stage :=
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
    .support ⟨(4, 6, 7), [], 2, ((2, 6, 7), false)⟩ 0 2 true,
    .support ⟨(4, 6, 8), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(3, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (17139820299) 25000000000))],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (915969524779) 1000000000000))),
    (.floor (0, 3, 5) true, ((mkRat (181114914193) 1000000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (718891292591) 1000000000000))),
    (.floor (0, 3, 9) true, ((mkRat (72088711393) 250000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 2, 9) true [6], ((mkRat (279) 1000))),
    (.floor (1, 3, 4) true, ((mkRat (178077649183) 1000000000000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [9], ((mkRat (279) 1000))),
    (.floor (1, 3, 8) true, ((mkRat (361253060927) 1000000000000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 5) true, ((mkRat (95413386733) 1000000000000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (2, 5, 7) false [6], ((mkRat (279) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (357484048043) 1000000000000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (446379) 500000))),
    (.cap (0, 1, 4) false .box, ((mkRat (176306760009) 500000000000))),
    (.cap (0, 1, 5) false .box, ((mkRat (93318654603) 500000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (446379) 500000))),
    (.cap (0, 1, 8) false .box, ((mkRat (392884494261) 500000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (94967578629) 500000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (446379) 500000))),
    (.cap (0, 2, 7) true .box, ((mkRat (392885387019) 500000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989148819439) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (96784766469) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (399591780573) 500000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (19035499229) 20000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (392883338663) 500000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (59550654009) 100000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (273646911) 500000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (88725147339) 100000000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (442007147) 500000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (538966139901) 1000000000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (117589716907) 200000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (96999) 125000))),
    (.cap (1, 3, 8) true .box, ((mkRat (825145063129) 1000000000000))),
    (.cap (1, 4, 9) false .box, ((mkRat (174160631367) 500000000000))),
    (.cap (1, 5, 7) true .box, ((mkRat (133139702497) 200000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (86894711169) 125000000000))),
    (.cap (3, 5, 7) false .box, ((mkRat (17139820299) 25000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (97114964239) 125000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (346130778767) 500000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [70, 7, 11], ⟨areaIndex (3, 4, 5), false, ((mkRat (357517) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [87, 52, 59], ⟨areaIndex (3, 5, 9), false, ((mkRat (14773) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [5, 0, 67, 63, 70], ⟨areaIndex (0, 1, 2), true, ((mkRat (419211) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [6, 16, 9, 11, 74], ⟨areaIndex (0, 3, 5), true, ((mkRat (38699) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [6, 16, 9, 11, 71], ⟨areaIndex (0, 4, 8), true, ((mkRat (62837) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [13, 16, 11, 19, 74], ⟨areaIndex (0, 5, 7), true, ((mkRat (2879) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [22, 34, 24, 32, 78], ⟨areaIndex (1, 4, 7), true, ((mkRat (102361) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 6⟩), [39, 91, 23, 5, 76], ⟨areaIndex (0, 2, 6), true, ((mkRat (47291) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [40, 23, 39, 24, 76], ⟨areaIndex (2, 6, 7), true, ((mkRat (82669) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [21, 6, 79, 67, 62], ⟨areaIndex (2, 3, 4), true, ((mkRat (42897) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [26, 8, 28, 6, 62], ⟨areaIndex (3, 4, 6), true, ((mkRat (7123) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [46, 0, 26, 10, 70], ⟨areaIndex (1, 3, 9), true, ((mkRat (58581) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [99, 92, 47, 6, 89], ⟨areaIndex (0, 3, 6), true, ((mkRat (5999) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 5, 7, 8⟩), [38, 48, 36, 50, 86], ⟨areaIndex (2, 3, 8), true, ((mkRat (107083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [98, 12, 39, 6, 68], ⟨areaIndex (3, 4, 6), true, ((mkRat (149041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [43, 16, 48, 11, 71], ⟨areaIndex (4, 5, 8), true, ((mkRat (202073) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [53, 3, 95, 19, 73], ⟨areaIndex (1, 7, 8), true, ((mkRat (97817) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 5, 9⟩), [35, 94, 3, 58, 84], ⟨areaIndex (0, 7, 9), true, ((mkRat (113041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [41, 35, 24, 58, 84], ⟨areaIndex (2, 7, 9), true, ((mkRat (13593) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [27, 93, 48, 1, 30, 11, 70], ⟨areaIndex (1, 5, 8), true, ((mkRat (93917) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 9), [27, 14, 49, 1, 100, 11, 70], ⟨areaIndex (1, 5, 9), true, ((mkRat (57971) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [22, 18, 39, 3, 23, 13, 69], ⟨areaIndex (1, 4, 6), true, ((mkRat (197297) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 6 9), [23, 106, 42, 3, 25, 18, 69], ⟨areaIndex (1, 6, 9), true, ((mkRat (64269) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [27, 18, 47, 3, 28, 94, 72], ⟨areaIndex (1, 5, 6), true, ((mkRat (126627) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [43, 18, 47, 13, 103, 94, 72], ⟨areaIndex (4, 5, 6), true, ((mkRat (35959) 250000))⟩⟩,
    ⟨.relation (.six 3 7 1 2 4 6), [39, 29, 110, 38, 23, 44, 76], ⟨areaIndex (3, 6, 7), true, ((mkRat (25669) 200000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [21, 54, 38, 33, 24, 46, 81], ⟨areaIndex (2, 4, 9), true, ((mkRat (31939) 250000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [27, 55, 48, 33, 108, 46, 82], ⟨areaIndex (4, 5, 9), true, ((mkRat (65417) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 113, 98, 15, 5, 47, 70], ⟨areaIndex (2, 5, 6), true, ((mkRat (47453) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [92, 61, 16, 51, 9, 58, 87], ⟨areaIndex (0, 7, 9), true, ((mkRat (30087) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [112, 2, 15], ⟨areaIndex (0, 1, 6), true, ((mkRat (312627) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [109, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (150971) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [35, 65, 118], ⟨areaIndex (0, 1, 9), false, ((mkRat (67941) 100000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [67, 5, 70], ⟨areaIndex (2, 3, 4), false, ((mkRat (121271) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [70, 92, 11], ⟨areaIndex (3, 4, 5), false, ((mkRat (351327) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [114, 101, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (9283) 25000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [113, 11, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (82459) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [104, 11, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (388073) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [116, 11, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (158417) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [118, 20, 61], ⟨areaIndex (0, 7, 8), true, ((mkRat (76587) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [39, 23, 110], ⟨areaIndex (1, 2, 4), true, ((mkRat (383297) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [47, 28, 112], ⟨areaIndex (1, 3, 5), true, ((mkRat (312627) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [35, 111, 60], ⟨areaIndex (1, 6, 7), true, ((mkRat (157269) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [115, 107, 54], ⟨areaIndex (2, 4, 7), true, ((mkRat (178343) 500000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 9)), [117, 42, 56], ⟨areaIndex (2, 5, 9), true, ((mkRat (140453) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [103, 47, 113], ⟨areaIndex (3, 4, 5), true, ((mkRat (385877) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (3, 9, 4, 1, 5) true)) ⟨areaIndex (3, 5, 9), areaIndex (1, 3, 5), areaIndex (1, 3, 9), (mkRat (1023) 1000)⟩, [49, 80], ⟨areaIndex (1, 3, 9), true, ((mkRat (2373) 20000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 1, 4, 9, 3) false)) ⟨areaIndex (1, 3, 5), areaIndex (3, 5, 9), areaIndex (1, 5, 9), (mkRat (1023) 1000)⟩, [130, 90], ⟨areaIndex (1, 5, 9), true, ((mkRat (66021) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (1, 6, 3, 9, 4) true)) ⟨areaIndex (1, 4, 6), areaIndex (1, 4, 9), areaIndex (1, 6, 9), (mkRat (1023) 1000)⟩, [110, 83], ⟨areaIndex (1, 6, 9), true, ((mkRat (130119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [62, 130, 92, 2, 126, 32, 45], ⟨areaIndex (4, 5, 8), true, ((mkRat (26963) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [62, 130, 92, 2, 127, 33, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (85691) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 3, false⟩, [65, 35, 118, 120, 4, 21, 38], ⟨areaIndex (2, 3, 9), true, ((mkRat (118073) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [65, 35, 118, 120, 126, 32, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (61869) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 7, false⟩, [66, 108, 16, 2, 3, 128], ⟨areaIndex (0, 5, 7), true, ((mkRat (29599) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [121, 136, 17, 2, 4, 21, 140], ⟨areaIndex (2, 3, 5), true, ((mkRat (30473) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [121, 136, 17, 2, 18, 131, 60], ⟨areaIndex (5, 6, 7), true, ((mkRat (30831) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [68, 39, 125, 96, 6, 98], ⟨areaIndex (3, 4, 6), true, ((mkRat (39703) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 7, false⟩, [68, 39, 125, 96, 124, 38, 44], ⟨areaIndex (3, 6, 7), true, ((mkRat (40351) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 5, 9, true⟩, [69, 97, 18, 96, 17, 133, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (115239) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 4, true⟩, [70, 134, 11, 92, 68, 98], ⟨areaIndex (2, 4, 5), false, ((mkRat (618049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [72, 146, 18, 101, 16, 48, 57], ⟨areaIndex (5, 6, 8), true, ((mkRat (98921) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [74, 138, 16, 11, 65, 95, 105], ⟨areaIndex (1, 5, 7), false, ((mkRat (32887) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 7, false⟩, [76, 39, 110, 23, 77, 95], ⟨areaIndex (1, 6, 7), false, ((mkRat (284161) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [76, 39, 110, 23, 24, 132], ⟨areaIndex (2, 6, 7), true, ((mkRat (178539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [150, 58, 35, 136, 64, 65], ⟨areaIndex (0, 1, 9), false, ((mkRat (10417) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [151, 60, 35, 137, 21, 37, 38], ⟨areaIndex (2, 3, 9), true, ((mkRat (30859) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 8, false⟩, [148, 113, 117, 39, 102, 45, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (221797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 9, false⟩, [148, 113, 117, 39, 154, 46, 49], ⟨areaIndex (3, 6, 9), true, ((mkRat (128071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [123, 113, 47, 145, 6, 92], ⟨areaIndex (0, 3, 6), true, ((mkRat (82483) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [87, 149, 155, 47, 6, 11, 126], ⟨areaIndex (0, 4, 6), true, ((mkRat (337889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [87, 59, 52, 49, 26, 31, 32], ⟨areaIndex (1, 4, 9), true, ((mkRat (6449) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [88, 58, 54, 139, 158, 15, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (62949) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (538966139901) 1000000000000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (633707785711) 1000000000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [129, 75], ⟨areaIndex (1, 3, 4), true, ((mkRat (103211) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(3, 8, 4, 1, 5), true, ((mkRat (66) 125), (mkRat (38) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (1, 4, 8) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 5) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 5, 8) false [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (1, 3, 8) true .box), ((mkRat (825145063129) 1000000000000))⟩, ⟨.seed (.cost (1, 3, 5) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 5, 8) true .box), ((mkRat (152407962547) 250000000000))⟩⟩) ⟨areaIndex (3, 5, 8), areaIndex (1, 3, 5), areaIndex (1, 3, 8), (mkRat (20164) 15625)⟩, [48, 80], ⟨areaIndex (1, 3, 8), true, ((mkRat (188907) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [146, 157, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (41937) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [156, 157, 160], ⟨areaIndex (0, 3, 9), true, ((mkRat (83787) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [138, 11, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (50213) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [139, 11, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (178691) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [51, 135, 35], ⟨areaIndex (1, 3, 7), true, ((mkRat (6093) 20000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [117, 152, 144], ⟨areaIndex (2, 5, 7), true, ((mkRat (396769) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [145, 47, 113], ⟨areaIndex (3, 4, 5), true, ((mkRat (6182) 15625))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [46, 52, 141], ⟨areaIndex (3, 4, 8), true, ((mkRat (154869) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [47, 146, 144], ⟨areaIndex (3, 5, 7), true, ((mkRat (5902) 15625))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [47, 156, 147], ⟨areaIndex (3, 5, 9), true, ((mkRat (33631) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [129, 105, 24, 32, 78], ⟨areaIndex (1, 4, 7), true, ((mkRat (57711) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [122, 62, 79, 67, 6], ⟨areaIndex (1, 2, 3), false, ((mkRat (73069) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [46, 0, 161, 164, 70], ⟨areaIndex (1, 3, 9), true, ((mkRat (38169) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 5, 7, 8⟩), [38, 48, 143, 50, 86], ⟨areaIndex (2, 3, 8), true, ((mkRat (55337) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [98, 158, 39, 6, 68], ⟨areaIndex (3, 4, 6), true, ((mkRat (4009) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [98, 165, 170, 5, 70], ⟨areaIndex (2, 4, 8), true, ((mkRat (287) 1000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [53, 3, 173, 128, 73], ⟨areaIndex (1, 7, 8), true, ((mkRat (104963) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [168, 35, 24, 58, 150], ⟨areaIndex (2, 7, 9), true, ((mkRat (154227) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [171, 35, 167, 58, 150], ⟨areaIndex (3, 7, 9), true, ((mkRat (96483) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [129, 18, 39, 3, 23, 13, 69], ⟨areaIndex (1, 4, 6), true, ((mkRat (104821) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [130, 18, 47, 3, 28, 142, 72], ⟨areaIndex (1, 5, 6), true, ((mkRat (130917) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [169, 18, 47, 13, 177, 142, 72], ⟨areaIndex (4, 5, 6), true, ((mkRat (150557) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [46, 2, 166, 130, 164, 31, 70], ⟨areaIndex (1, 5, 9), true, ((mkRat (32217) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [46, 119, 166, 28, 164, 182, 70], ⟨areaIndex (1, 6, 9), true, ((mkRat (18973) 125000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 4 8), [129, 48, 178, 130, 32, 143, 78], ⟨areaIndex (3, 4, 5), true, ((mkRat (103807) 250000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [21, 54, 38, 159, 24, 46, 81], ⟨areaIndex (2, 4, 9), true, ((mkRat (8061) 62500))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 184, 98, 15, 5, 47, 70], ⟨areaIndex (2, 5, 6), true, ((mkRat (47769) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [92, 61, 16, 181, 9, 58, 87], ⟨areaIndex (0, 7, 9), true, ((mkRat (24153) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [183, 2, 15], ⟨areaIndex (0, 1, 6), true, ((mkRat (316917) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [185, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (69417) 200000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [190, 20, 61], ⟨areaIndex (0, 7, 8), true, ((mkRat (61353) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [39, 23, 182], ⟨areaIndex (1, 2, 4), true, ((mkRat (197821) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [47, 28, 183], ⟨areaIndex (1, 3, 5), true, ((mkRat (316917) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [181, 175, 35], ⟨areaIndex (1, 3, 7), true, ((mkRat (342159) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [35, 186, 60], ⟨areaIndex (1, 6, 7), true, ((mkRat (42223) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [188, 180, 54], ⟨areaIndex (2, 4, 7), true, ((mkRat (376203) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [46, 181, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (282483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [62, 195, 92, 2, 165, 32, 170], ⟨areaIndex (4, 5, 8), true, ((mkRat (225163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [62, 195, 92, 2, 166, 159, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (189059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [65, 35, 190, 192, 165, 32, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (62579) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [153, 185, 17, 2, 4, 21, 154], ⟨areaIndex (2, 3, 5), true, ((mkRat (123191) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [153, 185, 17, 2, 18, 197, 60], ⟨areaIndex (5, 6, 7), true, ((mkRat (63573) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 7, false⟩, [68, 39, 158, 96, 163, 38, 199], ⟨areaIndex (3, 6, 7), true, ((mkRat (167147) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [68, 39, 158, 96, 164, 154, 46], ⟨areaIndex (3, 6, 9), true, ((mkRat (17309) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [72, 205, 18, 157, 16, 48, 57], ⟨areaIndex (5, 6, 8), true, ((mkRat (201331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [72, 205, 18, 157, 17, 172, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (121313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [74, 200, 16, 11, 13, 193], ⟨areaIndex (0, 5, 7), true, ((mkRat (59223) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [74, 200, 16, 11, 65, 173, 179], ⟨areaIndex (1, 5, 7), false, ((mkRat (655349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [76, 39, 182, 23, 24, 198], ⟨areaIndex (2, 6, 7), true, ((mkRat (5683) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [76, 39, 182, 23, 196, 38, 199], ⟨areaIndex (3, 6, 7), true, ((mkRat (167537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [210, 58, 35, 185, 64, 65], ⟨areaIndex (0, 1, 9), false, ((mkRat (665863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [210, 58, 35, 185, 21, 203, 38], ⟨areaIndex (2, 3, 9), true, ((mkRat (123679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [210, 58, 35, 185, 196, 171], ⟨areaIndex (3, 7, 9), true, ((mkRat (51079) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 8, false⟩, [148, 184, 189, 39, 176, 170, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (11461) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [123, 184, 47, 177, 6, 92], ⟨areaIndex (0, 3, 6), true, ((mkRat (10337) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [87, 207, 216, 47, 6, 11, 165], ⟨areaIndex (0, 4, 6), true, ((mkRat (343217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [87, 59, 52, 172, 161, 31, 32], ⟨areaIndex (1, 4, 9), true, ((mkRat (106577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [88, 58, 54, 201, 218, 15, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (63307) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (538966139901) 1000000000000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (633707785711) 1000000000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [194, 174], ⟨areaIndex (1, 3, 4), true, ((mkRat (216429) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [212, 217, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (425929) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [206, 217, 220], ⟨areaIndex (0, 3, 9), true, ((mkRat (215239) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [200, 11, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (411163) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [201, 11, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (375059) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [215, 175, 35], ⟨areaIndex (1, 3, 7), true, ((mkRat (173917) 500000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [189, 211, 204], ⟨areaIndex (2, 5, 7), true, ((mkRat (20227) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [46, 52, 202], ⟨areaIndex (3, 4, 8), true, ((mkRat (155579) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [47, 212, 204], ⟨areaIndex (3, 5, 7), true, ((mkRat (387683) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [47, 206, 208], ⟨areaIndex (3, 5, 9), true, ((mkRat (70557) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [194, 179, 24, 32, 78], ⟨areaIndex (1, 4, 7), true, ((mkRat (59993) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [46, 0, 221, 223, 70], ⟨areaIndex (1, 3, 9), true, ((mkRat (1993) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 5, 7, 8⟩), [38, 48, 203, 50, 86], ⟨areaIndex (2, 3, 8), true, ((mkRat (110851) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [98, 218, 39, 6, 68], ⟨areaIndex (3, 4, 6), true, ((mkRat (20173) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [98, 224, 228, 5, 70], ⟨areaIndex (2, 4, 8), true, ((mkRat (289637) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [98, 225, 46, 5, 70], ⟨areaIndex (2, 4, 9), true, ((mkRat (130311) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [53, 3, 231, 193, 73], ⟨areaIndex (1, 7, 8), true, ((mkRat (26621) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [227, 35, 24, 58, 210], ⟨areaIndex (2, 7, 9), true, ((mkRat (38973) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [229, 35, 226, 58, 210], ⟨areaIndex (3, 7, 9), true, ((mkRat (13047) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [194, 18, 39, 3, 23, 13, 69], ⟨areaIndex (1, 4, 6), true, ((mkRat (211103) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [195, 18, 47, 3, 28, 209, 72], ⟨areaIndex (1, 5, 6), true, ((mkRat (65711) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [187, 18, 47, 13, 234, 209, 72], ⟨areaIndex (4, 5, 6), true, ((mkRat (76499) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [46, 2, 225, 195, 223, 31, 70], ⟨areaIndex (1, 5, 9), true, ((mkRat (21173) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [46, 191, 225, 28, 223, 240, 70], ⟨areaIndex (1, 6, 9), true, ((mkRat (156931) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 4 8), [194, 48, 235, 195, 32, 203, 78], ⟨areaIndex (3, 4, 5), true, ((mkRat (213697) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 242, 98, 15, 5, 47, 70], ⟨areaIndex (2, 5, 6), true, ((mkRat (95767) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [92, 61, 16, 239, 9, 58, 87], ⟨areaIndex (0, 7, 9), true, ((mkRat (121709) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [241, 2, 15], ⟨areaIndex (0, 1, 6), true, ((mkRat (158711) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [243, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (44423) 125000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [247, 20, 61], ⟨areaIndex (0, 7, 8), true, ((mkRat (307709) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [39, 23, 240], ⟨areaIndex (1, 2, 4), true, ((mkRat (397103) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [47, 28, 241], ⟨areaIndex (1, 3, 5), true, ((mkRat (158711) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [239, 232, 35], ⟨areaIndex (1, 3, 7), true, ((mkRat (22301) 62500))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [35, 244, 60], ⟨areaIndex (1, 6, 7), true, ((mkRat (342931) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [236, 238, 54], ⟨areaIndex (2, 4, 7), true, ((mkRat (379203) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [46, 239, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (36297) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [62, 252, 92, 2, 224, 32, 228], ⟨areaIndex (4, 5, 8), true, ((mkRat (228849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [62, 252, 92, 2, 225, 219, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (196229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [65, 35, 247, 249, 224, 32, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (126143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [213, 243, 17, 2, 4, 21, 214], ⟨areaIndex (2, 3, 5), true, ((mkRat (123263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [213, 243, 17, 2, 18, 254, 60], ⟨areaIndex (5, 6, 7), true, ((mkRat (127907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 7, false⟩, [68, 39, 218, 96, 222, 38, 256], ⟨areaIndex (3, 6, 7), true, ((mkRat (169503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [68, 39, 218, 96, 223, 214, 46], ⟨areaIndex (3, 6, 9), true, ((mkRat (2799) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [72, 262, 18, 217, 16, 48, 57], ⟨areaIndex (5, 6, 8), true, ((mkRat (20143) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [72, 262, 18, 217, 17, 230, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (12323) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [74, 257, 16, 11, 13, 250], ⟨areaIndex (0, 5, 7), true, ((mkRat (59279) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [74, 257, 16, 11, 65, 231, 237], ⟨areaIndex (1, 5, 7), false, ((mkRat (163657) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [76, 39, 240, 23, 24, 255], ⟨areaIndex (2, 6, 7), true, ((mkRat (91183) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [76, 39, 240, 23, 253, 38, 256], ⟨areaIndex (3, 6, 7), true, ((mkRat (21421) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [267, 58, 35, 243, 64, 65], ⟨areaIndex (0, 1, 9), false, ((mkRat (665613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [267, 58, 35, 243, 21, 260, 38], ⟨areaIndex (2, 3, 9), true, ((mkRat (123723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [267, 58, 35, 243, 253, 229], ⟨areaIndex (3, 7, 9), true, ((mkRat (105767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 8, false⟩, [148, 242, 246, 39, 233, 228, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (229637) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [123, 242, 47, 234, 6, 92], ⟨areaIndex (0, 3, 6), true, ((mkRat (82837) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [87, 264, 273, 47, 6, 11, 224], ⟨areaIndex (0, 4, 6), true, ((mkRat (172227) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [87, 59, 52, 230, 221, 31, 32], ⟨areaIndex (1, 4, 9), true, ((mkRat (53887) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [88, 58, 54, 258, 275, 15, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (6339) 50000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (538966139901) 1000000000000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (633707785711) 1000000000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [251, 174], ⟨areaIndex (1, 3, 4), true, ((mkRat (54307) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [263, 274, 277], ⟨areaIndex (0, 3, 9), true, ((mkRat (108101) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [257, 11, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (414849) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [258, 11, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (382229) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [272, 232, 35], ⟨areaIndex (1, 3, 7), true, ((mkRat (358207) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [246, 268, 261], ⟨areaIndex (2, 5, 7), true, ((mkRat (10151) 25000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [46, 52, 259], ⟨areaIndex (3, 4, 8), true, ((mkRat (312143) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [47, 269, 261], ⟨areaIndex (3, 5, 7), true, ((mkRat (15691) 40000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [47, 263, 265], ⟨areaIndex (3, 5, 9), true, ((mkRat (17809) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [251, 237, 24, 32, 78], ⟨areaIndex (1, 4, 7), true, ((mkRat (120843) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [46, 0, 278, 279, 70], ⟨areaIndex (1, 3, 9), true, ((mkRat (16021) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 5, 7, 8⟩), [38, 48, 260, 50, 86], ⟨areaIndex (2, 3, 8), true, ((mkRat (5543) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [98, 275, 39, 6, 68], ⟨areaIndex (3, 4, 6), true, ((mkRat (80811) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [98, 280, 284, 5, 70], ⟨areaIndex (2, 4, 8), true, ((mkRat (290967) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [98, 281, 46, 5, 70], ⟨areaIndex (2, 4, 9), true, ((mkRat (26311) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [53, 3, 287, 250, 73], ⟨areaIndex (1, 7, 8), true, ((mkRat (334) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [283, 35, 24, 58, 267], ⟨areaIndex (2, 7, 9), true, ((mkRat (156277) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [285, 35, 282, 58, 267], ⟨areaIndex (3, 7, 9), true, ((mkRat (106617) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [252, 280, 48, 1, 162, 11, 70], ⟨areaIndex (1, 5, 8), true, ((mkRat (116949) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [251, 18, 39, 3, 23, 13, 69], ⟨areaIndex (1, 4, 6), true, ((mkRat (52819) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [252, 18, 47, 3, 28, 266, 72], ⟨areaIndex (1, 5, 6), true, ((mkRat (65747) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [245, 18, 47, 13, 290, 266, 72], ⟨areaIndex (4, 5, 6), true, ((mkRat (154471) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [46, 2, 281, 252, 279, 31, 70], ⟨areaIndex (1, 5, 9), true, ((mkRat (172057) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [46, 248, 281, 28, 279, 297, 70], ⟨areaIndex (1, 6, 9), true, ((mkRat (7907) 50000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 4 8), [251, 48, 291, 252, 32, 260, 78], ⟨areaIndex (3, 4, 5), true, ((mkRat (53649) 125000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 299, 98, 15, 5, 47, 70], ⟨areaIndex (2, 5, 6), true, ((mkRat (47953) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [92, 61, 16, 295, 9, 58, 87], ⟨areaIndex (0, 7, 9), true, ((mkRat (60989) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [298, 2, 15], ⟨areaIndex (0, 1, 6), true, ((mkRat (158747) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [300, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (358057) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [304, 20, 61], ⟨areaIndex (0, 7, 8), true, ((mkRat (153989) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [39, 23, 297], ⟨areaIndex (1, 2, 4), true, ((mkRat (99319) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [47, 28, 298], ⟨areaIndex (1, 3, 5), true, ((mkRat (158747) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [295, 288, 35], ⟨areaIndex (1, 3, 7), true, ((mkRat (359827) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [35, 301, 60], ⟨areaIndex (1, 6, 7), true, ((mkRat (17207) 50000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [292, 294, 54], ⟨areaIndex (2, 4, 7), true, ((mkRat (11901) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [46, 295, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (292617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [62, 309, 92, 2, 280, 32, 284], ⟨areaIndex (4, 5, 8), true, ((mkRat (14393) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [62, 309, 92, 2, 281, 276, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (199061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [65, 35, 304, 306, 280, 32, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (126527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 7, false⟩, [66, 296, 16, 2, 3, 307], ⟨areaIndex (0, 5, 7), true, ((mkRat (118589) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [270, 300, 17, 2, 4, 21, 271], ⟨areaIndex (2, 3, 5), true, ((mkRat (1541) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [270, 300, 17, 2, 18, 311, 60], ⟨areaIndex (5, 6, 7), true, ((mkRat (128089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [72, 269, 18, 274, 16, 48, 57], ⟨areaIndex (5, 6, 8), true, ((mkRat (25187) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [72, 269, 18, 274, 17, 286, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (989) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [74, 314, 16, 11, 65, 287, 293], ⟨areaIndex (1, 5, 7), false, ((mkRat (8181) 12500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [76, 39, 297, 23, 24, 312], ⟨areaIndex (2, 6, 7), true, ((mkRat (91321) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [76, 39, 297, 23, 310, 38, 313], ⟨areaIndex (3, 6, 7), true, ((mkRat (172261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [322, 58, 35, 300, 64, 65], ⟨areaIndex (0, 1, 9), false, ((mkRat (332781) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [322, 58, 35, 300, 21, 318, 38], ⟨areaIndex (2, 3, 9), true, ((mkRat (30933) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 5, false⟩, [322, 58, 35, 300, 80, 86], ⟨areaIndex (3, 5, 9), false, ((mkRat (574297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [322, 58, 35, 300, 310, 285], ⟨areaIndex (3, 7, 9), true, ((mkRat (106871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 8, false⟩, [148, 299, 303, 39, 289, 284, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (229841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 9, false⟩, [148, 299, 303, 39, 326, 46, 286], ⟨areaIndex (3, 6, 9), true, ((mkRat (70141) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [123, 299, 47, 290, 6, 92], ⟨areaIndex (0, 3, 6), true, ((mkRat (8287) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [87, 320, 329, 47, 6, 11, 280], ⟨areaIndex (0, 4, 6), true, ((mkRat (68993) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [87, 59, 52, 286, 278, 31, 32], ⟨areaIndex (1, 4, 9), true, ((mkRat (10787) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [327, 321, 330, 47, 50, 57, 61], ⟨areaIndex (6, 7, 8), true, ((mkRat (138433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [88, 58, 54, 315, 332, 15, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (126849) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (538966139901) 1000000000000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (633707785711) 1000000000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [308, 174], ⟨areaIndex (1, 3, 4), true, ((mkRat (217323) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [330, 331, 335], ⟨areaIndex (0, 3, 9), true, ((mkRat (432871) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [314, 11, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (13009) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [315, 11, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (385061) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [328, 288, 35], ⟨areaIndex (1, 3, 7), true, ((mkRat (360081) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [303, 323, 319], ⟨areaIndex (2, 5, 7), true, ((mkRat (406637) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [46, 52, 316], ⟨areaIndex (3, 4, 8), true, ((mkRat (312527) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [47, 324, 319], ⟨areaIndex (3, 5, 7), true, ((mkRat (7867) 20000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [47, 330, 321], ⟨areaIndex (3, 5, 9), true, ((mkRat (356907) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [308, 293, 24, 32, 78], ⟨areaIndex (1, 4, 7), true, ((mkRat (60521) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [46, 0, 336, 337, 70], ⟨areaIndex (1, 3, 9), true, ((mkRat (80177) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 2, 5, 7, 8⟩), [38, 48, 318, 50, 86], ⟨areaIndex (2, 3, 8), true, ((mkRat (110863) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [98, 332, 39, 6, 68], ⟨areaIndex (3, 4, 6), true, ((mkRat (4043) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [98, 338, 342, 5, 70], ⟨areaIndex (2, 4, 8), true, ((mkRat (145743) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [98, 339, 46, 5, 70], ⟨areaIndex (2, 4, 9), true, ((mkRat (66023) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [53, 3, 345, 307, 73], ⟨areaIndex (1, 7, 8), true, ((mkRat (106979) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [341, 35, 24, 58, 322], ⟨areaIndex (2, 7, 9), true, ((mkRat (156397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [343, 35, 340, 58, 322], ⟨areaIndex (3, 7, 9), true, ((mkRat (5353) 50000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [309, 338, 48, 1, 162, 11, 70], ⟨areaIndex (1, 5, 8), true, ((mkRat (234391) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [308, 18, 39, 3, 23, 13, 69], ⟨areaIndex (1, 4, 6), true, ((mkRat (6603) 31250))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [309, 18, 47, 3, 28, 317, 72], ⟨areaIndex (1, 5, 6), true, ((mkRat (65753) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [302, 18, 47, 13, 348, 317, 72], ⟨areaIndex (4, 5, 6), true, ((mkRat (154701) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [46, 2, 339, 309, 337, 31, 70], ⟨areaIndex (1, 5, 9), true, ((mkRat (86519) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [46, 305, 339, 28, 337, 355, 70], ⟨areaIndex (1, 6, 9), true, ((mkRat (158521) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 4 8), [308, 48, 349, 309, 32, 318, 78], ⟨areaIndex (3, 4, 5), true, ((mkRat (21477) 50000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 357, 98, 15, 5, 47, 70], ⟨areaIndex (2, 5, 6), true, ((mkRat (95927) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [92, 61, 16, 353, 9, 58, 87], ⟨areaIndex (0, 7, 9), true, ((mkRat (122031) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [356, 2, 15], ⟨areaIndex (0, 1, 6), true, ((mkRat (158753) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [358, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (179519) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [362, 20, 61], ⟨areaIndex (0, 7, 8), true, ((mkRat (308031) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [39, 23, 355], ⟨areaIndex (1, 2, 4), true, ((mkRat (24831) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [47, 28, 356], ⟨areaIndex (1, 3, 5), true, ((mkRat (158753) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [353, 346, 35], ⟨areaIndex (1, 3, 7), true, ((mkRat (180207) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [35, 359, 60], ⟨areaIndex (1, 6, 7), true, ((mkRat (344521) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [350, 352, 54], ⟨areaIndex (2, 4, 7), true, ((mkRat (381443) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [46, 353, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (14653) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [62, 367, 92, 2, 338, 32, 342], ⟨areaIndex (4, 5, 8), true, ((mkRat (57711) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [62, 367, 92, 2, 339, 333, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (200093) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [65, 35, 362, 364, 338, 32, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (126677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 6, 7, false⟩, [66, 354, 16, 2, 18, 369, 334], ⟨areaIndex (5, 6, 7), true, ((mkRat (64073) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [325, 358, 17, 2, 4, 21, 326], ⟨areaIndex (2, 3, 5), true, ((mkRat (30821) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [72, 324, 18, 331, 16, 48, 57], ⟨areaIndex (5, 6, 8), true, ((mkRat (201511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [72, 324, 18, 331, 17, 344, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (12371) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [74, 372, 16, 11, 13, 365], ⟨areaIndex (0, 5, 7), true, ((mkRat (29649) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [74, 372, 16, 11, 65, 345, 351], ⟨areaIndex (1, 5, 7), false, ((mkRat (130889) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [76, 39, 355, 23, 24, 370], ⟨areaIndex (2, 6, 7), true, ((mkRat (91373) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [76, 39, 355, 23, 368, 38, 371], ⟨areaIndex (3, 6, 7), true, ((mkRat (43109) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [380, 58, 35, 358, 64, 65], ⟨areaIndex (0, 1, 9), false, ((mkRat (13311) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [380, 58, 35, 358, 21, 376, 38], ⟨areaIndex (2, 3, 9), true, ((mkRat (24747) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 5, false⟩, [380, 58, 35, 358, 80, 86], ⟨areaIndex (3, 5, 9), false, ((mkRat (574291) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [380, 58, 35, 358, 368, 343], ⟨areaIndex (3, 7, 9), true, ((mkRat (107113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 8, false⟩, [148, 357, 361, 39, 347, 342, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (229909) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 9, false⟩, [148, 357, 361, 39, 384, 46, 344], ⟨areaIndex (3, 6, 9), true, ((mkRat (35101) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [123, 357, 47, 348, 6, 92], ⟨areaIndex (0, 3, 6), true, ((mkRat (165767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [87, 377, 387, 47, 6, 11, 338], ⟨areaIndex (0, 4, 6), true, ((mkRat (345153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [87, 59, 52, 344, 336, 31, 32], ⟨areaIndex (1, 4, 9), true, ((mkRat (107881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [385, 378, 388, 47, 50, 57, 61], ⟨areaIndex (6, 7, 8), true, ((mkRat (138473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [88, 58, 54, 373, 390, 15, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (63437) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (538966139901) 1000000000000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (633707785711) 1000000000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [366, 174], ⟨areaIndex (1, 3, 4), true, ((mkRat (108667) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [388, 389, 393], ⟨areaIndex (0, 3, 9), true, ((mkRat (86609) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [372, 11, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (104211) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [373, 11, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (386093) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [386, 346, 35], ⟨areaIndex (1, 3, 7), true, ((mkRat (360467) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [361, 381, 375], ⟨areaIndex (2, 5, 7), true, ((mkRat (406819) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [46, 52, 374], ⟨areaIndex (3, 4, 8), true, ((mkRat (312677) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [47, 382, 375], ⟨areaIndex (3, 5, 7), true, ((mkRat (196791) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [47, 388, 378], ⟨areaIndex (3, 5, 9), true, ((mkRat (178557) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [366, 351, 24, 32, 78], ⟨areaIndex (1, 4, 7), true, ((mkRat (1892) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [46, 0, 394, 395, 70], ⟨areaIndex (1, 3, 9), true, ((mkRat (160397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [98, 390, 39, 6, 68], ⟨areaIndex (3, 4, 6), true, ((mkRat (40439) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [98, 396, 400, 5, 70], ⟨areaIndex (2, 4, 8), true, ((mkRat (36461) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [98, 397, 46, 5, 70], ⟨areaIndex (2, 4, 9), true, ((mkRat (5289) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [53, 3, 403, 365, 73], ⟨areaIndex (1, 7, 8), true, ((mkRat (107) 1000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [399, 35, 24, 58, 380], ⟨areaIndex (2, 7, 9), true, ((mkRat (9777) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [401, 35, 398, 58, 380], ⟨areaIndex (3, 7, 9), true, ((mkRat (53577) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [367, 396, 48, 1, 162, 11, 70], ⟨areaIndex (1, 5, 8), true, ((mkRat (117287) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [366, 18, 39, 3, 23, 13, 69], ⟨areaIndex (1, 4, 6), true, ((mkRat (105649) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [367, 18, 47, 3, 28, 379, 72], ⟨areaIndex (1, 5, 6), true, ((mkRat (32877) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [360, 18, 47, 13, 405, 379, 72], ⟨areaIndex (4, 5, 6), true, ((mkRat (38687) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [46, 2, 397, 367, 395, 31, 70], ⟨areaIndex (1, 5, 9), true, ((mkRat (17339) 100000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [46, 363, 397, 28, 395, 412, 70], ⟨areaIndex (1, 6, 9), true, ((mkRat (158657) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 4 8), [366, 48, 406, 367, 32, 376, 78], ⟨areaIndex (3, 4, 5), true, ((mkRat (6713) 15625))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 414, 98, 15, 5, 47, 70], ⟨areaIndex (2, 5, 6), true, ((mkRat (23983) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [92, 61, 16, 410, 9, 58, 87], ⟨areaIndex (0, 7, 9), true, ((mkRat (61021) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [413, 2, 15], ⟨areaIndex (0, 1, 6), true, ((mkRat (79377) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [415, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (35939) 100000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [419, 20, 61], ⟨areaIndex (0, 7, 8), true, ((mkRat (154021) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [39, 23, 412], ⟨areaIndex (1, 2, 4), true, ((mkRat (198649) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [47, 28, 413], ⟨areaIndex (1, 3, 5), true, ((mkRat (79377) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [410, 404, 35], ⟨areaIndex (1, 3, 7), true, ((mkRat (360551) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [35, 416, 60], ⟨areaIndex (1, 6, 7), true, ((mkRat (344657) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [407, 409, 54], ⟨areaIndex (2, 4, 7), true, ((mkRat (381657) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [46, 410, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (146577) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [62, 424, 92, 2, 396, 32, 400], ⟨areaIndex (4, 5, 8), true, ((mkRat (115529) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [62, 424, 92, 2, 397, 391, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (200463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [65, 35, 419, 421, 396, 32, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (25347) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 0, 7, false⟩, [66, 411, 16, 2, 3, 422], ⟨areaIndex (0, 5, 7), true, ((mkRat (118597) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 6, 7, false⟩, [66, 411, 16, 2, 18, 426, 392], ⟨areaIndex (5, 6, 7), true, ((mkRat (64083) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [383, 415, 17, 2, 4, 21, 384], ⟨areaIndex (2, 3, 5), true, ((mkRat (24657) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [72, 382, 18, 389, 16, 48, 57], ⟨areaIndex (5, 6, 8), true, ((mkRat (201517) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [72, 382, 18, 389, 17, 402, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (61867) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [74, 429, 16, 11, 65, 403, 408], ⟨areaIndex (1, 5, 7), false, ((mkRat (654437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [76, 39, 412, 23, 24, 427], ⟨areaIndex (2, 6, 7), true, ((mkRat (182783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [76, 39, 412, 23, 425, 38, 428], ⟨areaIndex (3, 6, 7), true, ((mkRat (6899) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 5, false⟩, [437, 58, 35, 415, 80, 86], ⟨areaIndex (3, 5, 9), false, ((mkRat (57429) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [437, 58, 35, 415, 425, 401], ⟨areaIndex (3, 7, 9), true, ((mkRat (107167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 8, false⟩, [148, 414, 418, 39, 347, 400, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (114967) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 9, false⟩, [148, 414, 418, 39, 384, 46, 402], ⟨areaIndex (3, 6, 9), true, ((mkRat (140437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [123, 414, 47, 405, 6, 92], ⟨areaIndex (0, 3, 6), true, ((mkRat (165777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [87, 435, 442, 47, 6, 11, 396], ⟨areaIndex (0, 4, 6), true, ((mkRat (172613) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [87, 59, 52, 402, 394, 31, 32], ⟨areaIndex (1, 4, 9), true, ((mkRat (107883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [440, 436, 443, 47, 50, 57, 61], ⟨areaIndex (6, 7, 8), true, ((mkRat (34621) 250000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [88, 58, 54, 430, 445, 15, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (31721) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (1, 4, 7) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (538966139901) 1000000000000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (633707785711) 1000000000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20164) 15625)⟩, [423, 174], ⟨areaIndex (1, 3, 4), true, ((mkRat (43467) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [443, 444, 448], ⟨areaIndex (0, 3, 9), true, ((mkRat (216549) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [429, 11, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (208529) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [430, 11, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (386463) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [441, 404, 35], ⟨areaIndex (1, 3, 7), true, ((mkRat (90141) 250000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [418, 438, 433], ⟨areaIndex (2, 5, 7), true, ((mkRat (406881) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [46, 52, 431], ⟨areaIndex (3, 4, 8), true, ((mkRat (62547) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [47, 439, 433], ⟨areaIndex (3, 5, 7), true, ((mkRat (393641) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [47, 443, 436], ⟨areaIndex (3, 5, 9), true, ((mkRat (357171) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [423, 408, 24, 32, 78], ⟨areaIndex (1, 4, 7), true, ((mkRat (60549) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [46, 0, 449, 450, 70], ⟨areaIndex (1, 3, 9), true, ((mkRat (160409) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [98, 445, 39, 6, 68], ⟨areaIndex (3, 4, 6), true, ((mkRat (16177) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [98, 451, 455, 5, 70], ⟨areaIndex (2, 4, 8), true, ((mkRat (145883) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [98, 452, 46, 5, 70], ⟨areaIndex (2, 4, 9), true, ((mkRat (132289) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [53, 3, 458, 422, 73], ⟨areaIndex (1, 7, 8), true, ((mkRat (21401) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [454, 35, 24, 58, 437], ⟨areaIndex (2, 7, 9), true, ((mkRat (78221) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [456, 35, 453, 58, 437], ⟨areaIndex (3, 7, 9), true, ((mkRat (107177) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [424, 451, 48, 1, 162, 11, 70], ⟨areaIndex (1, 5, 8), true, ((mkRat (58661) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [423, 18, 39, 3, 23, 13, 69], ⟨areaIndex (1, 4, 6), true, ((mkRat (211299) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [417, 18, 47, 13, 460, 432, 72], ⟨areaIndex (4, 5, 6), true, ((mkRat (154761) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [46, 2, 452, 424, 450, 31, 70], ⟨areaIndex (1, 5, 9), true, ((mkRat (34703) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [46, 420, 452, 28, 450, 467, 70], ⟨areaIndex (1, 6, 9), true, ((mkRat (9919) 62500))⟩⟩,
    ⟨.relation (.six 3 5 1 2 4 8), [423, 48, 461, 424, 32, 434, 78], ⟨areaIndex (3, 4, 5), true, ((mkRat (429663) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 468, 98, 15, 5, 47, 70], ⟨areaIndex (2, 5, 6), true, ((mkRat (95933) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [92, 61, 16, 465, 9, 58, 87], ⟨areaIndex (0, 7, 9), true, ((mkRat (24409) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [469, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (71903) 200000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [39, 23, 467], ⟨areaIndex (1, 2, 4), true, ((mkRat (397299) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [465, 459, 35], ⟨areaIndex (1, 3, 7), true, ((mkRat (180293) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [35, 470, 60], ⟨areaIndex (1, 6, 7), true, ((mkRat (5386) 15625))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [462, 464, 54], ⟨areaIndex (2, 4, 7), true, ((mkRat (381731) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [46, 465, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (293177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [62, 424, 92, 2, 451, 32, 455], ⟨areaIndex (4, 5, 8), true, ((mkRat (11557) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [62, 424, 92, 2, 452, 446, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (40119) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [65, 35, 473, 474, 451, 32, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (126757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 6, 7, false⟩, [66, 466, 16, 2, 18, 477, 447], ⟨areaIndex (5, 6, 7), true, ((mkRat (128173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [72, 439, 18, 444, 16, 48, 57], ⟨areaIndex (5, 6, 8), true, ((mkRat (2519) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [72, 439, 18, 444, 17, 457, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (123741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [74, 480, 16, 11, 65, 458, 463], ⟨areaIndex (1, 5, 7), false, ((mkRat (130887) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [76, 39, 467, 23, 24, 478], ⟨areaIndex (2, 6, 7), true, ((mkRat (36559) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [76, 39, 467, 23, 476, 38, 479], ⟨areaIndex (3, 6, 7), true, ((mkRat (34497) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [486, 58, 35, 469, 476, 456], ⟨areaIndex (3, 7, 9), true, ((mkRat (107181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 8, false⟩, [148, 468, 472, 39, 347, 455, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (28743) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 9, false⟩, [148, 468, 472, 39, 384, 46, 457], ⟨areaIndex (3, 6, 9), true, ((mkRat (70223) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [123, 468, 47, 460, 6, 92], ⟨areaIndex (0, 3, 6), true, ((mkRat (165781) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 2, 6, true⟩, [85, 54, 489, 46, 37, 39, 487], ⟨areaIndex (2, 6, 9), true, ((mkRat (105013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [87, 484, 490, 47, 6, 11, 451], ⟨areaIndex (0, 4, 6), true, ((mkRat (69051) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 9, 5), 6, 7, 8, false⟩, [440, 485, 491, 47, 50, 57, 61], ⟨areaIndex (6, 7, 8), true, ((mkRat (138487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [88, 58, 54, 481, 494, 15, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (15861) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [491, 492, 496], ⟨areaIndex (0, 3, 9), true, ((mkRat (86623) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [480, 11, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (20857) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [481, 11, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (77319) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [489, 459, 35], ⟨areaIndex (1, 3, 7), true, ((mkRat (36059) 100000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [472, 487, 483], ⟨areaIndex (2, 5, 7), true, ((mkRat (406901) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [46, 52, 482], ⟨areaIndex (3, 4, 8), true, ((mkRat (312757) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [47, 488, 483], ⟨areaIndex (3, 5, 7), true, ((mkRat (196829) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [47, 491, 485], ⟨areaIndex (3, 5, 9), true, ((mkRat (357187) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [46, 0, 449, 497, 70], ⟨areaIndex (1, 3, 9), true, ((mkRat (160413) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [98, 494, 39, 6, 68], ⟨areaIndex (3, 4, 6), true, ((mkRat (6471) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [98, 498, 502, 5, 70], ⟨areaIndex (2, 4, 8), true, ((mkRat (58359) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [98, 499, 46, 5, 70], ⟨areaIndex (2, 4, 9), true, ((mkRat (16539) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [501, 35, 24, 58, 486], ⟨areaIndex (2, 7, 9), true, ((mkRat (78223) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [503, 35, 500, 58, 486], ⟨areaIndex (3, 7, 9), true, ((mkRat (6699) 62500))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [424, 498, 48, 1, 162, 11, 70], ⟨areaIndex (1, 5, 8), true, ((mkRat (23467) 100000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [471, 18, 47, 13, 506, 432, 72], ⟨areaIndex (4, 5, 6), true, ((mkRat (77383) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [46, 2, 499, 424, 497, 31, 70], ⟨areaIndex (1, 5, 9), true, ((mkRat (173559) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [46, 420, 499, 28, 497, 467, 70], ⟨areaIndex (1, 6, 9), true, ((mkRat (496) 3125))⟩⟩,
    ⟨.relation (.six 3 5 1 2 4 8), [475, 48, 507, 424, 32, 434, 78], ⟨areaIndex (3, 4, 5), true, ((mkRat (214837) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [92, 61, 16, 510, 9, 58, 87], ⟨areaIndex (0, 7, 9), true, ((mkRat (61023) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [513, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (359559) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [510, 505, 35], ⟨areaIndex (1, 3, 7), true, ((mkRat (360597) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [35, 514, 60], ⟨areaIndex (1, 6, 7), true, ((mkRat (4309) 12500))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [508, 509, 54], ⟨areaIndex (2, 4, 7), true, ((mkRat (190879) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [46, 510, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (4581) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [62, 424, 92, 2, 498, 32, 502], ⟨areaIndex (4, 5, 8), true, ((mkRat (57793) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [62, 424, 92, 2, 499, 446, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (100321) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [65, 35, 516, 517, 498, 32, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (63383) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 6, 7, false⟩, [66, 511, 16, 2, 18, 519, 495], ⟨areaIndex (5, 6, 7), true, ((mkRat (8011) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [72, 488, 18, 492, 16, 48, 57], ⟨areaIndex (5, 6, 8), true, ((mkRat (201521) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [72, 488, 18, 492, 17, 504, 58], ⟨areaIndex (5, 6, 9), true, ((mkRat (123743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [76, 39, 467, 23, 24, 520], ⟨areaIndex (2, 6, 7), true, ((mkRat (457) 2500))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [76, 39, 467, 23, 518, 38, 521], ⟨areaIndex (3, 6, 7), true, ((mkRat (21561) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [486, 58, 35, 513, 518, 503], ⟨areaIndex (3, 7, 9), true, ((mkRat (21437) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 8, false⟩, [148, 512, 472, 39, 347, 502, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (229947) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 9, false⟩, [148, 512, 472, 39, 384, 46, 504], ⟨areaIndex (3, 6, 9), true, ((mkRat (140449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [123, 512, 47, 506, 6, 92], ⟨areaIndex (0, 3, 6), true, ((mkRat (82891) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [87, 526, 531, 47, 6, 11, 498], ⟨areaIndex (0, 4, 6), true, ((mkRat (172633) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [88, 58, 54, 523, 534, 15, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (126889) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [532, 533, 535], ⟨areaIndex (0, 3, 9), true, ((mkRat (2707) 6250))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [522, 11, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (104293) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [523, 11, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (193321) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [530, 505, 35], ⟨areaIndex (1, 3, 7), true, ((mkRat (180299) 500000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [472, 528, 525], ⟨areaIndex (2, 5, 7), true, ((mkRat (406909) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [46, 52, 524], ⟨areaIndex (3, 4, 8), true, ((mkRat (156383) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [47, 529, 525], ⟨areaIndex (3, 5, 7), true, ((mkRat (6151) 15625))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [47, 532, 527], ⟨areaIndex (3, 5, 9), true, ((mkRat (44649) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [46, 0, 449, 536, 70], ⟨areaIndex (1, 3, 9), true, ((mkRat (80207) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [98, 534, 39, 6, 68], ⟨areaIndex (3, 4, 6), true, ((mkRat (80889) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [98, 538, 46, 5, 70], ⟨areaIndex (2, 4, 9), true, ((mkRat (827) 6250))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [540, 35, 24, 58, 486], ⟨areaIndex (2, 7, 9), true, ((mkRat (156447) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [542, 35, 539, 58, 486], ⟨areaIndex (3, 7, 9), true, ((mkRat (53593) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [515, 18, 47, 13, 545, 432, 72], ⟨areaIndex (4, 5, 6), true, ((mkRat (9673) 62500))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [46, 2, 538, 424, 536, 31, 70], ⟨areaIndex (1, 5, 9), true, ((mkRat (86787) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [4, 549, 98, 15, 5, 47, 70], ⟨areaIndex (2, 5, 6), true, ((mkRat (47967) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [550, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (179787) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [548, 544, 35], ⟨areaIndex (1, 3, 7), true, ((mkRat (1803) 5000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [546, 547, 54], ⟨areaIndex (2, 4, 7), true, ((mkRat (381767) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [46, 548, 54], ⟨areaIndex (3, 4, 7), true, ((mkRat (146593) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [62, 424, 92, 2, 537, 32, 541], ⟨areaIndex (4, 5, 8), true, ((mkRat (14449) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [62, 424, 92, 2, 538, 446, 46], ⟨areaIndex (4, 5, 9), true, ((mkRat (200659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [65, 35, 516, 552, 537, 32, 53], ⟨areaIndex (4, 8, 9), true, ((mkRat (126769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [76, 39, 467, 23, 24, 554], ⟨areaIndex (2, 6, 7), true, ((mkRat (182801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [76, 39, 467, 23, 553, 38, 555], ⟨areaIndex (3, 6, 7), true, ((mkRat (172489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 8, false⟩, [148, 549, 551, 39, 347, 541, 48], ⟨areaIndex (3, 6, 8), true, ((mkRat (229949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 9, false⟩, [148, 549, 551, 39, 384, 46, 543], ⟨areaIndex (3, 6, 9), true, ((mkRat (2809) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [123, 549, 47, 545, 6, 92], ⟨areaIndex (0, 3, 6), true, ((mkRat (165783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [87, 526, 561, 47, 6, 11, 537], ⟨areaIndex (0, 4, 6), true, ((mkRat (34527) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [88, 58, 54, 557, 564, 15, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (12689) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 7) 6), [559, 96, 18], ⟨areaIndex (0, 2, 7), true, ((mkRat (92993) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [493, 96, 565], ⟨areaIndex (0, 2, 9), true, ((mkRat (421067) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [562, 563, 565], ⟨areaIndex (0, 3, 9), true, ((mkRat (433123) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [556, 11, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (13037) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [557, 11, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (386659) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [46, 52, 558], ⟨areaIndex (3, 4, 8), true, ((mkRat (312769) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [47, 562, 527], ⟨areaIndex (3, 5, 9), true, ((mkRat (357193) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [4, 569, 5, 9, 70], ⟨areaIndex (0, 2, 8), true, ((mkRat (543607) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [46, 420, 570, 28, 568, 467, 70], ⟨areaIndex (1, 6, 9), true, ((mkRat (19841) 125000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [35, 574, 60], ⟨areaIndex (1, 6, 7), true, ((mkRat (43091) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [87, 526, 561, 47, 6, 11, 569], ⟨areaIndex (0, 4, 6), true, ((mkRat (345271) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 566 (0, 2, 7) true, [((mkRat (-92993) 200000), []), (1, [1, 9])]⟩,
    ⟨.endpoint 573 (0, 2, 8) true, [((mkRat (-543607) 1000000), []), (1, [1, 11])]⟩,
    ⟨.endpoint 5 (0, 2, 4) true, [((mkRat (-347) 500), []), (1, [1])]⟩,
    ⟨.endpoint 569 (0, 4, 8) false, [((mkRat (-13037) 31250), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 24 (1, 2, 7) true, [((mkRat (-347) 500), []), (-1, [0, 1]), (1, [0, 8]), (1, [1, 9])]⟩,
    ⟨.endpoint 475 (1, 2, 4) true, [((mkRat (-397299) 1000000), []), (-1, [0, 1]), (1, [0, 3]), (1, [1])]⟩,
    ⟨.endpoint 571 (3, 4, 8) false, [((mkRat (-1312769) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 53 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 32 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 545 (3, 4, 6) true, [((mkRat (419111) 500000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    ⟨.endpoint 560 (3, 6, 7) false, [((mkRat (-172489) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 46 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 567 (0, 2, 9) true, [((mkRat (-421067) 1000000), []), (1, [1, 13])]⟩,
    ⟨.endpoint 52 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 47 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 11 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 16 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 28 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 35 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 39 (2, 4, 6) true, [((mkRat (-93) 1000), []), (1, [1]), (-1, [1, 7]), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 568 (0, 3, 9) true, [((mkRat (-433123) 1000000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 576 (0, 4, 6) false, [((mkRat (-345271) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 570 (0, 4, 9) false, [((mkRat (-386659) 1000000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 424 (1, 3, 5) false, [((mkRat (-79377) 250000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 575 (1, 6, 7) true, [((mkRat (-43091) 125000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 48 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 572 (3, 5, 9) false, [((mkRat (-357193) 1000000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.endpoint 547 (2, 7, 9) true, [((mkRat (-156447) 1000000), []), (1, [1, 9]), (-1, [1, 13]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 13 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 21 (1, 2, 3) true, [((mkRat (-279) 1000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 50 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩],
    [⟨0, 1, true, ((mkRat (33017) 62500))⟩,
    ⟨0, 9, true, ((mkRat (260409) 500000))⟩,
    ⟨1, 1, true, ((mkRat (543607) 1000000))⟩,
    ⟨2, 1, true, ((mkRat (347) 500))⟩,
    ⟨3, 10, true, ((mkRat (63947) 125000))⟩,
    ⟨4, 9, true, ((mkRat (606363) 1000000))⟩,
    ⟨5, 3, true, ((mkRat (4471) 25000))⟩,
    ⟨6, 10, true, ((mkRat (263989) 500000))⟩,
    ⟨7, 9, false, ((mkRat (867393) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (445663) 500000))⟩,
    ⟨9, 6, false, ((mkRat (38759) 50000))⟩,
    ⟨10, 6, false, ((mkRat (387) 500))⟩,
    ⟨11, 12, true, ((mkRat (471211) 1000000))⟩,
    ⟨12, 13, true, ((mkRat (471647) 1000000))⟩,
    ⟨13, 12, false, ((mkRat (423513) 500000))⟩,
    ⟨14, 7, true, ((mkRat (240491) 1000000))⟩,
    ⟨15, 4, true, ((mkRat (4167) 31250))⟩,
    ⟨16, 5, true, ((mkRat (242943) 1000000))⟩,
    ⟨17, 7, false, ((mkRat (548843) 1000000))⟩,
    ⟨18, 13, false, ((mkRat (787049) 1000000))⟩,
    ⟨19, 6, false, ((mkRat (136009) 200000))⟩,
    ⟨20, 13, true, ((mkRat (15069) 31250))⟩,
    ⟨21, 6, true, ((mkRat (9707) 25000))⟩,
    ⟨22, 12, true, ((mkRat (472897) 1000000))⟩,
    ⟨23, 5, false, ((mkRat (96667) 200000))⟩,
    ⟨24, 7, false, ((mkRat (268653) 500000))⟩,
    ⟨25, 2, false, ((mkRat (38441) 200000))⟩,
    ⟨25, 4, false, ((mkRat (12921) 62500))⟩,
    ⟨25, 11, true, ((mkRat (924137) 1000000))⟩,
    ⟨26, 13, true, ((mkRat (270407) 500000))⟩,
    ⟨27, 12, false, ((mkRat (33327) 40000))⟩,
    ⟨28, 1, false, ((mkRat (445663) 500000))⟩,
    ⟨29, 10, false, ((mkRat (878149) 1000000))⟩,
    ⟨30, 9, false, ((mkRat (216753) 250000))⟩,
    ⟨31, 2, true, ((mkRat (52169) 500000))⟩,
    ⟨32, 8, true, ((mkRat (802441) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (72807) 125000))⟩,
    ⟨33, 1, false, ((mkRat (218963) 250000))⟩,
    ⟨4, 9, true, ((mkRat (303497) 500000))⟩,
    ⟨5, 3, true, ((mkRat (93147) 500000))⟩,
    ⟨34, 10, false, ((mkRat (878061) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (432781) 500000))⟩,
    ⟨8, 0, false, ((mkRat (110749) 125000))⟩,
    ⟨11, 12, true, ((mkRat (483593) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (262817) 1000000))⟩,
    ⟨15, 4, true, ((mkRat (69129) 500000))⟩,
    ⟨16, 5, true, ((mkRat (62857) 250000))⟩,
    ⟨17, 7, false, ((mkRat (523609) 1000000))⟩,
    ⟨18, 13, false, ((mkRat (783113) 1000000))⟩,
    ⟨19, 6, false, ((mkRat (656469) 1000000))⟩,
    ⟨21, 6, true, ((mkRat (49279) 125000))⟩,
    ⟨22, 12, true, ((mkRat (487409) 1000000))⟩,
    ⟨23, 5, false, ((mkRat (472563) 1000000))⟩,
    ⟨25, 2, false, ((mkRat (185297) 1000000))⟩,
    ⟨25, 4, false, ((mkRat (205129) 1000000))⟩,
    ⟨25, 11, true, ((mkRat (930497) 1000000))⟩,
    ⟨26, 13, true, ((mkRat (273657) 500000))⟩,
    ⟨27, 12, false, ((mkRat (415523) 500000))⟩,
    ⟨35, 3, false, ((mkRat (394857) 1000000))⟩,
    ⟨29, 10, false, ((mkRat (877829) 1000000))⟩,
    ⟨30, 9, false, ((mkRat (865517) 1000000))⟩,
    ⟨31, 2, true, ((mkRat (53091) 500000))⟩,
    ⟨32, 8, true, ((mkRat (807079) 1000000))⟩,
    ⟨3, 10, true, ((mkRat (59053) 100000))⟩,
    ⟨33, 1, false, ((mkRat (27071) 31250))⟩,
    ⟨4, 9, true, ((mkRat (304673) 500000))⟩,
    ⟨5, 3, true, ((mkRat (95259) 500000))⟩,
    ⟨34, 10, false, ((mkRat (35101) 40000))⟩,
    ⟨7, 9, false, ((mkRat (864631) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (176781) 200000))⟩,
    ⟨11, 12, true, ((mkRat (122747) 250000))⟩,
    ⟨14, 7, true, ((mkRat (68001) 250000))⟩,
    ⟨15, 4, true, ((mkRat (140901) 1000000))⟩,
    ⟨16, 5, true, ((mkRat (127693) 500000))⟩,
    ⟨17, 7, false, ((mkRat (128873) 250000))⟩,
    ⟨18, 13, false, ((mkRat (390721) 500000))⟩,
    ⟨19, 6, false, ((mkRat (322523) 500000))⟩,
    ⟨21, 6, true, ((mkRat (99273) 250000))⟩,
    ⟨23, 5, false, ((mkRat (467963) 1000000))⟩,
    ⟨25, 2, false, ((mkRat (45417) 250000))⟩,
    ⟨25, 4, false, ((mkRat (203111) 1000000))⟩,
    ⟨25, 11, true, ((mkRat (37411) 40000))⟩,
    ⟨26, 13, true, ((mkRat (551301) 1000000))⟩,
    ⟨27, 12, false, ((mkRat (414839) 500000))⟩,
    ⟨35, 3, false, ((mkRat (393609) 1000000))⟩,
    ⟨29, 10, false, ((mkRat (438691) 500000))⟩,
    ⟨30, 9, false, ((mkRat (864603) 1000000))⟩],
    [((mkRat (347) 500), (mkRat (176781) 200000)), ((mkRat (347) 500), (mkRat (27071) 31250)), ((mkRat (53091) 500000), (mkRat (45417) 250000)), ((mkRat (95259) 500000), (mkRat (393609) 1000000)), ((mkRat (140901) 1000000), (mkRat (203111) 1000000)), ((mkRat (127693) 500000), (mkRat (467963) 1000000)), ((mkRat (99273) 250000), (mkRat (322523) 500000)), ((mkRat (68001) 250000), (mkRat (128873) 250000)), ((mkRat (807079) 1000000), 1), ((mkRat (304673) 500000), (mkRat (864603) 1000000)), ((mkRat (59053) 100000), (mkRat (438691) 500000)), ((mkRat (37411) 40000), 1), ((mkRat (122747) 250000), (mkRat (414839) 500000)), ((mkRat (551301) 1000000), (mkRat (390721) 500000))]⟩⟩

def bittt_node_rmmppppmmmmpppmmmpStage1 : Stage :=
  ⟨[.box (0, 3, 5) true ((mkRat (-54621807713) 250000000000)),
    .box (0, 3, 6) true ((mkRat (-19352472909) 125000000000)),
    .box (0, 3, 9) true ((mkRat (-50071882137) 125000000000)),
    .box (0, 4, 6) false ((mkRat (-48547427343) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-91702697911) 500000000000)),
    .box (0, 6, 8) true ((mkRat (20223295411) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-36465303963) 250000000000)),
    .box (1, 3, 5) false ((mkRat (-53322349101) 500000000000)),
    .box (1, 3, 9) true ((mkRat (-3046485039) 250000000000)),
    .box (1, 5, 6) true ((mkRat (-7901279) 1953125000)),
    .box (1, 5, 7) true ((mkRat (-165235557329) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-33495503677) 200000000000)),
    .box (1, 5, 9) true ((mkRat (-81997717967) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (-2795760439) 31250000000)),
    .box (1, 6, 8) true ((mkRat (-10061135077) 50000000000)),
    .box (1, 6, 9) true ((mkRat (1682925887) 50000000000)),
    .box (1, 8, 9) false ((mkRat (-5217886607) 125000000000)),
    .box (2, 4, 5) true ((mkRat (-127639026417) 500000000000)),
    .box (2, 5, 6) false ((mkRat (2448527231) 62500000000)),
    .box (2, 5, 7) false ((mkRat (-41000005261) 125000000000)),
    .box (2, 5, 8) false ((mkRat (-82139215573) 200000000000)),
    .box (2, 5, 9) false ((mkRat (-175625492033) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (-151469661) 2500000000)),
    .box (2, 6, 8) false ((mkRat (755250489) 100000000000)),
    .box (2, 6, 9) false ((mkRat (310650691) 4000000000)),
    .box (2, 7, 9) true ((mkRat (10993408011) 200000000000)),
    .box (3, 4, 5) true ((mkRat (-10485463119) 25000000000)),
    .box (3, 5, 8) false ((mkRat (-483311914973) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (-148828881197) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-63344855511) 500000000000)),
    .box (3, 6, 9) false ((mkRat (25173466097) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-1920110907) 7812500000)),
    .box (4, 5, 9) true ((mkRat (-93444092907) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-51052326481) 500000000000)),
    .box (4, 6, 9) true ((mkRat (65638625931) 1000000000000)),
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .capacity ⟨(2, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (689737698777) 1000000000000))],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (120409) 250000))),
    (.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.floor (0, 1, 4) false, ((mkRat (33054873) 250000000))),
    (.floor (0, 1, 5) false, ((mkRat (48892647) 500000000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 9) false, ((mkRat (42593209) 125000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 2, 8) true, ((mkRat (12981617) 20000000))),
    (.floor (0, 3, 4) true, ((mkRat (232123460047) 250000000000))),
    (.floor (0, 3, 7) true, ((mkRat (213839) 500000))),
    (.floor (0, 3, 8) true, ((mkRat (96985345853) 125000000000))),
    (.floor (0, 3, 9) true, ((mkRat (50071882137) 125000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.floor (1, 3, 4) true, ((mkRat (124941894383) 500000000000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 4, 6) false, ((mkRat (58144851837) 500000000000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 8) true, ((mkRat (3076353093) 25000000000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [9], ((mkRat (279) 1000))),
    (.floor (2, 5, 7) false, ((mkRat (41000005261) 125000000000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (10485463119) 25000000000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (4, 5, 6) true, ((mkRat (18830177971) 200000000000))),
    (.floor (4, 5, 9) true, ((mkRat (93444092907) 1000000000000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (176781) 200000))),
    (.cap (0, 1, 5) false .box, ((mkRat (35906165691) 200000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (176781) 200000))),
    (.cap (0, 2, 3) true .box, ((mkRat (1229483607) 7812500000))),
    (.cap (0, 2, 4) true .box, ((mkRat (27071) 31250))),
    (.cap (0, 2, 7) true .box, ((mkRat (23405667813) 31250000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (27071) 31250))),
    (.cap (0, 3, 4) true .box, ((mkRat (244942604431) 250000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (226500925009) 500000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (389452868811) 500000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (46864817177) 50000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (220977154693) 250000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (13983905551) 20000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (198276261) 500000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (269121939) 500000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (17521843691) 20000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (268685227581) 500000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (758421) 1000000))),
    (.cap (1, 4, 5) false .box, ((mkRat (33871363327) 125000000000))),
    (.cap (1, 5, 7) true .box, ((mkRat (312899664449) 500000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (8119929699) 25000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (42929) 62500))),
    (.cap (3, 5, 8) false .box, ((mkRat (74958305391) 100000000000))),
    (.cap (3, 5, 9) false .box, ((mkRat (138675616763) 250000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (311067354733) 500000000000)))], #[⟨.relation (.fan (0, 1, 6) 5), [30, 3, 15], ⟨areaIndex (0, 1, 6), true, ((mkRat (56757) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [49, 13, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (5603) 20000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [50, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (69861) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [36, 22, 27], ⟨areaIndex (1, 2, 4), true, ((mkRat (302289) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [73, 36, 22], ⟨areaIndex (1, 4, 6), false, ((mkRat (88061) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 8⟩), [7, 16, 8, 13, 71], ⟨areaIndex (0, 2, 5), true, ((mkRat (178643) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [9, 16, 11, 13, 71], ⟨areaIndex (0, 3, 5), true, ((mkRat (226699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 7, 8⟩), [14, 16, 13, 19, 71], ⟨areaIndex (0, 5, 7), true, ((mkRat (64709) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 6⟩), [36, 0, 22, 7, 73], ⟨areaIndex (0, 2, 6), true, ((mkRat (203131) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [37, 22, 36, 23, 73], ⟨areaIndex (2, 6, 7), true, ((mkRat (84059) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [21, 9, 75, 62, 59], ⟨areaIndex (2, 3, 4), true, ((mkRat (98699) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [41, 1, 24, 10, 66], ⟨areaIndex (1, 3, 7), true, ((mkRat (3067) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 7, 8⟩), [47, 90, 45, 10, 69], ⟨areaIndex (3, 5, 7), true, ((mkRat (339157) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [51, 2, 28, 14, 71], ⟨areaIndex (1, 4, 7), true, ((mkRat (21979) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [40, 16, 45, 13, 67], ⟨areaIndex (4, 5, 8), true, ((mkRat (228581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 9⟩), [40, 17, 46, 13, 67], ⟨areaIndex (4, 5, 9), true, ((mkRat (143383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [38, 31, 23, 55, 78], ⟨areaIndex (2, 7, 9), true, ((mkRat (151879) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [96, 31, 95, 55, 78], ⟨areaIndex (3, 7, 9), true, ((mkRat (4799) 50000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [36, 1, 22, 9, 88, 62, 73], ⟨areaIndex (0, 3, 6), true, ((mkRat (3547) 20000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [87, 18, 36, 4, 22, 14, 64], ⟨areaIndex (1, 4, 6), true, ((mkRat (5247) 25000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [25, 18, 44, 4, 26, 91, 68], ⟨areaIndex (1, 5, 6), true, ((mkRat (65813) 500000))⟩⟩,
    ⟨.relation (.six 0 7 2 3 4 6), [94, 18, 36, 10, 32, 14, 64], ⟨areaIndex (3, 4, 6), true, ((mkRat (163787) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [40, 18, 44, 14, 105, 91, 68], ⟨areaIndex (4, 5, 6), true, ((mkRat (80077) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [43, 84, 86, 26, 12, 103, 66], ⟨areaIndex (1, 6, 9), true, ((mkRat (13927) 100000))⟩⟩,
    ⟨.relation (.six 3 9 0 2 4 6), [36, 12, 85, 35, 92, 43, 63], ⟨areaIndex (3, 6, 9), true, ((mkRat (94887) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [21, 52, 33, 29, 23, 43, 76], ⟨areaIndex (2, 4, 9), true, ((mkRat (32679) 250000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [6, 106, 94, 15, 7, 44, 66], ⟨areaIndex (2, 5, 6), true, ((mkRat (99813) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 0 2 3 4), [6, 98, 94, 16, 7, 45, 66], ⟨areaIndex (2, 5, 8), true, ((mkRat (266007) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [90, 58, 16, 101, 11, 55, 81], ⟨areaIndex (0, 7, 9), true, ((mkRat (136297) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [104, 3, 15], ⟨areaIndex (0, 1, 6), true, ((mkRat (322411) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [31, 61, 112], ⟨areaIndex (0, 1, 9), false, ((mkRat (40913) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [66, 90, 13], ⟨areaIndex (3, 4, 5), false, ((mkRat (82509) 125000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [106, 13, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (173077) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [98, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (414581) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [99, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (329383) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [112, 20, 58], ⟨areaIndex (0, 7, 8), true, ((mkRat (322297) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 7)), [33, 72, 23], ⟨areaIndex (1, 3, 7), true, ((mkRat (390447) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [36, 22, 103], ⟨areaIndex (1, 2, 4), true, ((mkRat (9897) 25000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [44, 26, 104], ⟨areaIndex (1, 3, 5), true, ((mkRat (158813) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [31, 107, 57], ⟨areaIndex (1, 6, 7), true, ((mkRat (32527) 100000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [36, 110, 106], ⟨areaIndex (2, 4, 5), true, ((mkRat (352967) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [109, 100, 52], ⟨areaIndex (2, 4, 7), true, ((mkRat (75119) 200000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 9)), [110, 39, 53], ⟨areaIndex (2, 5, 9), true, ((mkRat (285813) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 101, 52], ⟨areaIndex (3, 4, 7), true, ((mkRat (14099) 50000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [44, 108, 53], ⟨areaIndex (3, 5, 9), true, ((mkRat (280887) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (5, 1, 4, 9, 3) false)) ⟨areaIndex (1, 3, 5), areaIndex (3, 5, 9), areaIndex (1, 5, 9), (mkRat (1023) 1000)⟩, [122, 82], ⟨areaIndex (1, 5, 9), true, ((mkRat (145399) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (7, 8, 4, 1, 5) true)) ⟨areaIndex (5, 7, 8), areaIndex (1, 5, 7), areaIndex (1, 7, 8), (mkRat (1023) 1000)⟩, [54, 78], ⟨areaIndex (1, 7, 8), true, ((mkRat (108327) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [59, 122, 90, 3, 117, 28, 42], ⟨areaIndex (4, 5, 8), true, ((mkRat (45827) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [59, 122, 90, 3, 118, 29, 43], ⟨areaIndex (4, 5, 9), true, ((mkRat (88971) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 3, false⟩, [61, 31, 112, 5, 6, 21, 33], ⟨areaIndex (2, 3, 9), true, ((mkRat (1521) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [61, 31, 112, 5, 117, 28, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (25367) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [114, 129, 17, 3, 6, 21, 133], ⟨areaIndex (2, 3, 5), true, ((mkRat (123709) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [114, 129, 17, 3, 18, 123, 57], ⟨areaIndex (5, 6, 7), true, ((mkRat (62999) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 1, 4, true⟩, [63, 124, 13, 89, 2, 121], ⟨areaIndex (1, 4, 5), true, ((mkRat (96373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [63, 36, 116, 92, 9, 94], ⟨areaIndex (3, 4, 6), true, ((mkRat (89279) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 7, false⟩, [63, 36, 116, 92, 10, 33, 127], ⟨areaIndex (3, 6, 7), true, ((mkRat (173243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [63, 36, 116, 92, 12, 133, 43], ⟨areaIndex (3, 6, 9), true, ((mkRat (3437) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 5, 9, true⟩, [64, 93, 18, 92, 17, 126, 55], ⟨areaIndex (5, 6, 9), true, ((mkRat (116941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 4, true⟩, [66, 40, 13, 90, 63, 94], ⟨areaIndex (2, 4, 5), false, ((mkRat (564871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [68, 139, 18, 102, 16, 45, 54], ⟨areaIndex (5, 6, 8), true, ((mkRat (51777) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [71, 131, 16, 13, 14, 119], ⟨areaIndex (0, 5, 7), true, ((mkRat (135177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [71, 131, 16, 13, 61, 97, 130], ⟨areaIndex (1, 5, 7), false, ((mkRat (619743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 2, 8, true⟩, [71, 131, 16, 13, 65, 80], ⟨areaIndex (2, 5, 8), false, ((mkRat (727187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [73, 36, 103, 22, 23, 125], ⟨areaIndex (2, 6, 7), true, ((mkRat (184809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [73, 36, 103, 22, 120, 33, 127], ⟨areaIndex (3, 6, 7), true, ((mkRat (88523) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [145, 55, 31, 129, 60, 61], ⟨areaIndex (0, 1, 9), false, ((mkRat (129113) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [145, 55, 31, 129, 21, 135, 33], ⟨areaIndex (2, 3, 9), true, ((mkRat (125519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 8, false⟩, [142, 106, 110, 36, 34, 42, 45], ⟨areaIndex (3, 6, 8), true, ((mkRat (24461) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [115, 106, 44, 138, 9, 90], ⟨areaIndex (0, 3, 6), true, ((mkRat (192143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [81, 143, 151, 44, 9, 13, 117], ⟨areaIndex (0, 4, 6), true, ((mkRat (363743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 2, 5, true⟩, [81, 143, 151, 44, 135, 111], ⟨areaIndex (2, 5, 6), true, ((mkRat (50093) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [81, 56, 48, 128, 24, 137, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (56441) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [83, 55, 52, 132, 153, 15, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (4171) 31250))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (39) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.floor (1, 4, 7) false), ((mkRat (97375214941) 1000000000000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (268685227581) 500000000000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (49683320997) 125000000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20449) 15625)⟩, [121, 72], ⟨areaIndex (1, 3, 4), true, ((mkRat (137963) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [148, 152, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (462189) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [140, 152, 156], ⟨areaIndex (0, 3, 9), true, ((mkRat (92619) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [131, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (83027) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [132, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (181971) 500000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [154, 147, 136], ⟨areaIndex (2, 5, 7), true, ((mkRat (410993) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [138, 44, 106], ⟨areaIndex (3, 4, 5), true, ((mkRat (13491) 31250))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [43, 48, 134], ⟨areaIndex (3, 4, 8), true, ((mkRat (62567) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [44, 148, 136], ⟨areaIndex (3, 5, 7), true, ((mkRat (99011) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [44, 140, 141], ⟨areaIndex (3, 5, 9), true, ((mkRat (347421) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [121, 130, 23, 28, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (6131) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [43, 1, 157, 159, 66], ⟨areaIndex (1, 3, 9), true, ((mkRat (49073) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [94, 153, 36, 9, 63], ⟨areaIndex (3, 4, 6), true, ((mkRat (91283) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [163, 16, 45, 13, 67], ⟨areaIndex (4, 5, 8), true, ((mkRat (46221) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [51, 4, 167, 119, 70], ⟨areaIndex (1, 7, 8), true, ((mkRat (117729) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [162, 31, 23, 55, 145], ⟨areaIndex (2, 7, 9), true, ((mkRat (165817) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [165, 31, 120, 55, 145], ⟨areaIndex (3, 7, 9), true, ((mkRat (59011) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 9), [122, 161, 166, 2, 168, 13, 66], ⟨areaIndex (1, 5, 9), true, ((mkRat (367) 2000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [121, 18, 36, 4, 22, 14, 64], ⟨areaIndex (1, 4, 6), true, ((mkRat (221501) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [122, 18, 44, 4, 26, 144, 68], ⟨areaIndex (1, 5, 6), true, ((mkRat (68463) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [163, 18, 44, 14, 169, 144, 68], ⟨areaIndex (4, 5, 6), true, ((mkRat (166091) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 9), [94, 20, 43, 8, 150, 160, 69], ⟨areaIndex (2, 4, 9), true, ((mkRat (69791) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 9), [13, 168, 17, 157, 161, 122, 59], ⟨areaIndex (4, 5, 9), true, ((mkRat (11279) 62500))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [43, 113, 161, 26, 159, 175, 66], ⟨areaIndex (1, 6, 9), true, ((mkRat (84921) 500000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [6, 177, 94, 15, 7, 44, 66], ⟨areaIndex (2, 5, 6), true, ((mkRat (100377) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 0 2 3 4), [6, 170, 94, 16, 7, 45, 66], ⟨areaIndex (2, 5, 8), true, ((mkRat (266127) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [90, 58, 16, 173, 11, 55, 81], ⟨areaIndex (0, 7, 9), true, ((mkRat (17379) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [176, 3, 15], ⟨areaIndex (0, 1, 6), true, ((mkRat (327711) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [174, 3, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (74857) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [170, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (83421) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [179, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (5726) 15625))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [183, 20, 58], ⟨areaIndex (0, 7, 8), true, ((mkRat (40629) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [36, 22, 175], ⟨areaIndex (1, 2, 4), true, ((mkRat (407501) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [44, 26, 176], ⟨areaIndex (1, 3, 5), true, ((mkRat (161463) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [173, 168, 31], ⟨areaIndex (1, 3, 7), true, ((mkRat (203657) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [31, 180, 57], ⟨areaIndex (1, 6, 7), true, ((mkRat (177921) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [36, 181, 177], ⟨areaIndex (2, 4, 5), true, ((mkRat (89867) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [178, 172, 52], ⟨areaIndex (2, 4, 7), true, ((mkRat (398399) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [169, 44, 177], ⟨areaIndex (3, 4, 5), true, ((mkRat (441657) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 173, 52], ⟨areaIndex (3, 4, 7), true, ((mkRat (152011) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [59, 190, 90, 3, 186, 28, 164], ⟨areaIndex (4, 5, 8), true, ((mkRat (14733) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [59, 190, 90, 3, 187, 155, 43], ⟨areaIndex (4, 5, 9), true, ((mkRat (99003) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [61, 31, 183, 185, 186, 28, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (1271) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [149, 174, 17, 3, 6, 21, 150], ⟨areaIndex (2, 3, 5), true, ((mkRat (1559) 12500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [149, 174, 17, 3, 18, 192, 57], ⟨areaIndex (5, 6, 7), true, ((mkRat (8179) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 1, 4, true⟩, [63, 193, 13, 89, 2, 189], ⟨areaIndex (1, 4, 5), true, ((mkRat (98613) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 7, false⟩, [63, 36, 153, 92, 158, 33, 196], ⟨areaIndex (3, 6, 7), true, ((mkRat (182117) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [63, 36, 153, 92, 159, 150, 43], ⟨areaIndex (3, 6, 9), true, ((mkRat (73193) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [66, 195, 13, 90, 66], ⟨areaIndex (0, 3, 5), false, ((mkRat (222557) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [68, 203, 18, 152, 16, 45, 54], ⟨areaIndex (5, 6, 8), true, ((mkRat (210641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [68, 203, 18, 152, 17, 166, 55], ⟨areaIndex (5, 6, 9), true, ((mkRat (123377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [71, 197, 16, 13, 14, 188], ⟨areaIndex (0, 5, 7), true, ((mkRat (135541) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [71, 197, 16, 13, 61, 167, 171], ⟨areaIndex (1, 5, 7), false, ((mkRat (771) 1250))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [73, 36, 175, 22, 23, 194], ⟨areaIndex (2, 6, 7), true, ((mkRat (188749) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [73, 36, 175, 22, 191, 33, 196], ⟨areaIndex (3, 6, 7), true, ((mkRat (183769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [209, 55, 31, 174, 60, 61], ⟨areaIndex (0, 1, 9), false, ((mkRat (161107) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [209, 55, 31, 174, 21, 200, 33], ⟨areaIndex (2, 3, 9), true, ((mkRat (125827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [209, 55, 31, 174, 191, 165], ⟨areaIndex (3, 7, 9), true, ((mkRat (15141) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 8, false⟩, [142, 177, 181, 36, 34, 164, 45], ⟨areaIndex (3, 6, 8), true, ((mkRat (125389) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [115, 177, 44, 169, 9, 90], ⟨areaIndex (0, 3, 6), true, ((mkRat (2419) 12500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [81, 206, 215, 44, 9, 13, 186], ⟨areaIndex (0, 4, 6), true, ((mkRat (183997) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 2, 5, true⟩, [81, 206, 215, 44, 200, 182], ⟨areaIndex (2, 5, 6), true, ((mkRat (101083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [81, 56, 48, 166, 157, 202, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (116391) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [83, 55, 52, 198, 217, 15, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (134107) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (39) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.floor (1, 4, 7) false), ((mkRat (97375214941) 1000000000000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (268685227581) 500000000000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (49683320997) 125000000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20449) 15625)⟩, [189, 72], ⟨areaIndex (1, 3, 4), true, ((mkRat (142013) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [211, 216, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (470289) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [204, 216, 220], ⟨areaIndex (0, 3, 9), true, ((mkRat (474013) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [197, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (13179) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [198, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (192003) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [214, 168, 31], ⟨areaIndex (1, 3, 7), true, ((mkRat (20521) 50000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [218, 210, 201], ⟨areaIndex (2, 5, 7), true, ((mkRat (52587) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [43, 48, 199], ⟨areaIndex (3, 4, 8), true, ((mkRat (3131) 10000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [44, 211, 201], ⟨areaIndex (3, 5, 7), true, ((mkRat (407633) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [44, 204, 207], ⟨areaIndex (3, 5, 9), true, ((mkRat (362763) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [189, 171, 23, 28, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (12843) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [43, 1, 221, 223, 66], ⟨areaIndex (1, 3, 9), true, ((mkRat (101643) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [94, 217, 36, 9, 63], ⟨areaIndex (3, 4, 6), true, ((mkRat (91767) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [94, 224, 228, 7, 66], ⟨areaIndex (2, 4, 8), true, ((mkRat (38343) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [94, 225, 43, 7, 66], ⟨areaIndex (2, 4, 9), true, ((mkRat (143241) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [195, 16, 45, 13, 205], ⟨areaIndex (4, 5, 8), true, ((mkRat (118639) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [51, 4, 231, 188, 70], ⟨areaIndex (1, 7, 8), true, ((mkRat (24049) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [227, 31, 23, 55, 209], ⟨areaIndex (2, 7, 9), true, ((mkRat (168071) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [229, 31, 226, 55, 209], ⟨areaIndex (3, 7, 9), true, ((mkRat (7709) 62500))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 9), [190, 225, 230, 2, 232, 13, 66], ⟨areaIndex (1, 5, 9), true, ((mkRat (3044) 15625))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [189, 18, 36, 4, 22, 14, 64], ⟨areaIndex (1, 4, 6), true, ((mkRat (6967) 31250))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [190, 18, 44, 4, 26, 208, 68], ⟨areaIndex (1, 5, 6), true, ((mkRat (68801) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [195, 18, 44, 14, 233, 208, 68], ⟨areaIndex (4, 5, 6), true, ((mkRat (167533) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [43, 184, 225, 26, 223, 241, 66], ⟨areaIndex (1, 6, 9), true, ((mkRat (21927) 125000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 4 8), [189, 45, 234, 190, 28, 200, 74], ⟨areaIndex (3, 4, 5), true, ((mkRat (112277) 250000))⟩⟩,
    ⟨.relation (.six 5 8 0 2 3 4), [6, 236, 94, 16, 7, 45, 66], ⟨areaIndex (2, 5, 8), true, ((mkRat (532839) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [90, 58, 16, 239, 11, 55, 81], ⟨areaIndex (0, 7, 9), true, ((mkRat (34923) 250000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [189, 58, 234, 31, 28, 238, 74], ⟨areaIndex (4, 7, 9), true, ((mkRat (4683) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [242, 3, 15], ⟨areaIndex (0, 1, 6), true, ((mkRat (328387) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [240, 3, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (385601) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [245, 66, 13], ⟨areaIndex (0, 3, 5), false, ((mkRat (437663) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [236, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (211639) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [247, 20, 58], ⟨areaIndex (0, 7, 8), true, ((mkRat (81423) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [36, 22, 241], ⟨areaIndex (1, 2, 4), true, ((mkRat (25559) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [44, 26, 242], ⟨areaIndex (1, 3, 5), true, ((mkRat (161801) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [239, 232, 31], ⟨areaIndex (1, 3, 7), true, ((mkRat (41963) 100000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [31, 244, 57], ⟨areaIndex (1, 6, 7), true, ((mkRat (45177) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [36, 218, 243], ⟨areaIndex (2, 4, 5), true, ((mkRat (22601) 62500))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [235, 238, 248], ⟨areaIndex (2, 4, 7), true, ((mkRat (101243) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 239, 248], ⟨areaIndex (3, 4, 7), true, ((mkRat (77501) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [59, 255, 90, 3, 252, 28, 228], ⟨areaIndex (4, 5, 8), true, ((mkRat (47653) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [59, 255, 90, 3, 225, 219, 43], ⟨areaIndex (4, 5, 9), true, ((mkRat (205537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [61, 31, 247, 250, 252, 28, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (511) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [212, 240, 17, 3, 6, 21, 213], ⟨areaIndex (2, 3, 5), true, ((mkRat (124823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [212, 240, 17, 3, 18, 257, 57], ⟨areaIndex (5, 6, 7), true, ((mkRat (16467) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 1, 4, true⟩, [63, 258, 13, 89, 2, 254], ⟨areaIndex (1, 4, 5), true, ((mkRat (12387) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 7, false⟩, [63, 36, 217, 92, 222, 33, 260], ⟨areaIndex (3, 6, 7), true, ((mkRat (184389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [63, 36, 217, 92, 223, 213, 43], ⟨areaIndex (3, 6, 9), true, ((mkRat (147849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [68, 267, 18, 216, 16, 45, 54], ⟨areaIndex (5, 6, 8), true, ((mkRat (21097) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [68, 267, 18, 216, 17, 230, 55], ⟨areaIndex (5, 6, 9), true, ((mkRat (125209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [71, 261, 16, 13, 14, 253], ⟨areaIndex (0, 5, 7), true, ((mkRat (135629) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [71, 261, 16, 13, 61, 231, 237], ⟨areaIndex (1, 5, 7), false, ((mkRat (615693) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [73, 36, 241, 22, 23, 259], ⟨areaIndex (2, 6, 7), true, ((mkRat (47471) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [73, 36, 241, 22, 256, 33, 260], ⟨areaIndex (3, 6, 7), true, ((mkRat (186931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [272, 55, 31, 240, 60, 61], ⟨areaIndex (0, 1, 9), false, ((mkRat (643997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [272, 55, 31, 240, 21, 264, 33], ⟨areaIndex (2, 3, 9), true, ((mkRat (62951) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [272, 55, 31, 240, 256, 229], ⟨areaIndex (3, 7, 9), true, ((mkRat (124957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 8, false⟩, [142, 243, 218, 36, 34, 228, 45], ⟨areaIndex (3, 6, 8), true, ((mkRat (125531) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [115, 243, 44, 233, 9, 90], ⟨areaIndex (0, 3, 6), true, ((mkRat (48463) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [81, 269, 278, 44, 9, 13, 252], ⟨areaIndex (0, 4, 6), true, ((mkRat (184563) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 2, 5, true⟩, [81, 269, 278, 44, 264, 246], ⟨areaIndex (2, 5, 6), true, ((mkRat (2531) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [81, 56, 48, 230, 221, 266, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (7341) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [83, 55, 248, 262, 280, 15, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (33569) 250000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (39) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.floor (1, 4, 7) false), ((mkRat (97375214941) 1000000000000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (268685227581) 500000000000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (49683320997) 125000000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (20449) 15625)⟩, [254, 72], ⟨areaIndex (1, 3, 4), true, ((mkRat (35629) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [268, 279, 283], ⟨areaIndex (0, 3, 9), true, ((mkRat (475977) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [261, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (84853) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [262, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (391537) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [277, 232, 31], ⟨areaIndex (1, 3, 7), true, ((mkRat (421243) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [281, 273, 265], ⟨areaIndex (2, 5, 7), true, ((mkRat (21143) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [43, 48, 263], ⟨areaIndex (3, 4, 8), true, ((mkRat (251) 800))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [44, 274, 265], ⟨areaIndex (3, 5, 7), true, ((mkRat (411667) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [44, 268, 270], ⟨areaIndex (3, 5, 9), true, ((mkRat (183029) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [254, 237, 23, 28, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (64899) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [43, 1, 284, 285, 66], ⟨areaIndex (1, 3, 9), true, ((mkRat (25543) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [94, 280, 36, 9, 63], ⟨areaIndex (3, 4, 6), true, ((mkRat (11487) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [94, 286, 290, 7, 66], ⟨areaIndex (2, 4, 8), true, ((mkRat (76929) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [94, 287, 43, 7, 66], ⟨areaIndex (2, 4, 9), true, ((mkRat (144759) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [245, 16, 45, 13, 251], ⟨areaIndex (4, 5, 8), true, ((mkRat (242901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [51, 4, 293, 253, 70], ⟨areaIndex (1, 7, 8), true, ((mkRat (24169) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [289, 31, 23, 55, 272], ⟨areaIndex (2, 7, 9), true, ((mkRat (1687) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [291, 31, 288, 55, 272], ⟨areaIndex (3, 7, 9), true, ((mkRat (12581) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 9), [255, 287, 292, 2, 294, 13, 66], ⟨areaIndex (1, 5, 9), true, ((mkRat (198113) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [254, 18, 36, 4, 22, 14, 64], ⟨areaIndex (1, 4, 6), true, ((mkRat (55781) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [255, 18, 44, 4, 26, 271, 68], ⟨areaIndex (1, 5, 6), true, ((mkRat (137693) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [245, 18, 44, 14, 295, 271, 68], ⟨areaIndex (4, 5, 6), true, ((mkRat (21061) 125000))⟩⟩,
    ⟨.relation (.six 1 4 2 3 5 8), [264, 28, 45, 254, 79, 77, 146], ⟨areaIndex (1, 3, 4), true, ((mkRat (57043) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [43, 249, 287, 26, 285, 303, 66], ⟨areaIndex (1, 6, 9), true, ((mkRat (176729) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 4 8), [254, 45, 296, 255, 28, 264, 74], ⟨areaIndex (3, 4, 5), true, ((mkRat (225429) 500000))⟩⟩,
    ⟨.relation (.six 5 8 0 2 3 4), [6, 298, 94, 16, 7, 45, 66], ⟨areaIndex (2, 5, 8), true, ((mkRat (533373) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [90, 58, 16, 301, 11, 55, 81], ⟨areaIndex (0, 7, 9), true, ((mkRat (69999) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [254, 58, 296, 31, 28, 300, 74], ⟨areaIndex (4, 7, 9), true, ((mkRat (93983) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [304, 3, 15], ⟨areaIndex (0, 1, 6), true, ((mkRat (164239) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [302, 3, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (194449) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [308, 66, 13], ⟨areaIndex (0, 3, 5), false, ((mkRat (435913) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [298, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (428901) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [310, 20, 58], ⟨areaIndex (0, 7, 8), true, ((mkRat (162999) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [36, 22, 303], ⟨areaIndex (1, 2, 4), true, ((mkRat (102281) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [44, 26, 304], ⟨areaIndex (1, 3, 5), true, ((mkRat (323693) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [301, 294, 31], ⟨areaIndex (1, 3, 7), true, ((mkRat (211577) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [31, 307, 57], ⟨areaIndex (1, 6, 7), true, ((mkRat (362729) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [36, 281, 305], ⟨areaIndex (2, 4, 5), true, ((mkRat (45341) 125000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [297, 300, 311], ⟨areaIndex (2, 4, 7), true, ((mkRat (203721) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 301, 311], ⟨areaIndex (3, 4, 7), true, ((mkRat (312793) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [59, 318, 90, 3, 287, 282, 43], ⟨areaIndex (4, 5, 9), true, ((mkRat (104299) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [61, 31, 310, 313, 315, 28, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (128341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [275, 302, 17, 3, 6, 21, 276], ⟨areaIndex (2, 3, 5), true, ((mkRat (15607) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [275, 302, 17, 3, 18, 320, 57], ⟨areaIndex (5, 6, 7), true, ((mkRat (131951) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 1, 4, true⟩, [63, 321, 13, 89, 2, 317], ⟨areaIndex (1, 4, 5), true, ((mkRat (19857) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [63, 36, 280, 92, 285, 276, 43], ⟨areaIndex (3, 6, 9), true, ((mkRat (74067) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [68, 274, 18, 279, 16, 45, 54], ⟨areaIndex (5, 6, 8), true, ((mkRat (211049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [68, 274, 18, 279, 17, 292, 55], ⟨areaIndex (5, 6, 9), true, ((mkRat (62801) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [71, 298, 16, 13, 14, 316], ⟨areaIndex (0, 5, 7), true, ((mkRat (135669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [71, 298, 16, 13, 61, 293, 299], ⟨areaIndex (1, 5, 7), false, ((mkRat (615431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [73, 36, 303, 22, 23, 322], ⟨areaIndex (2, 6, 7), true, ((mkRat (190311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [73, 36, 303, 22, 319, 33, 323], ⟨areaIndex (3, 6, 7), true, ((mkRat (94011) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [333, 55, 31, 302, 60, 61], ⟨areaIndex (0, 1, 9), false, ((mkRat (128779) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [333, 55, 31, 302, 21, 326, 33], ⟨areaIndex (2, 3, 9), true, ((mkRat (125921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [333, 55, 31, 302, 319, 291], ⟨areaIndex (3, 7, 9), true, ((mkRat (15769) 125000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 8, false⟩, [142, 305, 281, 36, 34, 290, 45], ⟨areaIndex (3, 6, 8), true, ((mkRat (7851) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [115, 305, 44, 295, 9, 90], ⟨areaIndex (0, 3, 6), true, ((mkRat (193941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [81, 330, 339, 44, 9, 13, 315], ⟨areaIndex (0, 4, 6), true, ((mkRat (46239) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 2, 5, true⟩, [81, 330, 339, 44, 326, 309], ⟨areaIndex (2, 5, 6), true, ((mkRat (6333) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [81, 56, 48, 292, 306, 328, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (117627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [83, 55, 311, 324, 341, 15, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (67197) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [329, 340, 344], ⟨areaIndex (0, 3, 9), true, ((mkRat (476469) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [324, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (197299) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [338, 294, 31], ⟨areaIndex (1, 3, 7), true, ((mkRat (52937) 125000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [342, 334, 327], ⟨areaIndex (2, 5, 7), true, ((mkRat (42359) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [43, 48, 325], ⟨areaIndex (3, 4, 8), true, ((mkRat (314341) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [44, 335, 327], ⟨areaIndex (3, 5, 7), true, ((mkRat (412973) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [44, 329, 331], ⟨areaIndex (3, 5, 9), true, ((mkRat (22921) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [317, 299, 23, 28, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (130103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [43, 1, 306, 345, 66], ⟨areaIndex (1, 3, 9), true, ((mkRat (6393) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [94, 341, 36, 9, 63], ⟨areaIndex (3, 4, 6), true, ((mkRat (45993) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [94, 315, 349, 7, 66], ⟨areaIndex (2, 4, 8), true, ((mkRat (309069) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [94, 346, 43, 7, 66], ⟨areaIndex (2, 4, 9), true, ((mkRat (1163) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [308, 16, 45, 13, 314], ⟨areaIndex (4, 5, 8), true, ((mkRat (977) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [51, 4, 352, 316, 70], ⟨areaIndex (1, 7, 8), true, ((mkRat (60501) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [348, 31, 23, 55, 333], ⟨areaIndex (2, 7, 9), true, ((mkRat (168883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [350, 31, 347, 55, 333], ⟨areaIndex (3, 7, 9), true, ((mkRat (126401) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 9), [318, 346, 351, 2, 353, 13, 66], ⟨areaIndex (1, 5, 9), true, ((mkRat (7971) 40000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [317, 18, 36, 4, 22, 14, 64], ⟨areaIndex (1, 4, 6), true, ((mkRat (111573) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [318, 18, 44, 4, 26, 332, 68], ⟨areaIndex (1, 5, 6), true, ((mkRat (137709) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [308, 18, 44, 14, 354, 332, 68], ⟨areaIndex (4, 5, 6), true, ((mkRat (84369) 500000))⟩⟩,
    ⟨.relation (.six 1 4 2 3 5 8), [326, 28, 45, 317, 79, 77, 146], ⟨areaIndex (1, 3, 4), true, ((mkRat (285391) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [43, 312, 346, 26, 345, 362, 66], ⟨areaIndex (1, 6, 9), true, ((mkRat (177151) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 4 8), [317, 45, 355, 318, 28, 326, 74], ⟨areaIndex (3, 4, 5), true, ((mkRat (90307) 200000))⟩⟩,
    ⟨.relation (.six 5 8 0 2 3 4), [6, 357, 94, 16, 7, 45, 66], ⟨areaIndex (2, 5, 8), true, ((mkRat (533501) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [90, 58, 16, 360, 11, 55, 81], ⟨areaIndex (0, 7, 9), true, ((mkRat (140071) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [317, 58, 355, 31, 28, 359, 74], ⟨areaIndex (4, 7, 9), true, ((mkRat (18833) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [363, 3, 15], ⟨areaIndex (0, 1, 6), true, ((mkRat (164247) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [361, 3, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (19503) 50000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [367, 66, 13], ⟨areaIndex (0, 3, 5), false, ((mkRat (108809) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [357, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (1721) 4000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [369, 20, 58], ⟨areaIndex (0, 7, 8), true, ((mkRat (326071) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [36, 22, 362], ⟨areaIndex (1, 2, 4), true, ((mkRat (204573) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [44, 26, 363], ⟨areaIndex (1, 3, 5), true, ((mkRat (323709) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [360, 353, 31], ⟨areaIndex (1, 3, 7), true, ((mkRat (423977) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [31, 366, 57], ⟨areaIndex (1, 6, 7), true, ((mkRat (363151) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [36, 342, 364], ⟨areaIndex (2, 4, 5), true, ((mkRat (181533) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [356, 359, 370], ⟨areaIndex (2, 4, 7), true, ((mkRat (408423) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 360, 370], ⟨areaIndex (3, 4, 7), true, ((mkRat (156783) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [59, 377, 90, 3, 346, 343, 43], ⟨areaIndex (4, 5, 9), true, ((mkRat (209769) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [61, 31, 369, 372, 374, 28, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (128483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [336, 361, 17, 3, 6, 21, 337], ⟨areaIndex (2, 3, 5), true, ((mkRat (1951) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [336, 361, 17, 3, 18, 379, 57], ⟨areaIndex (5, 6, 7), true, ((mkRat (66009) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 1, 4, true⟩, [63, 380, 13, 89, 2, 376], ⟨areaIndex (1, 4, 5), true, ((mkRat (99339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [63, 36, 341, 92, 345, 337, 43], ⟨areaIndex (3, 6, 9), true, ((mkRat (5929) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [68, 335, 18, 340, 16, 45, 54], ⟨areaIndex (5, 6, 8), true, ((mkRat (21107) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [68, 335, 18, 340, 17, 351, 55], ⟨areaIndex (5, 6, 9), true, ((mkRat (125683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [71, 357, 16, 13, 14, 375], ⟨areaIndex (0, 5, 7), true, ((mkRat (135679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [71, 357, 16, 13, 61, 352, 358], ⟨areaIndex (1, 5, 7), false, ((mkRat (61537) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [73, 36, 362, 22, 23, 381], ⟨areaIndex (2, 6, 7), true, ((mkRat (190481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [73, 36, 362, 22, 378, 33, 382], ⟨areaIndex (3, 6, 7), true, ((mkRat (188297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [392, 55, 31, 361, 60, 61], ⟨areaIndex (0, 1, 9), false, ((mkRat (643871) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [392, 55, 31, 361, 21, 385, 33], ⟨areaIndex (2, 3, 9), true, ((mkRat (5037) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [392, 55, 31, 361, 378, 350], ⟨areaIndex (3, 7, 9), true, ((mkRat (126487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 8, false⟩, [142, 364, 342, 36, 34, 349, 45], ⟨areaIndex (3, 6, 8), true, ((mkRat (251367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [115, 364, 44, 354, 9, 90], ⟨areaIndex (0, 3, 6), true, ((mkRat (194003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [81, 389, 398, 44, 9, 13, 374], ⟨areaIndex (0, 4, 6), true, ((mkRat (370103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 2, 5, true⟩, [81, 389, 398, 44, 385, 368], ⟨areaIndex (2, 5, 6), true, ((mkRat (2027) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [81, 56, 48, 351, 365, 387, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (14707) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [83, 55, 370, 383, 400, 15, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (67211) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [388, 399, 403], ⟨areaIndex (0, 3, 9), true, ((mkRat (9533) 20000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [383, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (395769) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [397, 353, 31], ⟨areaIndex (1, 3, 7), true, ((mkRat (424063) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [401, 393, 386], ⟨areaIndex (2, 5, 7), true, ((mkRat (423849) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [43, 48, 384], ⟨areaIndex (3, 4, 8), true, ((mkRat (314483) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [44, 394, 386], ⟨areaIndex (3, 5, 7), true, ((mkRat (82663) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [44, 388, 390], ⟨areaIndex (3, 5, 9), true, ((mkRat (91727) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [376, 358, 23, 28, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (130179) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [43, 1, 365, 404, 66], ⟨areaIndex (1, 3, 9), true, ((mkRat (102357) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [94, 400, 36, 9, 63], ⟨areaIndex (3, 4, 6), true, ((mkRat (36803) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [94, 374, 408, 7, 66], ⟨areaIndex (2, 4, 8), true, ((mkRat (309441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [94, 405, 43, 7, 66], ⟨areaIndex (2, 4, 9), true, ((mkRat (145611) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [367, 16, 45, 13, 373], ⟨areaIndex (4, 5, 8), true, ((mkRat (122387) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [51, 4, 411, 375, 70], ⟨areaIndex (1, 7, 8), true, ((mkRat (121041) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [407, 31, 23, 55, 392], ⟨areaIndex (2, 7, 9), true, ((mkRat (84469) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [409, 31, 406, 55, 392], ⟨areaIndex (3, 7, 9), true, ((mkRat (126551) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 9), [377, 405, 410, 2, 412, 13, 66], ⟨areaIndex (1, 5, 9), true, ((mkRat (24963) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [376, 18, 36, 4, 22, 14, 64], ⟨areaIndex (1, 4, 6), true, ((mkRat (223149) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [377, 18, 44, 4, 26, 391, 68], ⟨areaIndex (1, 5, 6), true, ((mkRat (8607) 62500))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [367, 18, 44, 14, 413, 391, 68], ⟨areaIndex (4, 5, 6), true, ((mkRat (42207) 250000))⟩⟩,
    ⟨.relation (.six 1 4 2 3 5 8), [385, 28, 45, 376, 79, 77, 146], ⟨areaIndex (1, 3, 4), true, ((mkRat (285413) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [43, 371, 405, 26, 404, 421, 66], ⟨areaIndex (1, 6, 9), true, ((mkRat (177307) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 4 8), [376, 45, 414, 377, 28, 385, 74], ⟨areaIndex (3, 4, 5), true, ((mkRat (451697) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 0 2 3 4), [6, 416, 94, 16, 7, 45, 66], ⟨areaIndex (2, 5, 8), true, ((mkRat (533551) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [90, 58, 16, 419, 11, 55, 81], ⟨areaIndex (0, 7, 9), true, ((mkRat (14009) 100000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [376, 58, 414, 31, 28, 418, 74], ⟨areaIndex (4, 7, 9), true, ((mkRat (94213) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [422, 3, 15], ⟨areaIndex (0, 1, 6), true, ((mkRat (328497) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [420, 3, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (390489) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [426, 66, 13], ⟨areaIndex (0, 3, 5), false, ((mkRat (217537) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [416, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (215387) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [428, 20, 58], ⟨areaIndex (0, 7, 8), true, ((mkRat (32609) 100000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [36, 22, 421], ⟨areaIndex (1, 2, 4), true, ((mkRat (409149) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [44, 26, 422], ⟨areaIndex (1, 3, 5), true, ((mkRat (5058) 15625))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [419, 412, 31], ⟨areaIndex (1, 3, 7), true, ((mkRat (84853) 200000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [31, 425, 57], ⟨areaIndex (1, 6, 7), true, ((mkRat (363307) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [36, 401, 423], ⟨areaIndex (2, 4, 5), true, ((mkRat (181589) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [415, 418, 429], ⟨areaIndex (2, 4, 7), true, ((mkRat (204381) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 419, 429], ⟨areaIndex (3, 4, 7), true, ((mkRat (78441) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [59, 436, 90, 3, 405, 402, 43], ⟨areaIndex (4, 5, 9), true, ((mkRat (105103) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [61, 31, 428, 431, 433, 28, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (64269) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [395, 420, 17, 3, 6, 21, 396], ⟨areaIndex (2, 3, 5), true, ((mkRat (24973) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [395, 420, 17, 3, 18, 438, 57], ⟨areaIndex (5, 6, 7), true, ((mkRat (66021) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 1, 4, true⟩, [63, 439, 13, 89, 2, 435], ⟨areaIndex (1, 4, 5), true, ((mkRat (24839) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [63, 36, 400, 92, 404, 396, 43], ⟨areaIndex (3, 6, 9), true, ((mkRat (74127) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [68, 394, 18, 399, 16, 45, 54], ⟨areaIndex (5, 6, 8), true, ((mkRat (42217) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [68, 394, 18, 399, 17, 410, 55], ⟨areaIndex (5, 6, 9), true, ((mkRat (15713) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [71, 416, 16, 13, 14, 434], ⟨areaIndex (0, 5, 7), true, ((mkRat (67841) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [71, 416, 16, 13, 61, 411, 417], ⟨areaIndex (1, 5, 7), false, ((mkRat (307677) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [73, 36, 421, 22, 23, 440], ⟨areaIndex (2, 6, 7), true, ((mkRat (190539) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [73, 36, 421, 22, 437, 33, 441], ⟨areaIndex (3, 6, 7), true, ((mkRat (188381) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [451, 55, 31, 420, 60, 61], ⟨areaIndex (0, 1, 9), false, ((mkRat (128773) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [451, 55, 31, 420, 21, 444, 33], ⟨areaIndex (2, 3, 9), true, ((mkRat (62963) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [451, 55, 31, 420, 437, 409], ⟨areaIndex (3, 7, 9), true, ((mkRat (25317) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 8, false⟩, [142, 423, 401, 36, 34, 408, 45], ⟨areaIndex (3, 6, 8), true, ((mkRat (1257) 5000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [115, 423, 44, 413, 9, 90], ⟨areaIndex (0, 3, 6), true, ((mkRat (97009) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [81, 448, 457, 44, 9, 13, 433], ⟨areaIndex (0, 4, 6), true, ((mkRat (74037) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 2, 5, true⟩, [81, 448, 457, 44, 444, 427], ⟨areaIndex (2, 5, 6), true, ((mkRat (101359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [81, 56, 48, 410, 424, 446, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (117661) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [83, 55, 429, 442, 459, 15, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (26887) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [447, 458, 462], ⟨areaIndex (0, 3, 9), true, ((mkRat (476707) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [442, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (198103) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [456, 412, 31], ⟨areaIndex (1, 3, 7), true, ((mkRat (424299) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [460, 452, 445], ⟨areaIndex (2, 5, 7), true, ((mkRat (21197) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [43, 48, 443], ⟨areaIndex (3, 4, 8), true, ((mkRat (157269) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [44, 453, 445], ⟨areaIndex (3, 5, 7), true, ((mkRat (413423) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [44, 447, 449], ⟨areaIndex (3, 5, 9), true, ((mkRat (183479) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [435, 417, 23, 28, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (65099) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [43, 1, 424, 463, 66], ⟨areaIndex (1, 3, 9), true, ((mkRat (102371) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [94, 459, 36, 9, 63], ⟨areaIndex (3, 4, 6), true, ((mkRat (92017) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [94, 433, 467, 7, 66], ⟨areaIndex (2, 4, 8), true, ((mkRat (154793) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [94, 464, 43, 7, 66], ⟨areaIndex (2, 4, 9), true, ((mkRat (145699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [426, 16, 45, 13, 432], ⟨areaIndex (4, 5, 8), true, ((mkRat (2449) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [51, 4, 470, 434, 70], ⟨areaIndex (1, 7, 8), true, ((mkRat (121051) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [466, 31, 23, 55, 451], ⟨areaIndex (2, 7, 9), true, ((mkRat (168957) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [468, 31, 465, 55, 451], ⟨areaIndex (3, 7, 9), true, ((mkRat (126607) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 9), [436, 464, 469, 2, 471, 13, 66], ⟨areaIndex (1, 5, 9), true, ((mkRat (199859) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [436, 18, 44, 4, 26, 450, 68], ⟨areaIndex (1, 5, 6), true, ((mkRat (137713) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [426, 18, 44, 14, 472, 450, 68], ⟨areaIndex (4, 5, 6), true, ((mkRat (42213) 250000))⟩⟩,
    ⟨.relation (.six 1 4 2 3 5 8), [444, 28, 45, 435, 79, 77, 146], ⟨areaIndex (1, 3, 4), true, ((mkRat (35677) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [43, 430, 464, 26, 463, 421, 66], ⟨areaIndex (1, 6, 9), true, ((mkRat (88681) 500000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 4 8), [435, 45, 473, 436, 28, 444, 74], ⟨areaIndex (3, 4, 5), true, ((mkRat (225877) 500000))⟩⟩,
    ⟨.relation (.six 5 8 0 2 3 4), [6, 475, 94, 16, 7, 45, 66], ⟨areaIndex (2, 5, 8), true, ((mkRat (533563) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [90, 58, 16, 478, 11, 55, 81], ⟨areaIndex (0, 7, 9), true, ((mkRat (140097) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [435, 58, 473, 31, 28, 477, 74], ⟨areaIndex (4, 7, 9), true, ((mkRat (94231) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [480, 3, 15], ⟨areaIndex (0, 1, 6), true, ((mkRat (164249) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [479, 3, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (97661) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [484, 66, 13], ⟨areaIndex (0, 3, 5), false, ((mkRat (435017) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [475, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (4309) 10000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [486, 20, 58], ⟨areaIndex (0, 7, 8), true, ((mkRat (326097) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [44, 26, 480], ⟨areaIndex (1, 3, 5), true, ((mkRat (323713) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [478, 471, 31], ⟨areaIndex (1, 3, 7), true, ((mkRat (424349) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [31, 483, 57], ⟨areaIndex (1, 6, 7), true, ((mkRat (181681) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [36, 460, 481], ⟨areaIndex (2, 4, 5), true, ((mkRat (363211) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [474, 477, 487], ⟨areaIndex (2, 4, 7), true, ((mkRat (408887) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 478, 487], ⟨areaIndex (3, 4, 7), true, ((mkRat (156919) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [59, 493, 90, 3, 464, 461, 43], ⟨areaIndex (4, 5, 9), true, ((mkRat (3287) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [61, 31, 486, 489, 491, 28, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (16069) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [454, 479, 17, 3, 6, 21, 455], ⟨areaIndex (2, 3, 5), true, ((mkRat (62433) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [454, 479, 17, 3, 18, 495, 57], ⟨areaIndex (5, 6, 7), true, ((mkRat (132051) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 1, 4, true⟩, [63, 496, 13, 89, 2, 435], ⟨areaIndex (1, 4, 5), true, ((mkRat (99361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [63, 36, 459, 92, 463, 455, 43], ⟨areaIndex (3, 6, 9), true, ((mkRat (148263) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [68, 453, 18, 458, 16, 45, 54], ⟨areaIndex (5, 6, 8), true, ((mkRat (211089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [68, 453, 18, 458, 17, 469, 55], ⟨areaIndex (5, 6, 9), true, ((mkRat (12571) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 0, 7, false⟩, [71, 475, 16, 13, 14, 492], ⟨areaIndex (0, 5, 7), true, ((mkRat (135683) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [71, 475, 16, 13, 61, 470, 476], ⟨areaIndex (1, 5, 7), false, ((mkRat (12307) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [73, 36, 421, 22, 23, 497], ⟨areaIndex (2, 6, 7), true, ((mkRat (190561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [73, 36, 421, 22, 494, 33, 498], ⟨areaIndex (3, 6, 7), true, ((mkRat (188409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [508, 55, 31, 479, 60, 61], ⟨areaIndex (0, 1, 9), false, ((mkRat (643863) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [508, 55, 31, 479, 494, 468], ⟨areaIndex (3, 7, 9), true, ((mkRat (25323) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 8, false⟩, [142, 481, 460, 36, 34, 467, 45], ⟨areaIndex (3, 6, 8), true, ((mkRat (251413) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [115, 481, 44, 472, 9, 90], ⟨areaIndex (0, 3, 6), true, ((mkRat (24253) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [81, 505, 513, 44, 9, 13, 491], ⟨areaIndex (0, 4, 6), true, ((mkRat (74041) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 2, 5, true⟩, [81, 505, 513, 44, 501, 485], ⟨areaIndex (2, 5, 6), true, ((mkRat (101361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [81, 56, 48, 469, 482, 503, 28], ⟨areaIndex (1, 4, 9), true, ((mkRat (58831) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [83, 55, 487, 499, 515, 15, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (67219) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [504, 514, 518], ⟨areaIndex (0, 3, 9), true, ((mkRat (19069) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [499, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (24773) 62500))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [512, 471, 31], ⟨areaIndex (1, 3, 7), true, ((mkRat (424357) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [516, 509, 502], ⟨areaIndex (2, 5, 7), true, ((mkRat (423973) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [43, 48, 500], ⟨areaIndex (3, 4, 8), true, ((mkRat (39319) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [44, 510, 502], ⟨areaIndex (3, 5, 7), true, ((mkRat (20673) 50000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [44, 504, 506], ⟨areaIndex (3, 5, 9), true, ((mkRat (366973) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [435, 476, 23, 28, 74], ⟨areaIndex (1, 4, 7), true, ((mkRat (130203) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [43, 1, 482, 519, 66], ⟨areaIndex (1, 3, 9), true, ((mkRat (51187) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [94, 515, 36, 9, 63], ⟨areaIndex (3, 4, 6), true, ((mkRat (92019) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [94, 491, 523, 7, 66], ⟨areaIndex (2, 4, 8), true, ((mkRat (309621) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [94, 520, 43, 7, 66], ⟨areaIndex (2, 4, 9), true, ((mkRat (36433) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [484, 16, 45, 13, 490], ⟨areaIndex (4, 5, 8), true, ((mkRat (15309) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [51, 4, 526, 492, 70], ⟨areaIndex (1, 7, 8), true, ((mkRat (60527) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [522, 31, 23, 55, 508], ⟨areaIndex (2, 7, 9), true, ((mkRat (168963) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [524, 31, 521, 55, 508], ⟨areaIndex (3, 7, 9), true, ((mkRat (63311) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 9), [493, 520, 525, 2, 527, 13, 66], ⟨areaIndex (1, 5, 9), true, ((mkRat (49979) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [484, 18, 44, 14, 528, 507, 68], ⟨areaIndex (4, 5, 6), true, ((mkRat (168859) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [43, 488, 520, 26, 519, 421, 66], ⟨areaIndex (1, 6, 9), true, ((mkRat (177381) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 4 8), [435, 45, 529, 493, 28, 501, 74], ⟨areaIndex (3, 4, 5), true, ((mkRat (451767) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 0 2 3 4), [6, 531, 94, 16, 7, 45, 66], ⟨areaIndex (2, 5, 8), true, ((mkRat (533567) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [90, 58, 16, 534, 11, 55, 81], ⟨areaIndex (0, 7, 9), true, ((mkRat (140099) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [435, 58, 529, 31, 28, 533, 74], ⟨areaIndex (4, 7, 9), true, ((mkRat (18847) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [535, 3, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (390701) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [538, 66, 13], ⟨areaIndex (0, 3, 5), false, ((mkRat (108751) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [531, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (13467) 31250))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [534, 527, 31], ⟨areaIndex (1, 3, 7), true, ((mkRat (42437) 100000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [31, 537, 57], ⟨areaIndex (1, 6, 7), true, ((mkRat (363381) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [530, 533, 541], ⟨areaIndex (2, 4, 7), true, ((mkRat (40893) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [43, 534, 541], ⟨areaIndex (3, 4, 7), true, ((mkRat (313857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [59, 493, 90, 3, 520, 517, 43], ⟨areaIndex (4, 5, 9), true, ((mkRat (210427) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [61, 31, 540, 542, 544, 28, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (32139) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [511, 535, 17, 3, 18, 546, 57], ⟨areaIndex (5, 6, 7), true, ((mkRat (66027) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [63, 36, 515, 92, 519, 455, 43], ⟨areaIndex (3, 6, 9), true, ((mkRat (74133) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [68, 510, 18, 514, 16, 45, 54], ⟨areaIndex (5, 6, 8), true, ((mkRat (21109) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [68, 510, 18, 514, 17, 525, 55], ⟨areaIndex (5, 6, 9), true, ((mkRat (125711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [71, 531, 16, 13, 61, 526, 532], ⟨areaIndex (1, 5, 7), false, ((mkRat (615349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [73, 36, 421, 22, 23, 547], ⟨areaIndex (2, 6, 7), true, ((mkRat (23821) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [73, 36, 421, 22, 545, 33, 548], ⟨areaIndex (3, 6, 7), true, ((mkRat (2944) 15625))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 8, false⟩, [142, 536, 516, 36, 34, 523, 45], ⟨areaIndex (3, 6, 8), true, ((mkRat (31427) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [115, 536, 44, 528, 9, 90], ⟨areaIndex (0, 3, 6), true, ((mkRat (97013) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [81, 553, 558, 44, 9, 13, 544], ⟨areaIndex (0, 4, 6), true, ((mkRat (370211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 2, 5, true⟩, [81, 553, 558, 44, 501, 539], ⟨areaIndex (2, 5, 6), true, ((mkRat (50681) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [552, 559, 518], ⟨areaIndex (0, 3, 9), true, ((mkRat (47673) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [549, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (396427) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [561, 556, 551], ⟨areaIndex (2, 5, 7), true, ((mkRat (26499) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [43, 48, 550], ⟨areaIndex (3, 4, 8), true, ((mkRat (78639) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [44, 552, 554], ⟨areaIndex (3, 5, 9), true, ((mkRat (366977) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [94, 560, 36, 9, 63], ⟨areaIndex (3, 4, 6), true, ((mkRat (4601) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [94, 544, 565, 7, 66], ⟨areaIndex (2, 4, 8), true, ((mkRat (309633) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [538, 16, 45, 13, 543], ⟨areaIndex (4, 5, 8), true, ((mkRat (122477) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [564, 31, 23, 55, 555], ⟨areaIndex (2, 7, 9), true, ((mkRat (33793) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [538, 18, 44, 14, 567, 507, 68], ⟨areaIndex (4, 5, 6), true, ((mkRat (168861) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 1 2 4 8), [435, 45, 568, 493, 28, 501, 74], ⟨areaIndex (3, 4, 5), true, ((mkRat (112943) 250000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [435, 58, 568, 31, 28, 570, 74], ⟨areaIndex (4, 7, 9), true, ((mkRat (94237) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [572, 66, 13], ⟨areaIndex (0, 3, 5), false, ((mkRat (434999) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [569, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (215477) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [59, 493, 90, 3, 563, 517, 43], ⟨areaIndex (4, 5, 9), true, ((mkRat (210449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [63, 36, 560, 92, 562, 455, 43], ⟨areaIndex (3, 6, 9), true, ((mkRat (148267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [68, 557, 18, 559, 16, 45, 54], ⟨areaIndex (5, 6, 8), true, ((mkRat (211091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [68, 557, 18, 559, 17, 566, 55], ⟨areaIndex (5, 6, 9), true, ((mkRat (7857) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 8, false⟩, [142, 571, 561, 36, 34, 565, 45], ⟨areaIndex (3, 6, 8), true, ((mkRat (251417) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [81, 578, 580, 44, 9, 13, 575], ⟨areaIndex (0, 4, 6), true, ((mkRat (185107) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [83, 55, 573, 576, 581, 15, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (134439) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [577, 559, 582], ⟨areaIndex (0, 3, 9), true, ((mkRat (119183) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [576, 13, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (396449) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [44, 577, 579], ⟨areaIndex (3, 5, 9), true, ((mkRat (366979) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [572, 16, 45, 13, 574], ⟨areaIndex (4, 5, 8), true, ((mkRat (122479) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [43, 488, 584, 26, 583, 421, 66], ⟨areaIndex (1, 6, 9), true, ((mkRat (17739) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [586, 13, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (215479) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [31, 587, 57], ⟨areaIndex (1, 6, 7), true, ((mkRat (36339) 100000))⟩⟩]⟩,
   ⟨[⟨.endpoint 6 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 14 (0, 4, 7) false, [((mkRat (-347) 500), []), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 588 (0, 4, 8) false, [((mkRat (-215479) 500000), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 21 (1, 2, 3) true, [((mkRat (-279) 1000), []), (1, [0]), (-1, [0, 1]), (1, [1, 2])]⟩,
    ⟨.endpoint 23 (1, 2, 7) true, [((mkRat (-347) 500), []), (-1, [0, 1]), (1, [0, 8]), (1, [1, 9])]⟩,
    ⟨.endpoint 435 (1, 2, 4) true, [((mkRat (-409149) 1000000), []), (-1, [0, 1]), (1, [0, 3]), (1, [1])]⟩,
    ⟨.endpoint 47 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 51 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.endpoint 28 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 43 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 44 (3, 5, 6) false, [((mkRat (-93) 1000), []), (1, [2, 4]), (-1, [2, 6]), (-1, [4, 7]), (-1, [5]), (1, [5, 6]), (1, [7])]⟩,
    ⟨.endpoint 13 (0, 4, 5) false, [((mkRat (-93) 1000), []), (-1, [3, 5]), (1, [4])]⟩,
    ⟨.endpoint 16 (0, 5, 8) false, [((mkRat (-93) 1000), []), (-1, [4, 11]), (1, [5, 10])]⟩,
    ⟨.endpoint 26 (1, 3, 6) false, [((mkRat (-93) 1000), []), (1, [0]), (-1, [0, 6]), (1, [2, 6]), (-1, [7])]⟩,
    ⟨.endpoint 31 (1, 7, 9) false, [((mkRat (-93) 1000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 36 (2, 4, 6) true, [((mkRat (-93) 1000), []), (1, [1]), (-1, [1, 7]), (1, [3, 7]), (-1, [6])]⟩,
    ⟨.endpoint 581 (0, 4, 6) false, [((mkRat (-185107) 500000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 584 (0, 4, 9) false, [((mkRat (-396449) 1000000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 493 (1, 3, 5) false, [((mkRat (-323713) 1000000), []), (1, [0]), (-1, [0, 4]), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 589 (1, 6, 7) true, [((mkRat (-36339) 100000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 570 (2, 7, 9) true, [((mkRat (-33793) 200000), []), (1, [1, 9]), (-1, [1, 13]), (1, [8, 13]), (-1, [9, 12])]⟩,
    ⟨.endpoint 45 (3, 5, 8) false, [((mkRat (-347) 500), []), (1, [2, 4]), (-1, [2, 10]), (-1, [4, 11]), (-1, [5]), (1, [5, 10]), (1, [11])]⟩,
    ⟨.endpoint 585 (3, 5, 9) false, [((mkRat (-366979) 1000000), []), (1, [2, 4]), (-1, [2, 12]), (-1, [4, 13]), (-1, [5]), (1, [5, 12]), (1, [13])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.relation (.quad (5, 6, 7, 8) [9] false), [((mkRat (-449) 1000), []), (1, [4, 7]), (-1, [4, 11]), (-1, [5, 6]), (1, [5, 10]), (1, [6, 9]), (-1, [7, 8]), (1, [8, 11]), (-1, [9, 10])]⟩,
    ⟨.top .earP, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 9]), (-1, [9, 10])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩],
    [⟨0, 2, true, ((mkRat (26839) 250000))⟩,
    ⟨1, 8, true, ((mkRat (810091) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (76143) 125000))⟩,
    ⟨3, 1, false, ((mkRat (430699) 500000))⟩,
    ⟨4, 9, true, ((mkRat (305133) 500000))⟩,
    ⟨5, 3, true, ((mkRat (104871) 500000))⟩,
    ⟨6, 10, false, ((mkRat (877187) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (860663) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (881003) 1000000))⟩,
    ⟨9, 12, true, ((mkRat (63427) 125000))⟩,
    ⟨10, 7, true, ((mkRat (27677) 100000))⟩,
    ⟨11, 4, true, ((mkRat (29313) 200000))⟩,
    ⟨12, 5, true, ((mkRat (262291) 1000000))⟩,
    ⟨13, 7, false, ((mkRat (510303) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (777683) 1000000))⟩,
    ⟨15, 6, false, ((mkRat (638929) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (53533) 125000))⟩,
    ⟨17, 12, true, ((mkRat (512079) 1000000))⟩,
    ⟨18, 5, false, ((mkRat (56849) 125000))⟩,
    ⟨19, 7, false, ((mkRat (508903) 1000000))⟩,
    ⟨20, 12, false, ((mkRat (201769) 250000))⟩,
    ⟨21, 2, false, ((mkRat (174129) 1000000))⟩,
    ⟨21, 4, false, ((mkRat (100609) 500000))⟩,
    ⟨21, 11, true, ((mkRat (235709) 250000))⟩,
    ⟨22, 13, true, ((mkRat (286191) 500000))⟩,
    ⟨23, 3, false, ((mkRat (392811) 1000000))⟩,
    ⟨24, 7, false, ((mkRat (19791) 40000))⟩,
    ⟨25, 10, false, ((mkRat (175309) 200000))⟩,
    ⟨26, 9, false, ((mkRat (860529) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (26991) 250000))⟩,
    ⟨1, 8, true, ((mkRat (410999) 500000))⟩,
    ⟨2, 10, true, ((mkRat (62871) 100000))⟩,
    ⟨3, 1, false, ((mkRat (425821) 500000))⟩,
    ⟨4, 9, true, ((mkRat (305773) 500000))⟩,
    ⟨5, 3, true, ((mkRat (53511) 250000))⟩,
    ⟨6, 10, false, ((mkRat (876423) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (859597) 1000000))⟩,
    ⟨8, 0, false, ((mkRat (87807) 100000))⟩,
    ⟨9, 12, true, ((mkRat (514179) 1000000))⟩,
    ⟨10, 7, true, ((mkRat (70557) 250000))⟩,
    ⟨11, 4, true, ((mkRat (149141) 1000000))⟩,
    ⟨12, 5, true, ((mkRat (53311) 200000))⟩,
    ⟨13, 7, false, ((mkRat (241799) 500000))⟩,
    ⟨14, 13, false, ((mkRat (193893) 250000))⟩,
    ⟨15, 6, false, ((mkRat (157287) 250000))⟩,
    ⟨16, 6, true, ((mkRat (430623) 1000000))⟩,
    ⟨17, 12, true, ((mkRat (518963) 1000000))⟩,
    ⟨18, 5, false, ((mkRat (449371) 1000000))⟩,
    ⟨20, 12, false, ((mkRat (805783) 1000000))⟩,
    ⟨21, 2, false, ((mkRat (170387) 1000000))⟩,
    ⟨21, 4, false, ((mkRat (40007) 200000))⟩,
    ⟨21, 11, true, ((mkRat (946643) 1000000))⟩,
    ⟨22, 13, true, ((mkRat (143867) 250000))⟩,
    ⟨23, 3, false, ((mkRat (392397) 1000000))⟩,
    ⟨24, 7, false, ((mkRat (118151) 250000))⟩,
    ⟨25, 10, false, ((mkRat (87627) 100000))⟩,
    ⟨26, 9, false, ((mkRat (171913) 200000))⟩,
    ⟨0, 2, true, ((mkRat (273) 2500))⟩,
    ⟨1, 8, true, ((mkRat (824897) 1000000))⟩,
    ⟨2, 10, true, ((mkRat (633581) 1000000))⟩,
    ⟨3, 1, false, ((mkRat (211631) 250000))⟩,
    ⟨4, 9, true, ((mkRat (612839) 1000000))⟩,
    ⟨5, 3, true, ((mkRat (2163) 10000))⟩,
    ⟨6, 10, false, ((mkRat (876061) 1000000))⟩,
    ⟨7, 9, false, ((mkRat (5369) 6250))⟩,
    ⟨8, 0, false, ((mkRat (876533) 1000000))⟩,
    ⟨10, 7, true, ((mkRat (57417) 200000))⟩,
    ⟨11, 4, true, ((mkRat (30131) 200000))⟩,
    ⟨12, 5, true, ((mkRat (268949) 1000000))⟩,
    ⟨14, 13, false, ((mkRat (154891) 200000))⟩,
    ⟨15, 6, false, ((mkRat (623151) 1000000))⟩,
    ⟨16, 6, true, ((mkRat (43231) 100000))⟩,
    ⟨17, 12, true, ((mkRat (260461) 500000))⟩,
    ⟨18, 5, false, ((mkRat (111609) 250000))⟩,
    ⟨20, 12, false, ((mkRat (804989) 1000000))⟩,
    ⟨21, 2, false, ((mkRat (84099) 500000))⟩,
    ⟨21, 4, false, ((mkRat (198699) 1000000))⟩,
    ⟨21, 11, true, ((mkRat (949611) 1000000))⟩,
    ⟨22, 13, true, ((mkRat (577951) 1000000))⟩,
    ⟨23, 3, false, ((mkRat (195777) 500000))⟩,
    ⟨24, 7, false, ((mkRat (234657) 500000))⟩,
    ⟨25, 10, false, ((mkRat (437987) 500000))⟩,
    ⟨26, 9, false, ((mkRat (429511) 500000))⟩],
    [((mkRat (347) 500), (mkRat (876533) 1000000)), ((mkRat (347) 500), (mkRat (211631) 250000)), ((mkRat (273) 2500), (mkRat (84099) 500000)), ((mkRat (2163) 10000), (mkRat (195777) 500000)), ((mkRat (30131) 200000), (mkRat (198699) 1000000)), ((mkRat (268949) 1000000), (mkRat (111609) 250000)), ((mkRat (43231) 100000), (mkRat (623151) 1000000)), ((mkRat (57417) 200000), (mkRat (234657) 500000)), ((mkRat (824897) 1000000), 1), ((mkRat (612839) 1000000), (mkRat (429511) 500000)), ((mkRat (633581) 1000000), (mkRat (437987) 500000)), ((mkRat (949611) 1000000), 1), ((mkRat (260461) 500000), (mkRat (804989) 1000000)), ((mkRat (577951) 1000000), (mkRat (154891) 200000))]⟩⟩

def bittt_node_rmmppppmmmmpppmmmpEnd : WeightedLeaf :=
  ⟨[.box (0, 3, 5) true ((mkRat (-117764112799) 500000000000)),
    .box (0, 3, 6) true ((mkRat (-91136124051) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-221276730089) 500000000000)),
    .box (0, 4, 6) false ((mkRat (-62137056511) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-21768104693) 100000000000)),
    .box (0, 6, 8) true ((mkRat (290265213) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-101924247229) 500000000000)),
    .box (1, 3, 5) false ((mkRat (-164206031) 1250000000)),
    .box (1, 3, 9) true ((mkRat (-7040528487) 100000000000)),
    .box (1, 5, 6) true ((mkRat (-5234157851) 200000000000)),
    .box (1, 5, 7) true ((mkRat (-188088191369) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-195360921889) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (-105902713757) 1000000000000)),
    .box (1, 6, 7) true ((mkRat (-134767249031) 1000000000000)),
    .box (1, 6, 8) true ((mkRat (-31607496497) 125000000000)),
    .box (1, 6, 9) true ((mkRat (-6516916009) 250000000000)),
    .box (1, 8, 9) false ((mkRat (-15669226293) 250000000000)),
    .box (2, 4, 5) true ((mkRat (-705096307) 2500000000)),
    .box (2, 4, 9) false ((mkRat (6265163353) 100000000000)),
    .box (2, 5, 6) false ((mkRat (-1060798821) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (-42343048349) 125000000000)),
    .box (2, 5, 8) false ((mkRat (-443370061227) 1000000000000)),
    .box (2, 5, 9) false ((mkRat (-208991458243) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (-20249398889) 250000000000)),
    .box (2, 6, 8) false ((mkRat (-38923507173) 1000000000000)),
    .box (2, 6, 9) false ((mkRat (40280678093) 1000000000000)),
    .box (2, 7, 9) true ((mkRat (19689940711) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-224234326901) 500000000000)),
    .box (3, 5, 8) false ((mkRat (-524195328591) 1000000000000)),
    .box (3, 5, 9) false ((mkRat (-195037784089) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-184140084033) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (-4125650707) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-133535698321) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-115110948527) 1000000000000)),
    .box (4, 6, 7) true ((mkRat (-140303737181) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (5818299161) 200000000000)),
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .capacity ⟨(2, 5, 7), [6], 9, ((5, 7, 9), true)⟩ false ((mkRat (333141995827) 500000000000))], ⟨[(.floor (0, 1, 2) false, ((mkRat (120409) 250000))),
    (.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.floor (0, 1, 4) false, ((mkRat (750561) 5000000))),
    (.floor (0, 1, 5) false, ((mkRat (10455457) 100000000))),
    (.floor (0, 1, 6) false, ((mkRat (15001157) 50000000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.floor (0, 1, 9) false, ((mkRat (90379967) 250000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 4) true [5, 6], ((mkRat (347) 500))),
    (.floor (0, 2, 8) true, ((mkRat (329515017) 500000000))),
    (.floor (0, 3, 4) true, ((mkRat (233535350077) 250000000000))),
    (.floor (0, 3, 7) true, ((mkRat (444641) 1000000))),
    (.floor (0, 3, 8) true, ((mkRat (200568481287) 250000000000))),
    (.floor (0, 3, 9) true, ((mkRat (221276730089) 500000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 7) true [6, 9], ((mkRat (347) 500))),
    (.floor (1, 3, 4) true, ((mkRat (553359721) 2000000000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.floor (1, 3, 8) true, ((mkRat (104373119527) 200000000000))),
    (.floor (1, 4, 6) false, ((mkRat (14145748847) 100000000000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 5, 9) true, ((mkRat (105902713757) 1000000000000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (2, 3, 8) true, ((mkRat (8799316671) 62500000000))),
    (.floor (2, 3, 9) true, ((mkRat (23309307419) 250000000000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 7) false [9], ((mkRat (279) 1000))),
    (.floor (2, 5, 7) false, ((mkRat (42343048349) 125000000000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (224234326901) 500000000000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 5, 9) false [6], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.floor (4, 5, 6) true, ((mkRat (62453251457) 500000000000))),
    (.floor (4, 5, 9) true, ((mkRat (115110948527) 1000000000000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (5, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (876533) 1000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (171605001141) 500000000000))),
    (.cap (0, 1, 5) false .box, ((mkRat (174166230567) 1000000000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (876533) 1000000))),
    (.cap (0, 1, 8) false .box, ((mkRat (383910059071) 500000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (17797955469) 125000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (211631) 250000))),
    (.cap (0, 2, 7) true .box, ((mkRat (90897842441) 125000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (211631) 250000))),
    (.cap (0, 3, 4) true .box, ((mkRat (24409501) 25000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (214992237) 500000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (1922358119) 2500000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (2327032387) 2500000000))),
    (.cap (0, 4, 5) false .box, ((mkRat (1405253313) 10000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (8674429243) 10000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (6705731407) 10000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (38494851) 100000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (26538741) 50000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (432190183) 500000000))),
    (.cap (1, 2, 8) true .box, ((mkRat (17446757937) 20000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (334362987) 625000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (374911) 500000))),
    (.cap (1, 4, 5) false .box, ((mkRat (262434714969) 1000000000000))),
    (.cap (1, 5, 7) true .box, ((mkRat (120989176059) 200000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (1931740923) 5000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (158081177481) 500000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (329837) 500000))),
    (.cap (3, 4, 7) false .box, ((mkRat (2938177507) 5000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (368391748263) 500000000000))),
    (.cap (4, 5, 7) true .box, ((mkRat (119667970509) 200000000000)))], #[⟨.relation (.fan (0, 4, 6) 5), [48, 14, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (155453) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [49, 14, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (30111) 100000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [36, 22, 28], ⟨areaIndex (1, 2, 4), true, ((mkRat (327457) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [75, 36, 22], ⟨areaIndex (1, 4, 6), false, ((mkRat (13791) 40000))⟩⟩,
    ⟨.relation (.fan (1, 5, 7) 9), [32, 31, 54], ⟨areaIndex (1, 5, 7), true, ((mkRat (145951) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 5, 8⟩), [8, 17, 9, 14, 73], ⟨areaIndex (0, 2, 5), true, ((mkRat (2932) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [10, 17, 12, 14, 73], ⟨areaIndex (0, 3, 5), true, ((mkRat (120409) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 4, 6⟩), [36, 0, 22, 8, 75], ⟨areaIndex (0, 2, 6), true, ((mkRat (205989) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [37, 22, 36, 23, 75], ⟨areaIndex (2, 6, 7), true, ((mkRat (42621) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 2, 4⟩), [21, 10, 78, 63, 58], ⟨areaIndex (2, 3, 4), true, ((mkRat (105217) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [41, 1, 24, 11, 67], ⟨areaIndex (1, 3, 7), true, ((mkRat (324309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 5, 7, 8⟩), [46, 94, 44, 11, 70], ⟨areaIndex (3, 5, 7), true, ((mkRat (177789) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [50, 2, 29, 15, 73], ⟨areaIndex (1, 4, 7), true, ((mkRat (117067) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [97, 88, 36, 10, 64], ⟨areaIndex (3, 4, 6), true, ((mkRat (22489) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [40, 17, 44, 14, 68], ⟨areaIndex (4, 5, 8), true, ((mkRat (2471) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 9⟩), [40, 18, 45, 14, 68], ⟨areaIndex (4, 5, 9), true, ((mkRat (157341) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 7, 8⟩), [99, 17, 94, 53, 86], ⟨areaIndex (0, 5, 7), true, ((mkRat (136073) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [38, 32, 23, 54, 81], ⟨areaIndex (2, 7, 9), true, ((mkRat (79383) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [99, 32, 98, 54, 81], ⟨areaIndex (3, 7, 9), true, ((mkRat (2613) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 5⟩), [34, 17, 44, 9, 70], ⟨areaIndex (2, 5, 8), true, ((mkRat (505429) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 5, 7⟩), [34, 53, 107, 46, 86], ⟨areaIndex (2, 7, 8), true, ((mkRat (11711) 100000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 4 6), [36, 1, 22, 10, 91, 63, 75], ⟨areaIndex (0, 3, 6), true, ((mkRat (192787) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [90, 19, 36, 5, 22, 15, 65], ⟨areaIndex (1, 4, 6), true, ((mkRat (219391) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [90, 19, 36, 5, 22, 15, 91], ⟨areaIndex (0, 2, 7), true, ((mkRat (462729) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [25, 19, 43, 5, 26, 104, 69], ⟨areaIndex (1, 5, 6), true, ((mkRat (134137) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [40, 19, 43, 15, 101, 104, 69], ⟨areaIndex (4, 5, 6), true, ((mkRat (170013) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [42, 4, 89, 26, 13, 110, 67], ⟨areaIndex (1, 6, 9), true, ((mkRat (78349) 500000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 5 8), [94, 108, 44, 111, 17, 33, 70], ⟨areaIndex (2, 5, 7), true, ((mkRat (192297) 500000))⟩⟩,
    ⟨.relation (.six 3 4 1 5 7 9), [92, 42, 54, 24, 32, 40, 85], ⟨areaIndex (1, 5, 9), true, ((mkRat (160959) 1000000))⟩⟩,
    ⟨.relation (.six 3 9 0 2 4 6), [36, 13, 88, 35, 95, 42, 64], ⟨areaIndex (3, 6, 9), true, ((mkRat (105493) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 3 7), [21, 51, 33, 30, 23, 42, 79], ⟨areaIndex (2, 4, 9), true, ((mkRat (26443) 200000))⟩⟩,
    ⟨.relation (.six 5 6 0 2 3 4), [7, 113, 97, 16, 8, 43, 67], ⟨areaIndex (2, 5, 6), true, ((mkRat (5117) 50000))⟩⟩,
    ⟨.relation (.six 5 8 0 2 3 4), [7, 102, 97, 17, 8, 44, 67], ⟨areaIndex (2, 5, 8), true, ((mkRat (536867) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [94, 57, 17, 106, 12, 54, 86], ⟨areaIndex (0, 7, 9), true, ((mkRat (18107) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [112, 3, 16], ⟨areaIndex (0, 1, 6), true, ((mkRat (331691) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 7, 9)), [32, 61, 121], ⟨areaIndex (0, 1, 9), false, ((mkRat (638677) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [67, 94, 14], ⟨areaIndex (3, 4, 5), false, ((mkRat (642563) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [113, 14, 16], ⟨areaIndex (0, 4, 6), true, ((mkRat (356013) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [102, 14, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (4331) 10000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [103, 14, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (343341) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [121, 20, 57], ⟨areaIndex (0, 7, 8), true, ((mkRat (41357) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 7)), [33, 74, 23], ⟨areaIndex (1, 3, 7), true, ((mkRat (402051) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [36, 22, 110], ⟨areaIndex (1, 2, 4), true, ((mkRat (405391) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [43, 26, 112], ⟨areaIndex (1, 3, 5), true, ((mkRat (320137) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [32, 114, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (171349) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [36, 119, 113], ⟨areaIndex (2, 4, 5), true, ((mkRat (365353) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [118, 105, 51], ⟨areaIndex (2, 4, 7), true, ((mkRat (383981) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 9)), [119, 39, 52], ⟨areaIndex (2, 5, 9), true, ((mkRat (14417) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 8)), [124, 44, 102], ⟨areaIndex (3, 4, 8), true, ((mkRat (298537) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [42, 106, 51], ⟨areaIndex (3, 4, 7), true, ((mkRat (7263) 25000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 9)), [43, 117, 52], ⟨areaIndex (3, 5, 9), true, ((mkRat (291493) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (7, 8, 4, 1, 5) true)) ⟨areaIndex (5, 7, 8), areaIndex (1, 5, 7), areaIndex (1, 7, 8), (mkRat (1023) 1000)⟩, [53, 81], ⟨areaIndex (1, 7, 8), true, ((mkRat (57007) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [58, 131, 94, 3, 127, 30, 42], ⟨areaIndex (4, 5, 9), true, ((mkRat (11527) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 2, 3, false⟩, [61, 32, 121, 6, 7, 21, 33], ⟨areaIndex (2, 3, 9), true, ((mkRat (61869) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [61, 32, 121, 6, 126, 29, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (32271) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [123, 116, 18, 3, 7, 21, 141], ⟨areaIndex (2, 3, 5), true, ((mkRat (31279) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 6, 7, false⟩, [123, 116, 18, 3, 19, 132, 56], ⟨areaIndex (5, 6, 7), true, ((mkRat (129359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 1, 4, true⟩, [64, 133, 14, 93, 2, 130], ⟨areaIndex (1, 4, 5), true, ((mkRat (109323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 4, false⟩, [64, 36, 125, 95, 10, 97], ⟨areaIndex (3, 4, 6), true, ((mkRat (1529) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 7, false⟩, [64, 36, 125, 95, 11, 33, 137], ⟨areaIndex (3, 6, 7), true, ((mkRat (35939) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [64, 36, 125, 95, 13, 141, 42], ⟨areaIndex (3, 6, 9), true, ((mkRat (144329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 7), 6, 5, 9, true⟩, [65, 96, 19, 95, 18, 135, 54], ⟨areaIndex (5, 6, 9), true, ((mkRat (58991) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 2, 4, true⟩, [67, 40, 14, 94, 64, 97], ⟨areaIndex (2, 4, 5), false, ((mkRat (26853) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [69, 147, 19, 109, 17, 44, 53], ⟨areaIndex (5, 6, 8), true, ((mkRat (212321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [73, 102, 17, 14, 61, 100, 139], ⟨areaIndex (1, 5, 7), false, ((mkRat (601357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 2, 8, true⟩, [73, 102, 17, 14, 66, 84], ⟨areaIndex (2, 5, 8), false, ((mkRat (703209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 7, false⟩, [75, 36, 110, 22, 5, 65, 15], ⟨areaIndex (0, 6, 7), false, ((mkRat (229157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [75, 36, 110, 22, 23, 134], ⟨areaIndex (2, 6, 7), true, ((mkRat (188879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 3, 7, false⟩, [75, 36, 110, 22, 129, 33, 137], ⟨areaIndex (3, 6, 7), true, ((mkRat (181759) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [152, 54, 32, 116, 60, 61], ⟨areaIndex (0, 1, 9), false, ((mkRat (158089) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 1, 5, true⟩, [152, 54, 32, 116, 152], ⟨areaIndex (1, 5, 9), false, ((mkRat (415357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [152, 54, 32, 116, 21, 143, 33], ⟨areaIndex (2, 3, 9), true, ((mkRat (126731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 7, false⟩, [152, 54, 32, 116, 23, 115], ⟨areaIndex (2, 7, 9), true, ((mkRat (41701) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 8, false⟩, [150, 113, 119, 36, 34, 136, 44], ⟨areaIndex (3, 6, 8), true, ((mkRat (53329) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [124, 113, 43, 146, 10, 94], ⟨areaIndex (0, 3, 6), true, ((mkRat (20683) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [124, 113, 43, 146, 46, 50, 53], ⟨areaIndex (6, 7, 8), true, ((mkRat (37081) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [86, 151, 161, 43, 10, 14, 126], ⟨areaIndex (0, 4, 6), true, ((mkRat (378323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 2, 5, true⟩, [86, 151, 161, 43, 143, 120], ⟨areaIndex (2, 5, 6), true, ((mkRat (5191) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [86, 55, 47, 138, 24, 145, 29], ⟨areaIndex (1, 4, 9), true, ((mkRat (23649) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [87, 54, 51, 140, 164, 16, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (137347) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(1, 4, 7, 3, 2), false, ((mkRat (13) 40), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.floor (1, 4, 7) false), ((mkRat (105635187199) 1000000000000))⟩, ⟨.seed (.cost (3, 4, 7) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 2, 4) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 4) true .box), ((mkRat (334362987) 625000000))⟩, ⟨.seed (.cost (1, 2, 3) true [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (2, 3, 4) true .box), ((mkRat (1931740923) 5000000000))⟩⟩) ⟨areaIndex (1, 2, 4), areaIndex (1, 2, 3), areaIndex (1, 3, 4), (mkRat (1338649) 1000000)⟩, [130, 74], ⟨areaIndex (1, 3, 4), true, ((mkRat (144407) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [148, 162, 167], ⟨areaIndex (0, 3, 9), true, ((mkRat (244253) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [140, 14, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (5788) 15625))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [118, 160, 51], ⟨areaIndex (2, 4, 7), true, ((mkRat (392019) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [165, 155, 144], ⟨areaIndex (2, 5, 7), true, ((mkRat (211029) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [146, 43, 113], ⟨areaIndex (3, 4, 5), true, ((mkRat (227069) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 142], ⟨areaIndex (3, 4, 8), true, ((mkRat (78771) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [43, 156, 144], ⟨areaIndex (3, 5, 7), true, ((mkRat (202059) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [43, 148, 149], ⟨areaIndex (3, 5, 9), true, ((mkRat (355311) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [130, 139, 23, 29, 77], ⟨areaIndex (1, 4, 7), true, ((mkRat (126971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [171, 22, 36, 23, 75], ⟨areaIndex (2, 6, 7), true, ((mkRat (190287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [42, 1, 168, 169, 67], ⟨areaIndex (1, 3, 9), true, ((mkRat (210603) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 2, 3⟩), [130, 10, 82, 59, 64], ⟨areaIndex (1, 3, 4), true, ((mkRat (290711) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [97, 164, 36, 10, 64], ⟨areaIndex (3, 4, 6), true, ((mkRat (196671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [97, 126, 174, 8, 67], ⟨areaIndex (2, 4, 8), true, ((mkRat (317301) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [97, 170, 42, 8, 67], ⟨areaIndex (2, 4, 9), true, ((mkRat (7297) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [173, 17, 44, 14, 68], ⟨areaIndex (4, 5, 8), true, ((mkRat (248327) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 7, 8⟩), [175, 17, 94, 53, 86], ⟨areaIndex (0, 5, 7), true, ((mkRat (711) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [50, 5, 177, 128, 72], ⟨areaIndex (1, 7, 8), true, ((mkRat (122833) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [172, 32, 23, 54, 152], ⟨areaIndex (2, 7, 9), true, ((mkRat (86299) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [176, 32, 179, 54, 158], ⟨areaIndex (3, 7, 9), true, ((mkRat (12671) 100000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [131, 126, 44, 2, 27, 14, 67], ⟨areaIndex (1, 5, 8), true, ((mkRat (298411) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 9), [131, 170, 176, 2, 179, 14, 67], ⟨areaIndex (1, 5, 9), true, ((mkRat (12259) 62500))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [130, 19, 36, 5, 22, 15, 65], ⟨areaIndex (1, 4, 6), true, ((mkRat (114679) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [131, 19, 43, 5, 26, 185, 69], ⟨areaIndex (1, 5, 6), true, ((mkRat (139853) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [173, 19, 43, 15, 181, 185, 69], ⟨areaIndex (4, 5, 6), true, ((mkRat (175231) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 9), [14, 179, 18, 180, 170, 131, 58], ⟨areaIndex (4, 5, 9), true, ((mkRat (94241) 500000))⟩⟩,
    ⟨.relation (.six 1 4 2 3 5 8), [143, 29, 44, 130, 83, 80, 153], ⟨areaIndex (1, 3, 4), true, ((mkRat (149319) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [42, 122, 170, 26, 169, 191, 67], ⟨areaIndex (1, 6, 9), true, ((mkRat (18163) 100000))⟩⟩,
    ⟨.relation (.six 2 4 3 5 6 7), [43, 171, 144, 97, 175, 36, 150], ⟨areaIndex (3, 6, 7), true, ((mkRat (188549) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 2 4 6), [8, 43, 36, 94, 164, 143, 124], ⟨areaIndex (0, 2, 6), true, ((mkRat (208963) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 0 2 3 4), [7, 184, 97, 17, 8, 44, 67], ⟨areaIndex (2, 5, 8), true, ((mkRat (67123) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [94, 57, 17, 188, 12, 54, 86], ⟨areaIndex (0, 7, 9), true, ((mkRat (147657) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [130, 57, 182, 32, 29, 187, 77], ⟨areaIndex (4, 7, 9), true, ((mkRat (47723) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [192, 3, 16], ⟨areaIndex (0, 1, 6), true, ((mkRat (337407) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [190, 3, 18], ⟨areaIndex (0, 1, 9), true, ((mkRat (196849) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [197, 162, 19], ⟨areaIndex (0, 3, 7), true, ((mkRat (488379) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [184, 14, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (434327) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [194, 14, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (187241) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [200, 20, 57], ⟨areaIndex (0, 7, 8), true, ((mkRat (333657) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [36, 22, 191], ⟨areaIndex (1, 2, 4), true, ((mkRat (207679) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [43, 26, 192], ⟨areaIndex (1, 3, 5), true, ((mkRat (325853) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [32, 196, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (36763) 100000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [36, 165, 193], ⟨areaIndex (2, 4, 5), true, ((mkRat (372051) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [183, 187, 201], ⟨areaIndex (2, 4, 7), true, ((mkRat (12937) 31250))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [165, 178, 144], ⟨areaIndex (2, 5, 7), true, ((mkRat (211733) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [181, 43, 193], ⟨areaIndex (3, 4, 5), true, ((mkRat (232451) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [42, 188, 201], ⟨areaIndex (3, 4, 7), true, ((mkRat (78789) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [58, 209, 94, 3, 206, 166, 42], ⟨areaIndex (4, 5, 9), true, ((mkRat (204577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [61, 32, 200, 203, 205, 29, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (64607) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 6, 7, false⟩, [62, 189, 17, 3, 19, 210, 163], ⟨areaIndex (5, 6, 7), true, ((mkRat (133797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [157, 190, 18, 3, 7, 21, 159], ⟨areaIndex (2, 3, 5), true, ((mkRat (125931) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 1, 4, true⟩, [64, 211, 14, 93, 2, 208], ⟨areaIndex (1, 4, 5), true, ((mkRat (55803) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 7, false⟩, [64, 36, 164, 198, 204, 33, 215], ⟨areaIndex (3, 6, 7), true, ((mkRat (7651) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [64, 36, 164, 198, 169, 159, 42], ⟨areaIndex (3, 6, 9), true, ((mkRat (6061) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [67, 214, 14, 94, 67], ⟨areaIndex (0, 3, 5), false, ((mkRat (418479) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [69, 221, 19, 162, 17, 44, 53], ⟨areaIndex (5, 6, 8), true, ((mkRat (107859) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [69, 221, 19, 162, 18, 176, 54], ⟨areaIndex (5, 6, 9), true, ((mkRat (4989) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [73, 184, 17, 14, 61, 177, 186], ⟨areaIndex (1, 5, 7), false, ((mkRat (598761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [75, 36, 191, 22, 23, 212], ⟨areaIndex (2, 6, 7), true, ((mkRat (24267) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [226, 54, 32, 190, 60, 61], ⟨areaIndex (0, 1, 9), false, ((mkRat (315649) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 1, 5, true⟩, [226, 54, 32, 190, 226], ⟨areaIndex (1, 5, 9), false, ((mkRat (412761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [226, 54, 32, 190, 21, 219, 33], ⟨areaIndex (2, 3, 9), true, ((mkRat (31751) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 7, false⟩, [226, 54, 32, 190, 23, 213], ⟨areaIndex (2, 7, 9), true, ((mkRat (34713) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 8, false⟩, [150, 193, 165, 36, 34, 174, 44], ⟨areaIndex (3, 6, 8), true, ((mkRat (270279) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [124, 193, 43, 181, 10, 94], ⟨areaIndex (0, 3, 6), true, ((mkRat (52227) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [124, 193, 43, 181, 46, 50, 53], ⟨areaIndex (6, 7, 8), true, ((mkRat (149929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [86, 224, 232, 43, 10, 14, 205], ⟨areaIndex (0, 4, 6), true, ((mkRat (95589) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 2, 5, true⟩, [86, 224, 232, 43, 219, 199], ⟨areaIndex (2, 5, 6), true, ((mkRat (2093) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [86, 55, 47, 176, 195, 220, 29], ⟨areaIndex (1, 4, 9), true, ((mkRat (24261) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [87, 54, 201, 216, 235, 16, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (68987) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [222, 233, 238], ⟨areaIndex (0, 3, 9), true, ((mkRat (498407) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [216, 14, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (390577) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [183, 231, 201], ⟨areaIndex (2, 4, 7), true, ((mkRat (414951) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [236, 227, 218], ⟨areaIndex (2, 5, 7), true, ((mkRat (432583) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 217], ⟨areaIndex (3, 4, 8), true, ((mkRat (157607) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [43, 221, 218], ⟨areaIndex (3, 5, 7), true, ((mkRat (52259) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [43, 222, 225], ⟨areaIndex (3, 5, 9), true, ((mkRat (1477) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [208, 186, 23, 29, 77], ⟨areaIndex (1, 4, 7), true, ((mkRat (132473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [241, 22, 36, 23, 75], ⟨areaIndex (2, 6, 7), true, ((mkRat (38861) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 5, 9⟩), [42, 209, 245, 195, 124], ⟨areaIndex (1, 3, 9), true, ((mkRat (109387) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [97, 235, 36, 10, 64], ⟨areaIndex (3, 4, 6), true, ((mkRat (98837) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [97, 205, 243, 8, 67], ⟨areaIndex (2, 4, 8), true, ((mkRat (158829) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [97, 240, 42, 8, 67], ⟨areaIndex (2, 4, 9), true, ((mkRat (75141) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [214, 17, 44, 14, 223], ⟨areaIndex (4, 5, 8), true, ((mkRat (128773) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 7, 8⟩), [244, 17, 94, 53, 86], ⟨areaIndex (0, 5, 7), true, ((mkRat (71981) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [50, 5, 246, 207, 72], ⟨areaIndex (1, 7, 8), true, ((mkRat (125359) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [242, 32, 23, 54, 226], ⟨areaIndex (2, 7, 9), true, ((mkRat (174981) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 5, 7⟩), [245, 32, 248, 54, 229], ⟨areaIndex (3, 7, 9), true, ((mkRat (16561) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [209, 205, 44, 2, 27, 14, 67], ⟨areaIndex (1, 5, 8), true, ((mkRat (75339) 250000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 9), [209, 240, 245, 2, 248, 14, 67], ⟨areaIndex (1, 5, 9), true, ((mkRat (207957) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [208, 19, 36, 5, 22, 15, 65], ⟨areaIndex (1, 4, 6), true, ((mkRat (28829) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [209, 19, 43, 5, 26, 253, 69], ⟨areaIndex (1, 5, 6), true, ((mkRat (140757) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [214, 19, 43, 15, 249, 253, 69], ⟨areaIndex (4, 5, 6), true, ((mkRat (44293) 250000))⟩⟩,
    ⟨.relation (.six 1 4 2 3 5 8), [219, 29, 44, 208, 83, 80, 153], ⟨areaIndex (1, 3, 4), true, ((mkRat (154291) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [42, 202, 240, 26, 239, 259, 67], ⟨areaIndex (1, 6, 9), true, ((mkRat (187069) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 3 5 6 7), [43, 241, 218, 97, 244, 36, 150], ⟨areaIndex (3, 6, 7), true, ((mkRat (7867) 40000))⟩⟩,
    ⟨.relation (.six 3 5 0 2 4 6), [8, 43, 36, 94, 235, 219, 124], ⟨areaIndex (0, 2, 6), true, ((mkRat (210233) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 0 2 3 4), [7, 252, 97, 17, 8, 44, 67], ⟨areaIndex (2, 5, 8), true, ((mkRat (268931) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [94, 57, 17, 256, 12, 54, 86], ⟨areaIndex (0, 7, 9), true, ((mkRat (74193) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [208, 57, 250, 32, 29, 255, 77], ⟨areaIndex (4, 7, 9), true, ((mkRat (96801) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [260, 3, 16], ⟨areaIndex (0, 1, 6), true, ((mkRat (338311) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [258, 3, 18], ⟨areaIndex (0, 1, 9), true, ((mkRat (405511) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [252, 14, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (221773) 500000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [267, 20, 57], ⟨areaIndex (0, 7, 8), true, ((mkRat (167193) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [36, 22, 259], ⟨areaIndex (1, 2, 4), true, ((mkRat (52079) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [43, 26, 260], ⟨areaIndex (1, 3, 5), true, ((mkRat (326757) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [256, 248, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (222131) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [32, 263, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (373069) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [36, 236, 261], ⟨areaIndex (2, 4, 5), true, ((mkRat (187411) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [251, 255, 268], ⟨areaIndex (2, 4, 7), true, ((mkRat (26379) 62500))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [236, 247, 218], ⟨areaIndex (2, 5, 7), true, ((mkRat (27047) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [249, 43, 261], ⟨areaIndex (3, 4, 5), true, ((mkRat (233923) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [43, 264, 218], ⟨areaIndex (3, 5, 7), true, ((mkRat (26467) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [58, 274, 94, 3, 240, 237, 42], ⟨areaIndex (4, 5, 9), true, ((mkRat (52927) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [61, 32, 267, 270, 271, 29, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (8137) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 6, 7, false⟩, [62, 257, 17, 3, 19, 276, 234], ⟨areaIndex (5, 6, 7), true, ((mkRat (67337) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [228, 258, 18, 3, 7, 21, 230], ⟨areaIndex (2, 3, 5), true, ((mkRat (7877) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 1, 4, true⟩, [64, 277, 14, 93, 2, 273], ⟨areaIndex (1, 4, 5), true, ((mkRat (112237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [64, 36, 235, 265, 239, 230, 42], ⟨areaIndex (3, 6, 9), true, ((mkRat (152897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [67, 280, 14, 94, 67], ⟨areaIndex (0, 3, 5), false, ((mkRat (83107) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [69, 264, 19, 233, 17, 44, 53], ⟨areaIndex (5, 6, 8), true, ((mkRat (10811) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [69, 264, 19, 233, 18, 245, 54], ⟨areaIndex (5, 6, 9), true, ((mkRat (126411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [73, 252, 17, 14, 61, 246, 254], ⟨areaIndex (1, 5, 7), false, ((mkRat (597647) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [75, 36, 259, 22, 23, 278], ⟨areaIndex (2, 6, 7), true, ((mkRat (195551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [291, 54, 32, 258, 60, 61], ⟨areaIndex (0, 1, 9), false, ((mkRat (630841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [291, 54, 32, 258, 21, 285, 33], ⟨areaIndex (2, 3, 9), true, ((mkRat (127083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 7, false⟩, [291, 54, 32, 258, 23, 279], ⟨areaIndex (2, 7, 9), true, ((mkRat (87667) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [291, 54, 32, 258, 275, 281], ⟨areaIndex (3, 7, 9), true, ((mkRat (33757) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 8, false⟩, [150, 261, 236, 36, 34, 243, 44], ⟨areaIndex (3, 6, 8), true, ((mkRat (270573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [124, 261, 43, 249, 10, 94], ⟨areaIndex (0, 3, 6), true, ((mkRat (52321) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [124, 261, 43, 249, 46, 50, 53], ⟨areaIndex (6, 7, 8), true, ((mkRat (150219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [86, 289, 297, 43, 10, 14, 271], ⟨areaIndex (0, 4, 6), true, ((mkRat (96023) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 2, 5, true⟩, [86, 289, 297, 43, 285, 266], ⟨areaIndex (2, 5, 6), true, ((mkRat (104877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [86, 55, 47, 245, 262, 286, 29], ⟨areaIndex (1, 4, 9), true, ((mkRat (122639) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [87, 54, 268, 282, 300, 16, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (34561) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [287, 298, 303], ⟨areaIndex (0, 3, 9), true, ((mkRat (20017) 40000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [282, 14, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (99427) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [296, 248, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (223401) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [251, 295, 268], ⟨areaIndex (2, 4, 7), true, ((mkRat (422417) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [301, 292, 284], ⟨areaIndex (2, 5, 7), true, ((mkRat (217551) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 283], ⟨areaIndex (3, 4, 8), true, ((mkRat (9881) 31250))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [43, 264, 284], ⟨areaIndex (3, 5, 7), true, ((mkRat (424349) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [43, 287, 290], ⟨areaIndex (3, 5, 9), true, ((mkRat (93077) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [273, 254, 23, 29, 77], ⟨areaIndex (1, 4, 7), true, ((mkRat (133859) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [307, 22, 36, 23, 75], ⟨areaIndex (2, 6, 7), true, ((mkRat (195613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 5, 9⟩), [42, 274, 311, 262, 124], ⟨areaIndex (1, 3, 9), true, ((mkRat (28261) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [97, 300, 36, 10, 64], ⟨areaIndex (3, 4, 6), true, ((mkRat (39621) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [97, 271, 309, 8, 67], ⟨areaIndex (2, 4, 8), true, ((mkRat (16017) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [97, 305, 42, 8, 67], ⟨areaIndex (2, 4, 9), true, ((mkRat (151819) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [280, 17, 44, 14, 288], ⟨areaIndex (4, 5, 8), true, ((mkRat (26003) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 7, 8⟩), [310, 17, 94, 53, 86], ⟨areaIndex (0, 5, 7), true, ((mkRat (72377) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [50, 5, 312, 272, 72], ⟨areaIndex (1, 7, 8), true, ((mkRat (25201) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [308, 32, 23, 54, 291], ⟨areaIndex (2, 7, 9), true, ((mkRat (175699) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [310, 32, 306, 54, 291], ⟨areaIndex (3, 7, 9), true, ((mkRat (3389) 25000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [274, 271, 44, 2, 27, 14, 67], ⟨areaIndex (1, 5, 8), true, ((mkRat (304843) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 9), [274, 305, 311, 2, 314, 14, 67], ⟨areaIndex (1, 5, 9), true, ((mkRat (6621) 31250))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [273, 19, 36, 5, 22, 15, 65], ⟨areaIndex (1, 4, 6), true, ((mkRat (46159) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [274, 19, 43, 5, 26, 319, 69], ⟨areaIndex (1, 5, 6), true, ((mkRat (70481) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [280, 19, 43, 15, 315, 319, 69], ⟨areaIndex (4, 5, 6), true, ((mkRat (177813) 1000000))⟩⟩,
    ⟨.relation (.six 1 4 2 3 5 8), [285, 29, 44, 273, 83, 80, 153], ⟨areaIndex (1, 3, 4), true, ((mkRat (309853) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [42, 269, 305, 26, 304, 325, 67], ⟨areaIndex (1, 6, 9), true, ((mkRat (37679) 200000))⟩⟩,
    ⟨.relation (.six 2 4 3 5 6 7), [43, 307, 284, 97, 310, 36, 150], ⟨areaIndex (3, 6, 7), true, ((mkRat (99699) 500000))⟩⟩,
    ⟨.relation (.six 3 5 0 2 4 6), [8, 43, 36, 94, 300, 285, 124], ⟨areaIndex (0, 2, 6), true, ((mkRat (105317) 500000))⟩⟩,
    ⟨.relation (.six 5 8 0 2 3 4), [7, 318, 97, 17, 8, 44, 67], ⟨areaIndex (2, 5, 8), true, ((mkRat (538099) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [94, 57, 17, 322, 12, 54, 86], ⟨areaIndex (0, 7, 9), true, ((mkRat (74387) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [273, 57, 316, 32, 29, 321, 77], ⟨areaIndex (4, 7, 9), true, ((mkRat (97299) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [326, 3, 16], ⟨areaIndex (0, 1, 6), true, ((mkRat (84629) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [324, 3, 18], ⟨areaIndex (0, 1, 9), true, ((mkRat (204713) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [318, 14, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (44603) 100000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [333, 20, 57], ⟨areaIndex (0, 7, 8), true, ((mkRat (167387) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [36, 22, 325], ⟨areaIndex (1, 2, 4), true, ((mkRat (83359) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [43, 26, 326], ⟨areaIndex (1, 3, 5), true, ((mkRat (163481) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [322, 314, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (56831) 125000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [32, 329, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (74879) 200000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [36, 301, 327], ⟨areaIndex (2, 4, 5), true, ((mkRat (37569) 100000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [317, 321, 334], ⟨areaIndex (2, 4, 7), true, ((mkRat (424817) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [301, 313, 284], ⟨areaIndex (2, 5, 7), true, ((mkRat (108791) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [315, 43, 327], ⟨areaIndex (3, 4, 5), true, ((mkRat (234459) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [43, 330, 284], ⟨areaIndex (3, 5, 7), true, ((mkRat (6673) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [58, 340, 94, 3, 305, 302, 42], ⟨areaIndex (4, 5, 9), true, ((mkRat (53701) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [61, 32, 333, 336, 337, 29, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (16307) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 6, 7, false⟩, [62, 323, 17, 3, 19, 342, 299], ⟨areaIndex (5, 6, 7), true, ((mkRat (67437) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [293, 324, 18, 3, 7, 21, 294], ⟨areaIndex (2, 3, 5), true, ((mkRat (126069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 1, 4, true⟩, [64, 343, 14, 93, 2, 339], ⟨areaIndex (1, 4, 5), true, ((mkRat (112409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [64, 36, 300, 331, 304, 294, 42], ⟨areaIndex (3, 6, 9), true, ((mkRat (19153) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [67, 346, 14, 94, 67], ⟨areaIndex (0, 3, 5), false, ((mkRat (414463) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [69, 330, 19, 298, 17, 44, 53], ⟨areaIndex (5, 6, 8), true, ((mkRat (216311) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [69, 330, 19, 298, 18, 311, 54], ⟨areaIndex (5, 6, 9), true, ((mkRat (6339) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [73, 318, 17, 14, 61, 312, 320], ⟨areaIndex (1, 5, 7), false, ((mkRat (298683) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [75, 36, 325, 22, 23, 344], ⟨areaIndex (2, 6, 7), true, ((mkRat (98017) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [357, 54, 32, 324, 60, 61], ⟨areaIndex (0, 1, 9), false, ((mkRat (25229) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [357, 54, 32, 324, 21, 351, 33], ⟨areaIndex (2, 3, 9), true, ((mkRat (25421) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 7, false⟩, [357, 54, 32, 324, 23, 345], ⟨areaIndex (2, 7, 9), true, ((mkRat (10987) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [357, 54, 32, 324, 341, 347], ⟨areaIndex (3, 7, 9), true, ((mkRat (137269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 8, false⟩, [150, 327, 301, 36, 34, 309, 44], ⟨areaIndex (3, 6, 8), true, ((mkRat (135419) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [124, 327, 43, 315, 10, 94], ⟨areaIndex (0, 3, 6), true, ((mkRat (104723) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [124, 327, 43, 315, 46, 50, 53], ⟨areaIndex (6, 7, 8), true, ((mkRat (18793) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [86, 355, 363, 43, 10, 14, 337], ⟨areaIndex (0, 4, 6), true, ((mkRat (38451) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 2, 5, true⟩, [86, 355, 363, 43, 351, 332], ⟨areaIndex (2, 5, 6), true, ((mkRat (104933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [86, 55, 47, 311, 328, 352, 29], ⟨areaIndex (1, 4, 9), true, ((mkRat (61411) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [87, 54, 334, 348, 366, 16, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (138309) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [353, 364, 369], ⟨areaIndex (0, 3, 9), true, ((mkRat (500979) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [348, 14, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (100201) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [362, 314, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (456357) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [317, 361, 334], ⟨areaIndex (2, 4, 7), true, ((mkRat (42491) 100000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [367, 358, 350], ⟨areaIndex (2, 5, 7), true, ((mkRat (435841) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 349], ⟨areaIndex (3, 4, 8), true, ((mkRat (39557) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [43, 330, 350], ⟨areaIndex (3, 5, 7), true, ((mkRat (53409) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [43, 353, 356], ⟨areaIndex (3, 5, 9), true, ((mkRat (93251) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [339, 320, 23, 29, 77], ⟨areaIndex (1, 4, 7), true, ((mkRat (134191) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [373, 22, 36, 23, 75], ⟨areaIndex (2, 6, 7), true, ((mkRat (3921) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 5, 9⟩), [42, 340, 377, 328, 124], ⟨areaIndex (1, 3, 9), true, ((mkRat (227189) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [97, 366, 36, 10, 64], ⟨areaIndex (3, 4, 6), true, ((mkRat (198209) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [97, 337, 375, 8, 67], ⟨areaIndex (2, 4, 8), true, ((mkRat (321063) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [97, 371, 42, 8, 67], ⟨areaIndex (2, 4, 9), true, ((mkRat (76243) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [346, 17, 44, 14, 354], ⟨areaIndex (4, 5, 8), true, ((mkRat (260943) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 7, 8⟩), [376, 17, 94, 53, 86], ⟨areaIndex (0, 5, 7), true, ((mkRat (145123) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [50, 5, 378, 338, 72], ⟨areaIndex (1, 7, 8), true, ((mkRat (126193) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [374, 32, 23, 54, 357], ⟨areaIndex (2, 7, 9), true, ((mkRat (175897) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [376, 32, 372, 54, 357], ⟨areaIndex (3, 7, 9), true, ((mkRat (68783) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [340, 337, 44, 2, 27, 14, 67], ⟨areaIndex (1, 5, 8), true, ((mkRat (38221) 125000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 9), [340, 371, 377, 2, 380, 14, 67], ⟨areaIndex (1, 5, 9), true, ((mkRat (53301) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [339, 19, 36, 5, 22, 15, 65], ⟨areaIndex (1, 4, 6), true, ((mkRat (7213) 31250))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [340, 19, 43, 5, 26, 385, 69], ⟨areaIndex (1, 5, 6), true, ((mkRat (17629) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [346, 19, 43, 15, 381, 385, 69], ⟨areaIndex (4, 5, 6), true, ((mkRat (178057) 1000000))⟩⟩,
    ⟨.relation (.six 1 4 2 3 5 8), [351, 29, 44, 339, 83, 80, 153], ⟨areaIndex (1, 3, 4), true, ((mkRat (310019) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [42, 335, 371, 26, 370, 391, 67], ⟨areaIndex (1, 6, 9), true, ((mkRat (188851) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 3 5 6 7), [43, 373, 350, 97, 376, 36, 150], ⟨areaIndex (3, 6, 7), true, ((mkRat (40083) 200000))⟩⟩,
    ⟨.relation (.six 3 5 0 2 4 6), [8, 43, 36, 94, 366, 351, 124], ⟨areaIndex (0, 2, 6), true, ((mkRat (105369) 500000))⟩⟩,
    ⟨.relation (.six 5 8 0 2 3 4), [7, 384, 97, 17, 8, 44, 67], ⟨areaIndex (2, 5, 8), true, ((mkRat (107637) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [94, 57, 17, 388, 12, 54, 86], ⟨areaIndex (0, 7, 9), true, ((mkRat (149027) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [339, 57, 382, 32, 29, 387, 77], ⟨areaIndex (4, 7, 9), true, ((mkRat (19483) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [392, 3, 16], ⟨areaIndex (0, 1, 6), true, ((mkRat (169293) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [390, 3, 18], ⟨areaIndex (0, 1, 9), true, ((mkRat (205379) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [384, 14, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (446943) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [399, 20, 57], ⟨areaIndex (0, 7, 8), true, ((mkRat (335027) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [36, 22, 391], ⟨areaIndex (1, 2, 4), true, ((mkRat (26051) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [43, 26, 392], ⟨areaIndex (1, 3, 5), true, ((mkRat (40879) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [388, 380, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (91551) 200000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [32, 395, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (374851) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [36, 367, 393], ⟨areaIndex (2, 4, 5), true, ((mkRat (37599) 100000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [383, 387, 400], ⟨areaIndex (2, 4, 7), true, ((mkRat (212899) 500000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [367, 379, 350], ⟨areaIndex (2, 5, 7), true, ((mkRat (435857) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [381, 43, 393], ⟨areaIndex (3, 4, 5), true, ((mkRat (234633) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [43, 396, 350], ⟨areaIndex (3, 5, 7), true, ((mkRat (428289) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [58, 406, 94, 3, 371, 368, 42], ⟨areaIndex (4, 5, 9), true, ((mkRat (108017) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [61, 32, 399, 402, 403, 29, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (130553) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 6, 7, false⟩, [62, 389, 17, 3, 19, 408, 365], ⟨areaIndex (5, 6, 7), true, ((mkRat (67473) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [359, 390, 18, 3, 7, 21, 360], ⟨areaIndex (2, 3, 5), true, ((mkRat (126079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 1, 4, true⟩, [64, 409, 14, 93, 2, 405], ⟨areaIndex (1, 4, 5), true, ((mkRat (22493) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [64, 36, 366, 397, 370, 360, 42], ⟨areaIndex (3, 6, 9), true, ((mkRat (4791) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [67, 412, 14, 94, 67], ⟨areaIndex (0, 3, 5), false, ((mkRat (82823) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [69, 396, 19, 364, 17, 44, 53], ⟨areaIndex (5, 6, 8), true, ((mkRat (216351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [69, 396, 19, 364, 18, 377, 54], ⟨areaIndex (5, 6, 9), true, ((mkRat (25373) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [73, 384, 17, 14, 61, 378, 386], ⟨areaIndex (1, 5, 7), false, ((mkRat (597293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [75, 36, 391, 22, 23, 410], ⟨areaIndex (2, 6, 7), true, ((mkRat (98103) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [423, 54, 32, 390, 60, 61], ⟨areaIndex (0, 1, 9), false, ((mkRat (126139) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [423, 54, 32, 390, 21, 417, 33], ⟨areaIndex (2, 3, 9), true, ((mkRat (127111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 7, false⟩, [423, 54, 32, 390, 23, 411], ⟨areaIndex (2, 7, 9), true, ((mkRat (175921) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [423, 54, 32, 390, 407, 413], ⟨areaIndex (3, 7, 9), true, ((mkRat (137959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 8, false⟩, [150, 393, 367, 36, 34, 375, 44], ⟨areaIndex (3, 6, 8), true, ((mkRat (67727) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [124, 393, 43, 381, 10, 94], ⟨areaIndex (0, 3, 6), true, ((mkRat (41897) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [124, 393, 43, 381, 46, 50, 53], ⟨areaIndex (6, 7, 8), true, ((mkRat (75187) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [86, 421, 429, 43, 10, 14, 403], ⟨areaIndex (0, 4, 6), true, ((mkRat (384671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 2, 5, true⟩, [86, 421, 429, 43, 417, 398], ⟨areaIndex (2, 5, 6), true, ((mkRat (52477) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [86, 55, 47, 377, 394, 418, 29], ⟨areaIndex (1, 4, 9), true, ((mkRat (2457) 20000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [87, 54, 400, 414, 432, 16, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (69167) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [419, 430, 435], ⟨areaIndex (0, 3, 9), true, ((mkRat (501131) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [414, 14, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (201017) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [428, 380, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (114537) 250000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [383, 427, 400], ⟨areaIndex (2, 4, 7), true, ((mkRat (212911) 500000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [433, 424, 416], ⟨areaIndex (2, 5, 7), true, ((mkRat (218053) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 415], ⟨areaIndex (3, 4, 8), true, ((mkRat (316553) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [43, 396, 416], ⟨areaIndex (3, 5, 7), true, ((mkRat (428361) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [43, 419, 422], ⟨areaIndex (3, 5, 9), true, ((mkRat (373177) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [405, 386, 23, 29, 77], ⟨areaIndex (1, 4, 7), true, ((mkRat (33571) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [439, 22, 36, 23, 75], ⟨areaIndex (2, 6, 7), true, ((mkRat (19621) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 5, 9⟩), [42, 406, 443, 394, 124], ⟨areaIndex (1, 3, 9), true, ((mkRat (227379) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [97, 432, 36, 10, 64], ⟨areaIndex (3, 4, 6), true, ((mkRat (198249) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [97, 403, 441, 8, 67], ⟨areaIndex (2, 4, 8), true, ((mkRat (321329) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [97, 437, 42, 8, 67], ⟨areaIndex (2, 4, 9), true, ((mkRat (152751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [412, 17, 44, 14, 420], ⟨areaIndex (4, 5, 8), true, ((mkRat (6531) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 7, 8⟩), [442, 17, 94, 53, 86], ⟨areaIndex (0, 5, 7), true, ((mkRat (7263) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [50, 5, 444, 404, 72], ⟨areaIndex (1, 7, 8), true, ((mkRat (31567) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [440, 32, 23, 54, 423], ⟨areaIndex (2, 7, 9), true, ((mkRat (4399) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [442, 32, 438, 54, 423], ⟨areaIndex (3, 7, 9), true, ((mkRat (138031) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [406, 403, 44, 2, 27, 14, 67], ⟨areaIndex (1, 5, 8), true, ((mkRat (153053) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 9), [406, 437, 443, 2, 446, 14, 67], ⟨areaIndex (1, 5, 9), true, ((mkRat (213689) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 4 6), [405, 19, 36, 5, 22, 15, 65], ⟨areaIndex (1, 4, 6), true, ((mkRat (230819) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [406, 19, 43, 5, 26, 451, 69], ⟨areaIndex (1, 5, 6), true, ((mkRat (141057) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [412, 19, 43, 15, 447, 451, 69], ⟨areaIndex (4, 5, 6), true, ((mkRat (89071) 500000))⟩⟩,
    ⟨.relation (.six 1 4 2 3 5 8), [417, 29, 44, 405, 83, 80, 153], ⟨areaIndex (1, 3, 4), true, ((mkRat (310041) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [42, 401, 437, 26, 436, 457, 67], ⟨areaIndex (1, 6, 9), true, ((mkRat (47253) 250000))⟩⟩,
    ⟨.relation (.six 2 4 3 5 6 7), [43, 439, 416, 97, 442, 36, 150], ⟨areaIndex (3, 6, 7), true, ((mkRat (200789) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 2 4 6), [8, 43, 36, 94, 432, 417, 124], ⟨areaIndex (0, 2, 6), true, ((mkRat (26347) 125000))⟩⟩,
    ⟨.relation (.six 5 8 0 2 3 4), [7, 450, 97, 17, 8, 44, 67], ⟨areaIndex (2, 5, 8), true, ((mkRat (269107) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [94, 57, 17, 454, 12, 54, 86], ⟨areaIndex (0, 7, 9), true, ((mkRat (74543) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [405, 57, 448, 32, 29, 453, 77], ⟨areaIndex (4, 7, 9), true, ((mkRat (24363) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [458, 3, 16], ⟨areaIndex (0, 1, 6), true, ((mkRat (338611) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [456, 3, 18], ⟨areaIndex (0, 1, 9), true, ((mkRat (411243) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [450, 14, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (11181) 25000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [465, 20, 57], ⟨areaIndex (0, 7, 8), true, ((mkRat (167543) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [36, 22, 457], ⟨areaIndex (1, 2, 4), true, ((mkRat (416819) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [43, 26, 458], ⟨areaIndex (1, 3, 5), true, ((mkRat (327057) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [454, 446, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (45841) 100000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [32, 461, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (93753) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [36, 433, 459], ⟨areaIndex (2, 4, 5), true, ((mkRat (11753) 31250))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [449, 453, 466], ⟨areaIndex (2, 4, 7), true, ((mkRat (426163) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [433, 445, 416], ⟨areaIndex (2, 5, 7), true, ((mkRat (43611) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [447, 43, 459], ⟨areaIndex (3, 4, 5), true, ((mkRat (469391) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [43, 462, 416], ⟨areaIndex (3, 5, 7), true, ((mkRat (85747) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [58, 472, 94, 3, 437, 434, 42], ⟨areaIndex (4, 5, 9), true, ((mkRat (216509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [61, 32, 465, 468, 469, 29, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (16323) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 6, 7, false⟩, [62, 455, 17, 3, 19, 474, 431], ⟨areaIndex (5, 6, 7), true, ((mkRat (13497) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [425, 456, 18, 3, 7, 21, 426], ⟨areaIndex (2, 3, 5), true, ((mkRat (126081) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 1, 4, true⟩, [64, 475, 14, 93, 2, 471], ⟨areaIndex (1, 4, 5), true, ((mkRat (28121) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [64, 36, 432, 463, 436, 426, 42], ⟨areaIndex (3, 6, 9), true, ((mkRat (76669) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [67, 478, 14, 94, 67], ⟨areaIndex (0, 3, 5), false, ((mkRat (41399) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [69, 462, 19, 430, 17, 44, 53], ⟨areaIndex (5, 6, 8), true, ((mkRat (5409) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [69, 462, 19, 430, 18, 443, 54], ⟨areaIndex (5, 6, 9), true, ((mkRat (63443) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [73, 450, 17, 14, 61, 444, 452], ⟨areaIndex (1, 5, 7), false, ((mkRat (59727) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 3, false⟩, [75, 36, 457, 22, 74, 460], ⟨areaIndex (1, 3, 6), false, ((mkRat (195727) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [75, 36, 457, 22, 23, 476], ⟨areaIndex (2, 6, 7), true, ((mkRat (196269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 0, 1, false⟩, [489, 54, 32, 456, 60, 61], ⟨areaIndex (0, 1, 9), false, ((mkRat (126137) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [489, 54, 32, 456, 21, 483, 33], ⟨areaIndex (2, 3, 9), true, ((mkRat (15889) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 7, false⟩, [489, 54, 32, 456, 23, 477], ⟨areaIndex (2, 7, 9), true, ((mkRat (175967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [489, 54, 32, 456, 473, 479], ⟨areaIndex (3, 7, 9), true, ((mkRat (27627) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 8, false⟩, [150, 459, 433, 36, 34, 441, 44], ⟨areaIndex (3, 6, 8), true, ((mkRat (135467) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [124, 459, 43, 447, 10, 94], ⟨areaIndex (0, 3, 6), true, ((mkRat (419) 2000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [124, 459, 43, 447, 46, 50, 53], ⟨areaIndex (6, 7, 8), true, ((mkRat (75193) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [86, 487, 496, 43, 10, 14, 469], ⟨areaIndex (0, 4, 6), true, ((mkRat (192359) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 2, 5, true⟩, [86, 487, 496, 43, 483, 464], ⟨areaIndex (2, 5, 6), true, ((mkRat (104959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [86, 55, 47, 443, 460, 484, 29], ⟨areaIndex (1, 4, 9), true, ((mkRat (24571) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [87, 54, 466, 480, 499, 16, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (138341) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [485, 497, 502], ⟨areaIndex (0, 3, 9), true, ((mkRat (501179) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [480, 14, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (402509) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [495, 446, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (229257) 500000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [449, 494, 466], ⟨areaIndex (2, 4, 7), true, ((mkRat (42617) 100000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [500, 491, 482], ⟨areaIndex (2, 5, 7), true, ((mkRat (218099) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 481], ⟨areaIndex (3, 4, 8), true, ((mkRat (39573) 125000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [43, 462, 482], ⟨areaIndex (3, 5, 7), true, ((mkRat (428759) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [43, 485, 488], ⟨areaIndex (3, 5, 9), true, ((mkRat (46653) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [471, 452, 23, 29, 77], ⟨areaIndex (1, 4, 7), true, ((mkRat (1679) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 7⟩), [506, 22, 36, 23, 75], ⟨areaIndex (2, 6, 7), true, ((mkRat (196271) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 5, 9⟩), [42, 472, 510, 460, 124], ⟨areaIndex (1, 3, 9), true, ((mkRat (227419) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [97, 499, 36, 10, 64], ⟨areaIndex (3, 4, 6), true, ((mkRat (198261) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [97, 469, 508, 8, 67], ⟨areaIndex (2, 4, 8), true, ((mkRat (64283) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [97, 504, 42, 8, 67], ⟨areaIndex (2, 4, 9), true, ((mkRat (152853) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [478, 17, 44, 14, 486], ⟨areaIndex (4, 5, 8), true, ((mkRat (261347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 7, 8⟩), [509, 17, 94, 53, 86], ⟨areaIndex (0, 5, 7), true, ((mkRat (145311) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [50, 5, 511, 470, 72], ⟨areaIndex (1, 7, 8), true, ((mkRat (126291) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [507, 32, 23, 54, 489], ⟨areaIndex (2, 7, 9), true, ((mkRat (175981) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [509, 32, 505, 54, 489], ⟨areaIndex (3, 7, 9), true, ((mkRat (27631) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [472, 469, 44, 2, 27, 14, 67], ⟨areaIndex (1, 5, 8), true, ((mkRat (306217) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 9), [472, 504, 510, 2, 513, 14, 67], ⟨areaIndex (1, 5, 9), true, ((mkRat (21387) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [472, 19, 43, 5, 26, 518, 69], ⟨areaIndex (1, 5, 6), true, ((mkRat (70533) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [478, 19, 43, 15, 514, 518, 69], ⟨areaIndex (4, 5, 6), true, ((mkRat (44543) 250000))⟩⟩,
    ⟨.relation (.six 1 4 2 3 5 8), [483, 29, 44, 471, 83, 80, 153], ⟨areaIndex (1, 3, 4), true, ((mkRat (77511) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [42, 467, 504, 26, 503, 457, 67], ⟨areaIndex (1, 6, 9), true, ((mkRat (189071) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 3 5 6 7), [43, 506, 482, 97, 509, 36, 150], ⟨areaIndex (3, 6, 7), true, ((mkRat (6279) 31250))⟩⟩,
    ⟨.relation (.six 3 5 0 2 4 6), [8, 43, 36, 94, 499, 483, 124], ⟨areaIndex (0, 2, 6), true, ((mkRat (105393) 500000))⟩⟩,
    ⟨.relation (.six 5 8 0 2 3 4), [7, 517, 97, 17, 8, 44, 67], ⟨areaIndex (2, 5, 8), true, ((mkRat (33639) 62500))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [94, 57, 17, 521, 12, 54, 86], ⟨areaIndex (0, 7, 9), true, ((mkRat (74551) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [471, 57, 515, 32, 29, 520, 77], ⟨areaIndex (4, 7, 9), true, ((mkRat (12183) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [524, 3, 16], ⟨areaIndex (0, 1, 6), true, ((mkRat (16931) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [523, 3, 18], ⟨areaIndex (0, 1, 9), true, ((mkRat (12857) 31250))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [517, 14, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (447347) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [531, 20, 57], ⟨areaIndex (0, 7, 8), true, ((mkRat (167551) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [43, 26, 524], ⟨areaIndex (1, 3, 5), true, ((mkRat (163533) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [521, 513, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (229287) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [32, 527, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (375071) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 5, 6)), [36, 500, 525], ⟨areaIndex (2, 4, 5), true, ((mkRat (376131) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [516, 520, 532], ⟨areaIndex (2, 4, 7), true, ((mkRat (213149) 500000))⟩⟩,
    ⟨.relation (.affine (2, 5, 6, 7)), [500, 512, 482], ⟨areaIndex (2, 5, 7), true, ((mkRat (2181) 5000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [514, 43, 525], ⟨areaIndex (3, 4, 5), true, ((mkRat (469433) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [43, 528, 482], ⟨areaIndex (3, 5, 7), true, ((mkRat (214449) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [58, 537, 94, 3, 504, 501, 42], ⟨areaIndex (4, 5, 9), true, ((mkRat (216691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [61, 32, 531, 534, 535, 29, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (32649) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 6, 7, false⟩, [62, 522, 17, 3, 19, 539, 498], ⟨areaIndex (5, 6, 7), true, ((mkRat (134979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 5, 2, 3, false⟩, [492, 523, 18, 3, 7, 21, 493], ⟨areaIndex (2, 3, 5), true, ((mkRat (63041) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 1, 4, true⟩, [64, 540, 14, 93, 2, 471], ⟨areaIndex (1, 4, 5), true, ((mkRat (11249) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [64, 36, 499, 529, 503, 493, 42], ⟨areaIndex (3, 6, 9), true, ((mkRat (30669) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [67, 543, 14, 94, 67], ⟨areaIndex (0, 3, 5), false, ((mkRat (103487) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [69, 528, 19, 497, 17, 44, 53], ⟨areaIndex (5, 6, 8), true, ((mkRat (54091) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 9, true⟩, [69, 528, 19, 497, 18, 510, 54], ⟨areaIndex (5, 6, 9), true, ((mkRat (126891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [73, 517, 17, 14, 61, 511, 519], ⟨areaIndex (1, 5, 7), false, ((mkRat (298631) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [75, 36, 457, 22, 23, 541], ⟨areaIndex (2, 6, 7), true, ((mkRat (196293) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 3, false⟩, [554, 54, 32, 523, 21, 548, 33], ⟨areaIndex (2, 3, 9), true, ((mkRat (127113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 2, 7, false⟩, [554, 54, 32, 523, 23, 542], ⟨areaIndex (2, 7, 9), true, ((mkRat (10999) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 9, 3, 7, false⟩, [554, 54, 32, 523, 538, 544], ⟨areaIndex (3, 7, 9), true, ((mkRat (34547) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 8, false⟩, [150, 525, 500, 36, 34, 508, 44], ⟨areaIndex (3, 6, 8), true, ((mkRat (270941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [124, 525, 43, 514, 10, 94], ⟨areaIndex (0, 3, 6), true, ((mkRat (6547) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [124, 525, 43, 514, 46, 50, 53], ⟨areaIndex (6, 7, 8), true, ((mkRat (150389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [86, 552, 559, 43, 10, 14, 535], ⟨areaIndex (0, 4, 6), true, ((mkRat (12023) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 2, 5, true⟩, [86, 552, 559, 43, 548, 530], ⟨areaIndex (2, 5, 6), true, ((mkRat (52481) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [86, 55, 47, 510, 526, 549, 29], ⟨areaIndex (1, 4, 9), true, ((mkRat (15357) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [87, 54, 532, 545, 562, 16, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (17293) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [550, 560, 565], ⟨areaIndex (0, 3, 9), true, ((mkRat (501193) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [545, 14, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (402691) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [558, 513, 32], ⟨areaIndex (1, 3, 7), true, ((mkRat (458607) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 7) 9), [516, 557, 532], ⟨areaIndex (2, 4, 7), true, ((mkRat (426301) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [563, 555, 547], ⟨areaIndex (2, 5, 7), true, ((mkRat (218117) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 546], ⟨areaIndex (3, 4, 8), true, ((mkRat (79149) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [43, 528, 547], ⟨areaIndex (3, 5, 7), true, ((mkRat (428907) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 9) 6), [43, 550, 553], ⟨areaIndex (3, 5, 9), true, ((mkRat (93309) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [471, 519, 23, 29, 77], ⟨areaIndex (1, 4, 7), true, ((mkRat (134331) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 5, 9⟩), [42, 537, 573, 526, 124], ⟨areaIndex (1, 3, 9), true, ((mkRat (227427) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [97, 562, 36, 10, 64], ⟨areaIndex (3, 4, 6), true, ((mkRat (39653) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [97, 535, 571, 8, 67], ⟨areaIndex (2, 4, 8), true, ((mkRat (321447) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [97, 567, 42, 8, 67], ⟨areaIndex (2, 4, 9), true, ((mkRat (152893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [543, 17, 44, 14, 551], ⟨areaIndex (4, 5, 8), true, ((mkRat (261383) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 7, 8⟩), [572, 17, 94, 53, 86], ⟨areaIndex (0, 5, 7), true, ((mkRat (145329) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [50, 5, 574, 536, 72], ⟨areaIndex (1, 7, 8), true, ((mkRat (63149) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [570, 32, 23, 54, 554], ⟨areaIndex (2, 7, 9), true, ((mkRat (175989) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 5, 9⟩), [572, 32, 568, 54, 554], ⟨areaIndex (3, 7, 9), true, ((mkRat (27639) 200000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [537, 535, 44, 2, 27, 14, 67], ⟨areaIndex (1, 5, 8), true, ((mkRat (306257) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 9), [537, 567, 573, 2, 575, 14, 67], ⟨areaIndex (1, 5, 9), true, ((mkRat (213937) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [537, 19, 43, 5, 26, 580, 69], ⟨areaIndex (1, 5, 6), true, ((mkRat (141069) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [543, 19, 43, 15, 576, 580, 69], ⟨areaIndex (4, 5, 6), true, ((mkRat (178183) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [42, 533, 567, 26, 566, 457, 67], ⟨areaIndex (1, 6, 9), true, ((mkRat (189093) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 3 5 6 7), [43, 569, 547, 97, 572, 36, 150], ⟨areaIndex (3, 6, 7), true, ((mkRat (10049) 50000))⟩⟩,
    ⟨.relation (.six 3 5 0 2 4 6), [8, 43, 36, 94, 562, 548, 124], ⟨areaIndex (0, 2, 6), true, ((mkRat (21079) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 5 8), [94, 57, 17, 583, 12, 54, 86], ⟨areaIndex (0, 7, 9), true, ((mkRat (149107) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [471, 57, 577, 32, 29, 582, 77], ⟨areaIndex (4, 7, 9), true, ((mkRat (24367) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [586, 3, 16], ⟨areaIndex (0, 1, 6), true, ((mkRat (338623) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [585, 3, 18], ⟨areaIndex (0, 1, 9), true, ((mkRat (411491) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [579, 14, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (447383) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [591, 20, 57], ⟨areaIndex (0, 7, 8), true, ((mkRat (335107) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [43, 26, 586], ⟨areaIndex (1, 3, 5), true, ((mkRat (327069) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [32, 588, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (375093) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [578, 582, 592], ⟨areaIndex (2, 4, 7), true, ((mkRat (8527) 20000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [576, 43, 587], ⟨areaIndex (3, 4, 5), true, ((mkRat (58681) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [58, 597, 94, 3, 567, 564, 42], ⟨areaIndex (4, 5, 9), true, ((mkRat (5419) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 9, 4, 8, true⟩, [61, 32, 591, 594, 595, 29, 50], ⟨areaIndex (4, 8, 9), true, ((mkRat (130599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 6, 7, false⟩, [62, 584, 17, 3, 19, 598, 561], ⟨areaIndex (5, 6, 7), true, ((mkRat (67491) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [64, 36, 562, 590, 566, 556, 42], ⟨areaIndex (3, 6, 9), true, ((mkRat (38337) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [67, 600, 14, 94, 67], ⟨areaIndex (0, 3, 5), false, ((mkRat (413933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 6, 5, 8, true⟩, [69, 589, 19, 560, 17, 44, 53], ⟨areaIndex (5, 6, 8), true, ((mkRat (43273) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [73, 579, 17, 14, 61, 574, 581], ⟨areaIndex (1, 5, 7), false, ((mkRat (29863) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [75, 36, 457, 22, 23, 599], ⟨areaIndex (2, 6, 7), true, ((mkRat (98151) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 4, 5), 6, 3, 8, false⟩, [150, 587, 563, 36, 34, 571, 44], ⟨areaIndex (3, 6, 8), true, ((mkRat (54189) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [124, 587, 43, 576, 10, 94], ⟨areaIndex (0, 3, 6), true, ((mkRat (104753) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 7, 8, false⟩, [124, 587, 43, 576, 46, 50, 53], ⟨areaIndex (6, 7, 8), true, ((mkRat (15039) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [86, 606, 609, 43, 10, 14, 595], ⟨areaIndex (0, 4, 6), true, ((mkRat (192371) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 7), 9, 0, 6, false⟩, [87, 54, 592, 601, 612, 16, 19], ⟨areaIndex (0, 6, 9), true, ((mkRat (27669) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [604, 610, 613], ⟨areaIndex (0, 3, 9), true, ((mkRat (501199) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [601, 14, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (10069) 25000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [563, 608, 603], ⟨areaIndex (2, 5, 7), true, ((mkRat (218123) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [42, 47, 602], ⟨areaIndex (3, 4, 8), true, ((mkRat (316599) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [43, 589, 603], ⟨areaIndex (3, 5, 7), true, ((mkRat (214481) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [471, 581, 23, 29, 77], ⟨areaIndex (1, 4, 7), true, ((mkRat (67167) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [97, 612, 36, 10, 64], ⟨areaIndex (3, 4, 6), true, ((mkRat (198267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 8⟩), [97, 595, 617, 8, 67], ⟨areaIndex (2, 4, 8), true, ((mkRat (321457) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [97, 615, 42, 8, 67], ⟨areaIndex (2, 4, 9), true, ((mkRat (38227) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [600, 17, 44, 14, 605], ⟨areaIndex (4, 5, 8), true, ((mkRat (65349) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 7, 8⟩), [618, 17, 94, 53, 86], ⟨areaIndex (0, 5, 7), true, ((mkRat (18167) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 8⟩), [50, 5, 619, 596, 72], ⟨areaIndex (1, 7, 8), true, ((mkRat (1263) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [616, 32, 23, 54, 607], ⟨areaIndex (2, 7, 9), true, ((mkRat (175991) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [597, 595, 44, 2, 27, 14, 67], ⟨areaIndex (1, 5, 8), true, ((mkRat (30627) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [597, 19, 43, 5, 26, 624, 69], ⟨areaIndex (1, 5, 6), true, ((mkRat (141071) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [600, 19, 43, 15, 620, 624, 69], ⟨areaIndex (4, 5, 6), true, ((mkRat (178187) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [42, 593, 615, 26, 614, 457, 67], ⟨areaIndex (1, 6, 9), true, ((mkRat (189101) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 2 4 6), [8, 43, 36, 94, 612, 548, 124], ⟨areaIndex (0, 2, 6), true, ((mkRat (210791) 1000000))⟩⟩,
    ⟨.relation (.six 5 8 0 2 3 4), [7, 623, 97, 17, 8, 44, 67], ⟨areaIndex (2, 5, 8), true, ((mkRat (538229) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [471, 57, 621, 32, 29, 626, 77], ⟨areaIndex (4, 7, 9), true, ((mkRat (9747) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [628, 3, 16], ⟨areaIndex (0, 1, 6), true, ((mkRat (2709) 8000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [623, 14, 17], ⟨areaIndex (0, 4, 8), true, ((mkRat (111849) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [43, 26, 628], ⟨areaIndex (1, 3, 5), true, ((mkRat (327071) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [32, 630, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (375101) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [622, 626, 633], ⟨areaIndex (2, 4, 7), true, ((mkRat (426369) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [620, 43, 629], ⟨areaIndex (3, 4, 5), true, ((mkRat (234727) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [58, 636, 94, 3, 615, 564, 42], ⟨areaIndex (4, 5, 9), true, ((mkRat (108393) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 5, 6, 7, false⟩, [62, 627, 17, 3, 19, 637, 611], ⟨areaIndex (5, 6, 7), true, ((mkRat (134983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [64, 36, 612, 631, 614, 556, 42], ⟨areaIndex (3, 6, 9), true, ((mkRat (153349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 8, true⟩, [67, 639, 14, 94, 12, 73], ⟨areaIndex (0, 5, 8), false, ((mkRat (103933) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 1, 7, false⟩, [73, 623, 17, 14, 61, 619, 625], ⟨areaIndex (1, 5, 7), false, ((mkRat (597259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [75, 36, 457, 22, 23, 638], ⟨areaIndex (2, 6, 7), true, ((mkRat (98153) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [86, 606, 609, 43, 10, 14, 635], ⟨areaIndex (0, 4, 6), true, ((mkRat (48093) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 2, 5, true⟩, [86, 606, 609, 43, 548, 632], ⟨areaIndex (2, 5, 6), true, ((mkRat (104963) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [642, 610, 613], ⟨areaIndex (0, 3, 9), true, ((mkRat (1253) 2500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [640, 14, 18], ⟨areaIndex (0, 4, 9), true, ((mkRat (201393) 500000))⟩⟩,
    ⟨.relation (.fan (2, 5, 7) 6), [647, 645, 641], ⟨areaIndex (2, 5, 7), true, ((mkRat (109063) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 9⟩), [97, 649, 42, 8, 67], ⟨areaIndex (2, 4, 9), true, ((mkRat (152913) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 2, 5, 9⟩), [650, 32, 23, 54, 644], ⟨areaIndex (2, 7, 9), true, ((mkRat (175993) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [42, 634, 649, 26, 648, 457, 67], ⟨areaIndex (1, 6, 9), true, ((mkRat (11819) 62500))⟩⟩,
    ⟨.relation (.six 3 5 0 2 4 6), [8, 43, 36, 94, 646, 548, 124], ⟨areaIndex (0, 2, 6), true, ((mkRat (26349) 125000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [32, 653, 56], ⟨areaIndex (1, 6, 7), true, ((mkRat (5861) 15625))⟩⟩,
    ⟨.relation (.affine (2, 4, 7, 9)), [651, 652, 633], ⟨areaIndex (2, 4, 7), true, ((mkRat (53297) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 1, 2, true⟩, [64, 36, 646, 654, 0, 75], ⟨areaIndex (1, 2, 6), false, ((mkRat (89157) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 5, false⟩, [64, 36, 646, 654, 94, 548, 124], ⟨areaIndex (3, 5, 6), false, ((mkRat (98083) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 7, false⟩, [75, 36, 457, 22, 23, 656], ⟨areaIndex (2, 6, 7), true, ((mkRat (196307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 7), 6, 2, 4, true⟩, [76, 659, 655, 22, 75, 656], ⟨areaIndex (2, 4, 6), false, ((mkRat (197461) 1000000))⟩⟩]⟩, .lift ⟨[.rectangle 2 10 true true,
    .rectangle 2 10 false false,
    .rectangle 2 4 true false,
    .rectangle 1 7 false true,
    .rectangle 2 6 true true,
    .rectangle 3 5 true true,
    .rectangle 3 7 false true,
    .rectangle 8 11 true false,
    .rectangle 9 10 false false,
    .rectangle 4 11 false false,
    .rectangle 5 10 true false,
    .rectangle 4 7 true true,
    .rectangle 5 6 true false,
    .rectangle 6 9 true false,
    .rectangle 7 8 false false,
    .rectangle 0 1 true true,
    .rectangle 0 1 false false,
    .rectangle 0 6 true false,
    .relation (.quad (5, 6, 7, 8) [9] false),
    .identity [(1, [.coordinate 1]), (-1, [.coordinate 1, .coordinate 7]), (1, [.coordinate 3, .coordinate 7]), (-1, [.coordinate 6]), (-1, [.area (2, 4, 6) true])],
    .identity [(1, [.coordinate 2, .coordinate 4]), (-1, [.coordinate 2, .coordinate 10]), (-1, [.coordinate 4, .coordinate 11]), (-1, [.coordinate 5]), (1, [.coordinate 5, .coordinate 10]), (1, [.coordinate 11]), (-1, [.area (3, 5, 8) false])],
    .identity [(1, [.coordinate 2, .coordinate 4]), (-1, [.coordinate 2, .coordinate 6]), (-1, [.coordinate 4, .coordinate 7]), (-1, [.coordinate 5]), (1, [.coordinate 5, .coordinate 6]), (1, [.coordinate 7]), (-1, [.area (3, 5, 6) false])],
    .identity [(-1, [.coordinate 0, .coordinate 1]), (1, [.coordinate 0, .coordinate 6]), (1, [.coordinate 1, .coordinate 7]), (-1, [.area (1, 2, 6) true])],
    .identity [(1, [.coordinate 0]), (-1, [.coordinate 0, .coordinate 6]), (1, [.coordinate 2, .coordinate 6]), (-1, [.coordinate 7]), (-1, [.area (1, 3, 6) false])],
    .identity [(-1, [.coordinate 3, .coordinate 5]), (1, [.coordinate 4]), (-1, [.area (0, 4, 5) false])],
    .identity [(-1, [.coordinate 4, .coordinate 11]), (1, [.coordinate 5, .coordinate 10]), (-1, [.area (0, 5, 8) false])],
    .identity [(1, [.coordinate 6, .coordinate 9]), (-1, [.coordinate 7, .coordinate 8]), (-1, [.area (0, 6, 7) true])],
    .identity [(1, [.coordinate 4, .coordinate 9]), (-1, [.coordinate 4, .coordinate 11]), (-1, [.coordinate 5, .coordinate 8]), (1, [.coordinate 5, .coordinate 10]), (1, [.coordinate 8, .coordinate 11]), (-1, [.coordinate 9, .coordinate 10]), (-1, [.area (5, 7, 8) true])],
    .identity [(1, [.coordinate 4, .coordinate 7]), (-1, [.coordinate 4, .coordinate 9]), (-1, [.coordinate 5, .coordinate 6]), (1, [.coordinate 5, .coordinate 8]), (1, [.coordinate 6, .coordinate 9]), (-1, [.coordinate 7, .coordinate 8]), (-1, [.area (5, 6, 7) true])]], [7, 10, 78, 19, 5, 86, 81, 22, 23, 84, 84, 38, 38, 47, 47, 8, 92, 44, 23, 81, 17, 61, 100, 56, 86, 43, 24, 23, 23], [((mkRat (15241280369621) 500000000000), []), ((mkRat (-3391) 250000), [0]), ((mkRat (261579) 1000000), [1]), ((mkRat (28433) 200000), [2]), ((mkRat (124271) 1000000), [3]), ((mkRat (-39163) 100000), [4]), (1, [4, 11]), ((mkRat (329877) 500000), [5]), (-1, [5, 10]), ((mkRat (-12997) 31250), [6]), ((mkRat (3747) 50000), [7]), ((mkRat (-28879) 500000), [8]), (1, [8, 11]), ((mkRat (5349) 31250), [9]), ((mkRat (38783) 100000), [10]), ((mkRat (9228509) 500000), [11]), (-86, [59]), (-43, [72]), (-24, [81]), (-100, [140]), (-56, [150]), (-81, [260]), (-61, [370]), (-17, [372])], [14, 17, 19, 22, 26, 36, 43, 44, 71, 86, 154, 490, 643, 657, 658, 660]⟩⟩

def bittt_node_rmmppppmmmmpppmmmpStage0Input : Box := [((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (496059) 1000000)), ((mkRat (183829) 500000), (mkRat (792861) 1000000)), ((mkRat (237893) 1000000), (mkRat (137437) 250000)), ((mkRat (388683) 500000), 1), ((mkRat (9259) 20000), (mkRat (880161) 1000000)), ((mkRat (511561) 1000000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (108471) 250000), (mkRat (211857) 250000)), ((mkRat (234323) 500000), (mkRat (794297) 1000000))]

def bittt_node_rmmppppmmmmpppmmmpStage0Facts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))

def bittt_node_rmmppppmmmmpppmmmpStage0SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmmpStage0.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmmpStage0Facts1 : List SFact := bittt_node_rmmppppmmmmpppmmmpStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmpStage0Facts0
theorem bittt_node_rmmppppmmmmpppmmmpStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts0 bittt_node_rmmppppmmmmpppmmmpStage0SignData1 = some bittt_node_rmmppppmmmmpppmmmpStage0Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage0SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmmpStage0.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmmpStage0Facts2 : List SFact := bittt_node_rmmppppmmmmpppmmmpStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmpStage0Facts1
theorem bittt_node_rmmppppmmmmpppmmmpStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts1 bittt_node_rmmppppmmmmpppmmmpStage0SignData2 = some bittt_node_rmmppppmmmmpppmmmpStage0Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage0SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmmpStage0.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmmpStage0Facts3 : List SFact := bittt_node_rmmppppmmmmpppmmmpStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmpStage0Facts2
theorem bittt_node_rmmppppmmmmpppmmmpStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts2 bittt_node_rmmppppmmmmpppmmmpStage0SignData3 = some bittt_node_rmmppppmmmmpppmmmpStage0Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage0SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmmpStage0.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmmpStage0Facts4 : List SFact := bittt_node_rmmppppmmmmpppmmmpStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmpStage0Facts3
theorem bittt_node_rmmppppmmmmpppmmmpStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts3 bittt_node_rmmppppmmmmpppmmmpStage0SignData4 = some bittt_node_rmmppppmmmmpppmmmpStage0Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage0SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmmpStage0.signs.drop 32).take 7
def bittt_node_rmmppppmmmmpppmmmpStage0Facts5 : List SFact := bittt_node_rmmppppmmmmpppmmmpStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmpStage0Facts4
theorem bittt_node_rmmppppmmmmpppmmmpStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts4 bittt_node_rmmppppmmmmpppmmmpStage0SignData5 = some bittt_node_rmmppppmmmmpppmmmpStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts0 bittt_node_rmmppppmmmmpppmmmpStage0.signs = some bittt_node_rmmppppmmmmpppmmmpStage0Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmmpStage0SignData1 ++ (bittt_node_rmmppppmmmmpppmmmpStage0SignData2 ++ (bittt_node_rmmppppmmmmpppmmmpStage0SignData3 ++ (bittt_node_rmmppppmmmmpppmmmpStage0SignData4 ++ (bittt_node_rmmppppmmmmpppmmmpStage0SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmmpStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts0 steps = some bittt_node_rmmppppmmmmpppmmmpStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmmpStage0Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmpStage0Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmpStage0Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmpStage0Signs4_checked (bittt_node_rmmppppmmmmpppmmmpStage0Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmmpStage0Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Seeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Seeds8_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage0.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Seeds9_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage0.area.seeds (72,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Seeds10_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage0.area.seeds (80,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Seeds11_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage0.area.seeds (88,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Seeds_checked : bittt_node_rmmppppmmmmpppmmmpStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 8), (80, 8), (88, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmpStage0Seeds0_checked, bittt_node_rmmppppmmmmpppmmmpStage0Seeds1_checked, bittt_node_rmmppppmmmmpppmmmpStage0Seeds2_checked, bittt_node_rmmppppmmmmpppmmmpStage0Seeds3_checked, bittt_node_rmmppppmmmmpppmmmpStage0Seeds4_checked, bittt_node_rmmppppmmmmpppmmmpStage0Seeds5_checked, bittt_node_rmmppppmmmmpppmmmpStage0Seeds6_checked, bittt_node_rmmppppmmmmpppmmmpStage0Seeds7_checked, bittt_node_rmmppppmmmmpppmmmpStage0Seeds8_checked, bittt_node_rmmppppmmmmpppmmmpStage0Seeds9_checked, bittt_node_rmmppppmmmmpppmmmpStage0Seeds10_checked, bittt_node_rmmppppmmmmpppmmmpStage0Seeds11_checked]

def bittt_node_rmmppppmmmmpppmmmpStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (915969524779) 1000000000000))⟩,
    ⟨35, true, ((mkRat (181114914193) 1000000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨38, true, ((mkRat (718891292591) 1000000000000))⟩,
    ⟨39, true, ((mkRat (72088711393) 250000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨129, true, ((mkRat (279) 1000))⟩,
    ⟨134, true, ((mkRat (178077649183) 1000000000000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (279) 1000))⟩,
    ⟨138, true, ((mkRat (361253060927) 1000000000000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (95413386733) 1000000000000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (279) 1000))⟩,
    ⟨257, true, ((mkRat (279) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (357484048043) 1000000000000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (446379) 500000))⟩,
    ⟨14, false, ((mkRat (176306760009) 500000000000))⟩,
    ⟨15, false, ((mkRat (93318654603) 500000000000))⟩,
    ⟨17, false, ((mkRat (446379) 500000))⟩,
    ⟨18, false, ((mkRat (392884494261) 500000000000))⟩,
    ⟨23, false, ((mkRat (94967578629) 500000000000))⟩,
    ⟨24, false, ((mkRat (446379) 500000))⟩,
    ⟨27, false, ((mkRat (392885387019) 500000000000))⟩,
    ⟨34, false, ((mkRat (989148819439) 1000000000000))⟩,
    ⟨35, false, ((mkRat (96784766469) 200000000000))⟩,
    ⟨37, false, ((mkRat (399591780573) 500000000000))⟩,
    ⟨47, false, ((mkRat (19035499229) 20000000000))⟩,
    ⟨48, false, ((mkRat (392883338663) 500000000000))⟩,
    ⟨123, false, ((mkRat (59550654009) 100000000000))⟩,
    ⟨124, false, ((mkRat (273646911) 500000000))⟩,
    ⟨127, false, ((mkRat (88725147339) 100000000000))⟩,
    ⟨128, false, ((mkRat (442007147) 500000000))⟩,
    ⟨134, false, ((mkRat (538966139901) 1000000000000))⟩,
    ⟨135, false, ((mkRat (117589716907) 200000000000))⟩,
    ⟨137, false, ((mkRat (96999) 125000))⟩,
    ⟨138, false, ((mkRat (825145063129) 1000000000000))⟩,
    ⟨149, false, ((mkRat (174160631367) 500000000000))⟩,
    ⟨157, false, ((mkRat (133139702497) 200000000000))⟩,
    ⟨347, false, ((mkRat (86894711169) 125000000000))⟩,
    ⟨357, false, ((mkRat (17139820299) 25000000000))⟩,
    ⟨358, false, ((mkRat (97114964239) 125000000000))⟩,
    ⟨457, false, ((mkRat (346130778767) 500000000000))⟩,
    ⟨345, false, ((mkRat (357517) 500000))⟩,
    ⟨359, false, ((mkRat (14773) 25000))⟩,
    ⟨12, true, ((mkRat (419211) 1000000))⟩,
    ⟨35, true, ((mkRat (38699) 200000))⟩,
    ⟨48, true, ((mkRat (62837) 200000))⟩,
    ⟨57, true, ((mkRat (2879) 25000))⟩,
    ⟨147, true, ((mkRat (102361) 1000000))⟩,
    ⟨26, true, ((mkRat (47291) 250000))⟩,
    ⟨267, true, ((mkRat (82669) 500000))⟩,
    ⟨234, true, ((mkRat (42897) 250000))⟩,
    ⟨346, true, ((mkRat (7123) 62500))⟩,
    ⟨139, true, ((mkRat (58581) 500000))⟩,
    ⟨36, true, ((mkRat (5999) 40000))⟩,
    ⟨238, true, ((mkRat (107083) 1000000))⟩,
    ⟨346, true, ((mkRat (149041) 1000000))⟩,
    ⟨458, true, ((mkRat (202073) 1000000))⟩,
    ⟨178, true, ((mkRat (97817) 1000000))⟩,
    ⟨79, true, ((mkRat (113041) 1000000))⟩,
    ⟨279, true, ((mkRat (13593) 100000))⟩,
    ⟨158, true, ((mkRat (93917) 500000))⟩,
    ⟨159, true, ((mkRat (57971) 500000))⟩,
    ⟨146, true, ((mkRat (197297) 1000000))⟩,
    ⟨169, true, ((mkRat (64269) 500000))⟩,
    ⟨156, true, ((mkRat (126627) 1000000))⟩,
    ⟨456, true, ((mkRat (35959) 250000))⟩,
    ⟨367, true, ((mkRat (25669) 200000))⟩,
    ⟨249, true, ((mkRat (31939) 250000))⟩,
    ⟨459, true, ((mkRat (65417) 500000))⟩,
    ⟨256, true, ((mkRat (47453) 500000))⟩,
    ⟨79, true, ((mkRat (30087) 250000))⟩,
    ⟨16, true, ((mkRat (312627) 1000000))⟩,
    ⟨19, true, ((mkRat (150971) 500000))⟩,
    ⟨19, false, ((mkRat (67941) 100000))⟩,
    ⟨234, false, ((mkRat (121271) 250000))⟩,
    ⟨345, false, ((mkRat (351327) 500000))⟩,
    ⟨37, true, ((mkRat (9283) 25000))⟩,
    ⟨46, true, ((mkRat (82459) 250000))⟩,
    ⟨48, true, ((mkRat (388073) 1000000))⟩,
    ⟨49, true, ((mkRat (158417) 500000))⟩,
    ⟨78, true, ((mkRat (76587) 250000))⟩,
    ⟨124, true, ((mkRat (383297) 1000000))⟩,
    ⟨135, true, ((mkRat (312627) 1000000))⟩,
    ⟨167, true, ((mkRat (157269) 500000))⟩,
    ⟨247, true, ((mkRat (178343) 500000))⟩,
    ⟨259, true, ((mkRat (140453) 500000))⟩,
    ⟨345, true, ((mkRat (385877) 1000000))⟩,
    ⟨139, true, ((mkRat (2373) 20000))⟩,
    ⟨159, true, ((mkRat (66021) 500000))⟩,
    ⟨169, true, ((mkRat (130119) 1000000))⟩,
    ⟨458, true, ((mkRat (26963) 125000))⟩,
    ⟨459, true, ((mkRat (85691) 500000))⟩,
    ⟨239, true, ((mkRat (118073) 1000000))⟩,
    ⟨489, true, ((mkRat (61869) 500000))⟩,
    ⟨57, true, ((mkRat (29599) 250000))⟩,
    ⟨235, true, ((mkRat (30473) 250000))⟩,
    ⟨567, true, ((mkRat (30831) 250000))⟩,
    ⟨346, true, ((mkRat (39703) 250000))⟩,
    ⟨367, true, ((mkRat (40351) 250000))⟩,
    ⟨569, true, ((mkRat (115239) 1000000))⟩,
    ⟨245, false, ((mkRat (618049) 1000000))⟩,
    ⟨568, true, ((mkRat (98921) 500000))⟩,
    ⟨157, false, ((mkRat (32887) 50000))⟩,
    ⟨167, false, ((mkRat (284161) 500000))⟩,
    ⟨267, true, ((mkRat (178539) 1000000))⟩,
    ⟨19, false, ((mkRat (10417) 15625))⟩,
    ⟨239, true, ((mkRat (30859) 250000))⟩,
    ⟨368, true, ((mkRat (221797) 1000000))⟩,
    ⟨369, true, ((mkRat (128071) 1000000))⟩,
    ⟨36, true, ((mkRat (82483) 500000))⟩,
    ⟨46, true, ((mkRat (337889) 1000000))⟩,
    ⟨149, true, ((mkRat (6449) 62500))⟩,
    ⟨69, true, ((mkRat (62949) 500000))⟩,
    ⟨134, true, ((mkRat (103211) 500000))⟩,
    ⟨138, true, ((mkRat (188907) 500000))⟩,
    ⟨37, true, ((mkRat (41937) 100000))⟩,
    ⟨39, true, ((mkRat (83787) 200000))⟩,
    ⟨48, true, ((mkRat (50213) 125000))⟩,
    ⟨49, true, ((mkRat (178691) 500000))⟩,
    ⟨137, true, ((mkRat (6093) 20000))⟩,
    ⟨257, true, ((mkRat (396769) 1000000))⟩,
    ⟨345, true, ((mkRat (6182) 15625))⟩,
    ⟨348, true, ((mkRat (154869) 500000))⟩,
    ⟨357, true, ((mkRat (5902) 15625))⟩,
    ⟨359, true, ((mkRat (33631) 100000))⟩,
    ⟨147, true, ((mkRat (57711) 500000))⟩,
    ⟨123, false, ((mkRat (73069) 125000))⟩,
    ⟨139, true, ((mkRat (38169) 250000))⟩,
    ⟨238, true, ((mkRat (55337) 500000))⟩,
    ⟨346, true, ((mkRat (4009) 25000))⟩,
    ⟨248, true, ((mkRat (287) 1000))⟩,
    ⟨178, true, ((mkRat (104963) 1000000))⟩,
    ⟨279, true, ((mkRat (154227) 1000000))⟩,
    ⟨379, true, ((mkRat (96483) 1000000))⟩,
    ⟨146, true, ((mkRat (104821) 500000))⟩,
    ⟨156, true, ((mkRat (130917) 1000000))⟩,
    ⟨456, true, ((mkRat (150557) 1000000))⟩,
    ⟨159, true, ((mkRat (32217) 200000))⟩,
    ⟨169, true, ((mkRat (18973) 125000))⟩,
    ⟨345, true, ((mkRat (103807) 250000))⟩,
    ⟨249, true, ((mkRat (8061) 62500))⟩,
    ⟨256, true, ((mkRat (47769) 500000))⟩,
    ⟨79, true, ((mkRat (24153) 200000))⟩,
    ⟨16, true, ((mkRat (316917) 1000000))⟩,
    ⟨19, true, ((mkRat (69417) 200000))⟩,
    ⟨78, true, ((mkRat (61353) 200000))⟩,
    ⟨124, true, ((mkRat (197821) 500000))⟩,
    ⟨135, true, ((mkRat (316917) 1000000))⟩,
    ⟨137, true, ((mkRat (342159) 1000000))⟩,
    ⟨167, true, ((mkRat (42223) 125000))⟩,
    ⟨247, true, ((mkRat (376203) 1000000))⟩,
    ⟨347, true, ((mkRat (282483) 1000000))⟩,
    ⟨458, true, ((mkRat (225163) 1000000))⟩,
    ⟨459, true, ((mkRat (189059) 1000000))⟩,
    ⟨489, true, ((mkRat (62579) 500000))⟩,
    ⟨235, true, ((mkRat (123191) 1000000))⟩,
    ⟨567, true, ((mkRat (63573) 500000))⟩,
    ⟨367, true, ((mkRat (167147) 1000000))⟩,
    ⟨369, true, ((mkRat (17309) 125000))⟩,
    ⟨568, true, ((mkRat (201331) 1000000))⟩,
    ⟨569, true, ((mkRat (121313) 1000000))⟩,
    ⟨57, true, ((mkRat (59223) 500000))⟩,
    ⟨157, false, ((mkRat (655349) 1000000))⟩,
    ⟨267, true, ((mkRat (5683) 31250))⟩,
    ⟨367, true, ((mkRat (167537) 1000000))⟩,
    ⟨19, false, ((mkRat (665863) 1000000))⟩,
    ⟨239, true, ((mkRat (123679) 1000000))⟩,
    ⟨379, true, ((mkRat (51079) 500000))⟩,
    ⟨368, true, ((mkRat (11461) 50000))⟩,
    ⟨36, true, ((mkRat (10337) 62500))⟩,
    ⟨46, true, ((mkRat (343217) 1000000))⟩,
    ⟨149, true, ((mkRat (106577) 1000000))⟩,
    ⟨69, true, ((mkRat (63307) 500000))⟩,
    ⟨134, true, ((mkRat (216429) 1000000))⟩,
    ⟨37, true, ((mkRat (425929) 1000000))⟩,
    ⟨39, true, ((mkRat (215239) 500000))⟩,
    ⟨48, true, ((mkRat (411163) 1000000))⟩,
    ⟨49, true, ((mkRat (375059) 1000000))⟩,
    ⟨137, true, ((mkRat (173917) 500000))⟩,
    ⟨257, true, ((mkRat (20227) 50000))⟩,
    ⟨348, true, ((mkRat (155579) 500000))⟩,
    ⟨357, true, ((mkRat (387683) 1000000))⟩,
    ⟨359, true, ((mkRat (70557) 200000))⟩,
    ⟨147, true, ((mkRat (59993) 500000))⟩,
    ⟨139, true, ((mkRat (1993) 12500))⟩,
    ⟨238, true, ((mkRat (110851) 1000000))⟩,
    ⟨346, true, ((mkRat (20173) 125000))⟩,
    ⟨248, true, ((mkRat (289637) 1000000))⟩,
    ⟨249, true, ((mkRat (130311) 1000000))⟩,
    ⟨178, true, ((mkRat (26621) 250000))⟩,
    ⟨279, true, ((mkRat (38973) 250000))⟩,
    ⟨379, true, ((mkRat (13047) 125000))⟩,
    ⟨146, true, ((mkRat (211103) 1000000))⟩,
    ⟨156, true, ((mkRat (65711) 500000))⟩,
    ⟨456, true, ((mkRat (76499) 500000))⟩,
    ⟨159, true, ((mkRat (21173) 125000))⟩,
    ⟨169, true, ((mkRat (156931) 1000000))⟩,
    ⟨345, true, ((mkRat (213697) 500000))⟩,
    ⟨256, true, ((mkRat (95767) 1000000))⟩,
    ⟨79, true, ((mkRat (121709) 1000000))⟩,
    ⟨16, true, ((mkRat (158711) 500000))⟩,
    ⟨19, true, ((mkRat (44423) 125000))⟩,
    ⟨78, true, ((mkRat (307709) 1000000))⟩,
    ⟨124, true, ((mkRat (397103) 1000000))⟩,
    ⟨135, true, ((mkRat (158711) 500000))⟩,
    ⟨137, true, ((mkRat (22301) 62500))⟩,
    ⟨167, true, ((mkRat (342931) 1000000))⟩,
    ⟨247, true, ((mkRat (379203) 1000000))⟩,
    ⟨347, true, ((mkRat (36297) 125000))⟩,
    ⟨458, true, ((mkRat (228849) 1000000))⟩,
    ⟨459, true, ((mkRat (196229) 1000000))⟩,
    ⟨489, true, ((mkRat (126143) 1000000))⟩,
    ⟨235, true, ((mkRat (123263) 1000000))⟩,
    ⟨567, true, ((mkRat (127907) 1000000))⟩,
    ⟨367, true, ((mkRat (169503) 1000000))⟩,
    ⟨369, true, ((mkRat (2799) 20000))⟩,
    ⟨568, true, ((mkRat (20143) 100000))⟩,
    ⟨569, true, ((mkRat (12323) 100000))⟩,
    ⟨57, true, ((mkRat (59279) 500000))⟩,
    ⟨157, false, ((mkRat (163657) 250000))⟩,
    ⟨267, true, ((mkRat (91183) 500000))⟩,
    ⟨367, true, ((mkRat (21421) 125000))⟩,
    ⟨19, false, ((mkRat (665613) 1000000))⟩,
    ⟨239, true, ((mkRat (123723) 1000000))⟩,
    ⟨379, true, ((mkRat (105767) 1000000))⟩,
    ⟨368, true, ((mkRat (229637) 1000000))⟩,
    ⟨36, true, ((mkRat (82837) 500000))⟩,
    ⟨46, true, ((mkRat (172227) 500000))⟩,
    ⟨149, true, ((mkRat (53887) 500000))⟩,
    ⟨69, true, ((mkRat (6339) 50000))⟩,
    ⟨134, true, ((mkRat (54307) 250000))⟩,
    ⟨39, true, ((mkRat (108101) 250000))⟩,
    ⟨48, true, ((mkRat (414849) 1000000))⟩,
    ⟨49, true, ((mkRat (382229) 1000000))⟩,
    ⟨137, true, ((mkRat (358207) 1000000))⟩,
    ⟨257, true, ((mkRat (10151) 25000))⟩,
    ⟨348, true, ((mkRat (312143) 1000000))⟩,
    ⟨357, true, ((mkRat (15691) 40000))⟩,
    ⟨359, true, ((mkRat (17809) 50000))⟩,
    ⟨147, true, ((mkRat (120843) 1000000))⟩,
    ⟨139, true, ((mkRat (16021) 100000))⟩,
    ⟨238, true, ((mkRat (5543) 50000))⟩,
    ⟨346, true, ((mkRat (80811) 500000))⟩,
    ⟨248, true, ((mkRat (290967) 1000000))⟩,
    ⟨249, true, ((mkRat (26311) 200000))⟩,
    ⟨178, true, ((mkRat (334) 3125))⟩,
    ⟨279, true, ((mkRat (156277) 1000000))⟩,
    ⟨379, true, ((mkRat (106617) 1000000))⟩,
    ⟨158, true, ((mkRat (116949) 500000))⟩,
    ⟨146, true, ((mkRat (52819) 250000))⟩,
    ⟨156, true, ((mkRat (65747) 500000))⟩,
    ⟨456, true, ((mkRat (154471) 1000000))⟩,
    ⟨159, true, ((mkRat (172057) 1000000))⟩,
    ⟨169, true, ((mkRat (7907) 50000))⟩,
    ⟨345, true, ((mkRat (53649) 125000))⟩,
    ⟨256, true, ((mkRat (47953) 500000))⟩,
    ⟨79, true, ((mkRat (60989) 500000))⟩,
    ⟨16, true, ((mkRat (158747) 500000))⟩,
    ⟨19, true, ((mkRat (358057) 1000000))⟩,
    ⟨78, true, ((mkRat (153989) 500000))⟩,
    ⟨124, true, ((mkRat (99319) 250000))⟩,
    ⟨135, true, ((mkRat (158747) 500000))⟩,
    ⟨137, true, ((mkRat (359827) 1000000))⟩,
    ⟨167, true, ((mkRat (17207) 50000))⟩,
    ⟨247, true, ((mkRat (11901) 31250))⟩,
    ⟨347, true, ((mkRat (292617) 1000000))⟩,
    ⟨458, true, ((mkRat (14393) 62500))⟩,
    ⟨459, true, ((mkRat (199061) 1000000))⟩,
    ⟨489, true, ((mkRat (126527) 1000000))⟩,
    ⟨57, true, ((mkRat (118589) 1000000))⟩,
    ⟨235, true, ((mkRat (1541) 12500))⟩,
    ⟨567, true, ((mkRat (128089) 1000000))⟩,
    ⟨568, true, ((mkRat (25187) 125000))⟩,
    ⟨569, true, ((mkRat (989) 8000))⟩,
    ⟨157, false, ((mkRat (8181) 12500))⟩,
    ⟨267, true, ((mkRat (91321) 500000))⟩,
    ⟨367, true, ((mkRat (172261) 1000000))⟩,
    ⟨19, false, ((mkRat (332781) 500000))⟩,
    ⟨239, true, ((mkRat (30933) 250000))⟩,
    ⟨359, false, ((mkRat (574297) 1000000))⟩,
    ⟨379, true, ((mkRat (106871) 1000000))⟩,
    ⟨368, true, ((mkRat (229841) 1000000))⟩,
    ⟨369, true, ((mkRat (70141) 500000))⟩,
    ⟨36, true, ((mkRat (8287) 50000))⟩,
    ⟨46, true, ((mkRat (68993) 200000))⟩,
    ⟨149, true, ((mkRat (10787) 100000))⟩,
    ⟨678, true, ((mkRat (138433) 1000000))⟩,
    ⟨69, true, ((mkRat (126849) 1000000))⟩,
    ⟨134, true, ((mkRat (217323) 1000000))⟩,
    ⟨39, true, ((mkRat (432871) 1000000))⟩,
    ⟨48, true, ((mkRat (13009) 31250))⟩,
    ⟨49, true, ((mkRat (385061) 1000000))⟩,
    ⟨137, true, ((mkRat (360081) 1000000))⟩,
    ⟨257, true, ((mkRat (406637) 1000000))⟩,
    ⟨348, true, ((mkRat (312527) 1000000))⟩,
    ⟨357, true, ((mkRat (7867) 20000))⟩,
    ⟨359, true, ((mkRat (356907) 1000000))⟩,
    ⟨147, true, ((mkRat (60521) 500000))⟩,
    ⟨139, true, ((mkRat (80177) 500000))⟩,
    ⟨238, true, ((mkRat (110863) 1000000))⟩,
    ⟨346, true, ((mkRat (4043) 25000))⟩,
    ⟨248, true, ((mkRat (145743) 500000))⟩,
    ⟨249, true, ((mkRat (66023) 500000))⟩,
    ⟨178, true, ((mkRat (106979) 1000000))⟩,
    ⟨279, true, ((mkRat (156397) 1000000))⟩,
    ⟨379, true, ((mkRat (5353) 50000))⟩,
    ⟨158, true, ((mkRat (234391) 1000000))⟩,
    ⟨146, true, ((mkRat (6603) 31250))⟩,
    ⟨156, true, ((mkRat (65753) 500000))⟩,
    ⟨456, true, ((mkRat (154701) 1000000))⟩,
    ⟨159, true, ((mkRat (86519) 500000))⟩,
    ⟨169, true, ((mkRat (158521) 1000000))⟩,
    ⟨345, true, ((mkRat (21477) 50000))⟩,
    ⟨256, true, ((mkRat (95927) 1000000))⟩,
    ⟨79, true, ((mkRat (122031) 1000000))⟩,
    ⟨16, true, ((mkRat (158753) 500000))⟩,
    ⟨19, true, ((mkRat (179519) 500000))⟩,
    ⟨78, true, ((mkRat (308031) 1000000))⟩,
    ⟨124, true, ((mkRat (24831) 62500))⟩,
    ⟨135, true, ((mkRat (158753) 500000))⟩,
    ⟨137, true, ((mkRat (180207) 500000))⟩,
    ⟨167, true, ((mkRat (344521) 1000000))⟩,
    ⟨247, true, ((mkRat (381443) 1000000))⟩,
    ⟨347, true, ((mkRat (14653) 50000))⟩,
    ⟨458, true, ((mkRat (57711) 250000))⟩,
    ⟨459, true, ((mkRat (200093) 1000000))⟩,
    ⟨489, true, ((mkRat (126677) 1000000))⟩,
    ⟨567, true, ((mkRat (64073) 500000))⟩,
    ⟨235, true, ((mkRat (30821) 250000))⟩,
    ⟨568, true, ((mkRat (201511) 1000000))⟩,
    ⟨569, true, ((mkRat (12371) 100000))⟩,
    ⟨57, true, ((mkRat (29649) 250000))⟩,
    ⟨157, false, ((mkRat (130889) 200000))⟩,
    ⟨267, true, ((mkRat (91373) 500000))⟩,
    ⟨367, true, ((mkRat (43109) 250000))⟩,
    ⟨19, false, ((mkRat (13311) 20000))⟩,
    ⟨239, true, ((mkRat (24747) 200000))⟩,
    ⟨359, false, ((mkRat (574291) 1000000))⟩,
    ⟨379, true, ((mkRat (107113) 1000000))⟩,
    ⟨368, true, ((mkRat (229909) 1000000))⟩,
    ⟨369, true, ((mkRat (35101) 250000))⟩,
    ⟨36, true, ((mkRat (165767) 1000000))⟩,
    ⟨46, true, ((mkRat (345153) 1000000))⟩,
    ⟨149, true, ((mkRat (107881) 1000000))⟩,
    ⟨678, true, ((mkRat (138473) 1000000))⟩,
    ⟨69, true, ((mkRat (63437) 500000))⟩,
    ⟨134, true, ((mkRat (108667) 500000))⟩,
    ⟨39, true, ((mkRat (86609) 200000))⟩,
    ⟨48, true, ((mkRat (104211) 250000))⟩,
    ⟨49, true, ((mkRat (386093) 1000000))⟩,
    ⟨137, true, ((mkRat (360467) 1000000))⟩,
    ⟨257, true, ((mkRat (406819) 1000000))⟩,
    ⟨348, true, ((mkRat (312677) 1000000))⟩,
    ⟨357, true, ((mkRat (196791) 500000))⟩,
    ⟨359, true, ((mkRat (178557) 500000))⟩,
    ⟨147, true, ((mkRat (1892) 15625))⟩,
    ⟨139, true, ((mkRat (160397) 1000000))⟩,
    ⟨346, true, ((mkRat (40439) 250000))⟩,
    ⟨248, true, ((mkRat (36461) 125000))⟩,
    ⟨249, true, ((mkRat (5289) 40000))⟩,
    ⟨178, true, ((mkRat (107) 1000))⟩,
    ⟨279, true, ((mkRat (9777) 62500))⟩,
    ⟨379, true, ((mkRat (53577) 500000))⟩,
    ⟨158, true, ((mkRat (117287) 500000))⟩,
    ⟨146, true, ((mkRat (105649) 500000))⟩,
    ⟨156, true, ((mkRat (32877) 250000))⟩,
    ⟨456, true, ((mkRat (38687) 250000))⟩,
    ⟨159, true, ((mkRat (17339) 100000))⟩,
    ⟨169, true, ((mkRat (158657) 1000000))⟩,
    ⟨345, true, ((mkRat (6713) 15625))⟩,
    ⟨256, true, ((mkRat (23983) 250000))⟩,
    ⟨79, true, ((mkRat (61021) 500000))⟩,
    ⟨16, true, ((mkRat (79377) 250000))⟩,
    ⟨19, true, ((mkRat (35939) 100000))⟩,
    ⟨78, true, ((mkRat (154021) 500000))⟩,
    ⟨124, true, ((mkRat (198649) 500000))⟩,
    ⟨135, true, ((mkRat (79377) 250000))⟩,
    ⟨137, true, ((mkRat (360551) 1000000))⟩,
    ⟨167, true, ((mkRat (344657) 1000000))⟩,
    ⟨247, true, ((mkRat (381657) 1000000))⟩,
    ⟨347, true, ((mkRat (146577) 500000))⟩,
    ⟨458, true, ((mkRat (115529) 500000))⟩,
    ⟨459, true, ((mkRat (200463) 1000000))⟩,
    ⟨489, true, ((mkRat (25347) 200000))⟩,
    ⟨57, true, ((mkRat (118597) 1000000))⟩,
    ⟨567, true, ((mkRat (64083) 500000))⟩,
    ⟨235, true, ((mkRat (24657) 200000))⟩,
    ⟨568, true, ((mkRat (201517) 1000000))⟩,
    ⟨569, true, ((mkRat (61867) 500000))⟩,
    ⟨157, false, ((mkRat (654437) 1000000))⟩,
    ⟨267, true, ((mkRat (182783) 1000000))⟩,
    ⟨367, true, ((mkRat (6899) 40000))⟩,
    ⟨359, false, ((mkRat (57429) 100000))⟩,
    ⟨379, true, ((mkRat (107167) 1000000))⟩,
    ⟨368, true, ((mkRat (114967) 500000))⟩,
    ⟨369, true, ((mkRat (140437) 1000000))⟩,
    ⟨36, true, ((mkRat (165777) 1000000))⟩,
    ⟨46, true, ((mkRat (172613) 500000))⟩,
    ⟨149, true, ((mkRat (107883) 1000000))⟩,
    ⟨678, true, ((mkRat (34621) 250000))⟩,
    ⟨69, true, ((mkRat (31721) 250000))⟩,
    ⟨134, true, ((mkRat (43467) 200000))⟩,
    ⟨39, true, ((mkRat (216549) 500000))⟩,
    ⟨48, true, ((mkRat (208529) 500000))⟩,
    ⟨49, true, ((mkRat (386463) 1000000))⟩,
    ⟨137, true, ((mkRat (90141) 250000))⟩,
    ⟨257, true, ((mkRat (406881) 1000000))⟩,
    ⟨348, true, ((mkRat (62547) 200000))⟩,
    ⟨357, true, ((mkRat (393641) 1000000))⟩,
    ⟨359, true, ((mkRat (357171) 1000000))⟩,
    ⟨147, true, ((mkRat (60549) 500000))⟩,
    ⟨139, true, ((mkRat (160409) 1000000))⟩,
    ⟨346, true, ((mkRat (16177) 100000))⟩,
    ⟨248, true, ((mkRat (145883) 500000))⟩,
    ⟨249, true, ((mkRat (132289) 1000000))⟩,
    ⟨178, true, ((mkRat (21401) 200000))⟩,
    ⟨279, true, ((mkRat (78221) 500000))⟩,
    ⟨379, true, ((mkRat (107177) 1000000))⟩,
    ⟨158, true, ((mkRat (58661) 250000))⟩,
    ⟨146, true, ((mkRat (211299) 1000000))⟩,
    ⟨456, true, ((mkRat (154761) 1000000))⟩,
    ⟨159, true, ((mkRat (34703) 200000))⟩,
    ⟨169, true, ((mkRat (9919) 62500))⟩,
    ⟨345, true, ((mkRat (429663) 1000000))⟩,
    ⟨256, true, ((mkRat (95933) 1000000))⟩,
    ⟨79, true, ((mkRat (24409) 200000))⟩,
    ⟨19, true, ((mkRat (71903) 200000))⟩,
    ⟨124, true, ((mkRat (397299) 1000000))⟩,
    ⟨137, true, ((mkRat (180293) 500000))⟩,
    ⟨167, true, ((mkRat (5386) 15625))⟩,
    ⟨247, true, ((mkRat (381731) 1000000))⟩,
    ⟨347, true, ((mkRat (293177) 1000000))⟩,
    ⟨458, true, ((mkRat (11557) 50000))⟩,
    ⟨459, true, ((mkRat (40119) 200000))⟩,
    ⟨489, true, ((mkRat (126757) 1000000))⟩,
    ⟨567, true, ((mkRat (128173) 1000000))⟩,
    ⟨568, true, ((mkRat (2519) 12500))⟩,
    ⟨569, true, ((mkRat (123741) 1000000))⟩,
    ⟨157, false, ((mkRat (130887) 200000))⟩,
    ⟨267, true, ((mkRat (36559) 200000))⟩,
    ⟨367, true, ((mkRat (34497) 200000))⟩,
    ⟨379, true, ((mkRat (107181) 1000000))⟩,
    ⟨368, true, ((mkRat (28743) 125000))⟩,
    ⟨369, true, ((mkRat (70223) 500000))⟩,
    ⟨36, true, ((mkRat (165781) 1000000))⟩,
    ⟨269, true, ((mkRat (105013) 1000000))⟩,
    ⟨46, true, ((mkRat (69051) 200000))⟩,
    ⟨678, true, ((mkRat (138487) 1000000))⟩,
    ⟨69, true, ((mkRat (15861) 125000))⟩,
    ⟨39, true, ((mkRat (86623) 200000))⟩,
    ⟨48, true, ((mkRat (20857) 50000))⟩,
    ⟨49, true, ((mkRat (77319) 200000))⟩,
    ⟨137, true, ((mkRat (36059) 100000))⟩,
    ⟨257, true, ((mkRat (406901) 1000000))⟩,
    ⟨348, true, ((mkRat (312757) 1000000))⟩,
    ⟨357, true, ((mkRat (196829) 500000))⟩,
    ⟨359, true, ((mkRat (357187) 1000000))⟩,
    ⟨139, true, ((mkRat (160413) 1000000))⟩,
    ⟨346, true, ((mkRat (6471) 40000))⟩,
    ⟨248, true, ((mkRat (58359) 200000))⟩,
    ⟨249, true, ((mkRat (16539) 125000))⟩,
    ⟨279, true, ((mkRat (78223) 500000))⟩,
    ⟨379, true, ((mkRat (6699) 62500))⟩,
    ⟨158, true, ((mkRat (23467) 100000))⟩,
    ⟨456, true, ((mkRat (77383) 500000))⟩,
    ⟨159, true, ((mkRat (173559) 1000000))⟩,
    ⟨169, true, ((mkRat (496) 3125))⟩,
    ⟨345, true, ((mkRat (214837) 500000))⟩,
    ⟨79, true, ((mkRat (61023) 500000))⟩,
    ⟨19, true, ((mkRat (359559) 1000000))⟩,
    ⟨137, true, ((mkRat (360597) 1000000))⟩,
    ⟨167, true, ((mkRat (4309) 12500))⟩,
    ⟨247, true, ((mkRat (190879) 500000))⟩,
    ⟨347, true, ((mkRat (4581) 15625))⟩,
    ⟨458, true, ((mkRat (57793) 250000))⟩,
    ⟨459, true, ((mkRat (100321) 500000))⟩,
    ⟨489, true, ((mkRat (63383) 500000))⟩,
    ⟨567, true, ((mkRat (8011) 62500))⟩,
    ⟨568, true, ((mkRat (201521) 1000000))⟩,
    ⟨569, true, ((mkRat (123743) 1000000))⟩,
    ⟨267, true, ((mkRat (457) 2500))⟩,
    ⟨367, true, ((mkRat (21561) 125000))⟩,
    ⟨379, true, ((mkRat (21437) 200000))⟩,
    ⟨368, true, ((mkRat (229947) 1000000))⟩,
    ⟨369, true, ((mkRat (140449) 1000000))⟩,
    ⟨36, true, ((mkRat (82891) 500000))⟩,
    ⟨46, true, ((mkRat (172633) 500000))⟩,
    ⟨69, true, ((mkRat (126889) 1000000))⟩,
    ⟨39, true, ((mkRat (2707) 6250))⟩,
    ⟨48, true, ((mkRat (104293) 250000))⟩,
    ⟨49, true, ((mkRat (193321) 500000))⟩,
    ⟨137, true, ((mkRat (180299) 500000))⟩,
    ⟨257, true, ((mkRat (406909) 1000000))⟩,
    ⟨348, true, ((mkRat (156383) 500000))⟩,
    ⟨357, true, ((mkRat (6151) 15625))⟩,
    ⟨359, true, ((mkRat (44649) 125000))⟩,
    ⟨139, true, ((mkRat (80207) 500000))⟩,
    ⟨346, true, ((mkRat (80889) 500000))⟩,
    ⟨249, true, ((mkRat (827) 6250))⟩,
    ⟨279, true, ((mkRat (156447) 1000000))⟩,
    ⟨379, true, ((mkRat (53593) 500000))⟩,
    ⟨456, true, ((mkRat (9673) 62500))⟩,
    ⟨159, true, ((mkRat (86787) 500000))⟩,
    ⟨256, true, ((mkRat (47967) 500000))⟩,
    ⟨19, true, ((mkRat (179787) 500000))⟩,
    ⟨137, true, ((mkRat (1803) 5000))⟩,
    ⟨247, true, ((mkRat (381767) 1000000))⟩,
    ⟨347, true, ((mkRat (146593) 500000))⟩,
    ⟨458, true, ((mkRat (14449) 62500))⟩,
    ⟨459, true, ((mkRat (200659) 1000000))⟩,
    ⟨489, true, ((mkRat (126769) 1000000))⟩,
    ⟨267, true, ((mkRat (182801) 1000000))⟩,
    ⟨367, true, ((mkRat (172489) 1000000))⟩,
    ⟨368, true, ((mkRat (229949) 1000000))⟩,
    ⟨369, true, ((mkRat (2809) 20000))⟩,
    ⟨36, true, ((mkRat (165783) 1000000))⟩,
    ⟨46, true, ((mkRat (34527) 100000))⟩,
    ⟨69, true, ((mkRat (12689) 100000))⟩,
    ⟨27, true, ((mkRat (92993) 200000))⟩,
    ⟨29, true, ((mkRat (421067) 1000000))⟩,
    ⟨39, true, ((mkRat (433123) 1000000))⟩,
    ⟨48, true, ((mkRat (13037) 31250))⟩,
    ⟨49, true, ((mkRat (386659) 1000000))⟩,
    ⟨348, true, ((mkRat (312769) 1000000))⟩,
    ⟨359, true, ((mkRat (357193) 1000000))⟩,
    ⟨28, true, ((mkRat (543607) 1000000))⟩,
    ⟨169, true, ((mkRat (19841) 125000))⟩,
    ⟨167, true, ((mkRat (43091) 125000))⟩,
    ⟨46, true, ((mkRat (345271) 1000000))⟩]
theorem bittt_node_rmmppppmmmmpppmmmpStage0Records_eq : bittt_node_rmmppppmmmmpppmmmpStage0Records = bittt_node_rmmppppmmmmpppmmmpStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area0_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area1_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area2_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area3_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area4_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area5_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area6_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area7_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area8_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area9_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area10_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area11_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area12_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area13_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area14_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area15_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area16_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area17_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area18_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area19_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area20_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area21_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area22_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area23_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area24_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area25_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area26_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area27_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area28_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area29_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area30_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area31_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area32_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area33_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area34_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area35_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area36_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area37_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area38_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area39_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area40_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records (480,8) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Area_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.area.check .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmmmpStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 8)] bittt_node_rmmppppmmmmpppmmmpStage0Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmmmpStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmpStage0Area0_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area1_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area2_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area3_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area4_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area5_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area6_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area7_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area8_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area9_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area10_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area11_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area12_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area13_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area14_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area15_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area16_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area17_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area18_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area19_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area20_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area21_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area22_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area23_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area24_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area25_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area26_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area27_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area28_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area29_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area30_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area31_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area32_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area33_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area34_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area35_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area36_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area37_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area38_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area39_checked, bittt_node_rmmppppmmmmpppmmmpStage0Area40_checked]

theorem bittt_node_rmmppppmmmmpppmmmpStage0Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Factors2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Factors3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.factors (24,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Factors4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.factors (32,4)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Factors_checked : bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmpStage0Factors0_checked, bittt_node_rmmppppmmmmpppmmmpStage0Factors1_checked, bittt_node_rmmppppmmmmpppmmmpStage0Factors2_checked, bittt_node_rmmppppmmmmpppmmmpStage0Factors3_checked, bittt_node_rmmppppmmmmpppmmmpStage0Factors4_checked]

def bittt_node_rmmppppmmmmpppmmmpStage0CutData1 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppmmmpStage0CutBox1 : Box := [((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (496059) 1000000)), ((mkRat (183829) 500000), (mkRat (792861) 1000000)), ((mkRat (237893) 1000000), (mkRat (137437) 250000)), ((mkRat (388683) 500000), 1), ((mkRat (260409) 500000), (mkRat (880161) 1000000)), ((mkRat (63947) 125000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (108471) 250000), (mkRat (211857) 250000)), ((mkRat (234323) 500000), (mkRat (794297) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage0Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0CutData1 = some bittt_node_rmmppppmmmmpppmmmpStage0CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage0CutData2 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmpppmmmpStage0CutBox2 : Box := [((mkRat (347) 500), (mkRat (445663) 500000)), ((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (4471) 25000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (496059) 1000000)), ((mkRat (183829) 500000), (mkRat (792861) 1000000)), ((mkRat (237893) 1000000), (mkRat (137437) 250000)), ((mkRat (388683) 500000), 1), ((mkRat (606363) 1000000), (mkRat (867393) 1000000)), ((mkRat (263989) 500000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (108471) 250000), (mkRat (211857) 250000)), ((mkRat (234323) 500000), (mkRat (794297) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage0Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage0CutBox1 bittt_node_rmmppppmmmmpppmmmpStage0CutData2 = some bittt_node_rmmppppmmmmpppmmmpStage0CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage0CutData3 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmpppmmmpStage0CutBox3 : Box := [((mkRat (347) 500), (mkRat (445663) 500000)), ((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (4471) 25000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (496059) 1000000)), ((mkRat (183829) 500000), (mkRat (387) 500)), ((mkRat (237893) 1000000), (mkRat (137437) 250000)), ((mkRat (388683) 500000), 1), ((mkRat (606363) 1000000), (mkRat (867393) 1000000)), ((mkRat (263989) 500000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (471211) 1000000), (mkRat (423513) 500000)), ((mkRat (471647) 1000000), (mkRat (794297) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage0Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage0CutBox2 bittt_node_rmmppppmmmmpppmmmpStage0CutData3 = some bittt_node_rmmppppmmmmpppmmmpStage0CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage0CutData4 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmpppmmmpStage0CutBox4 : Box := [((mkRat (347) 500), (mkRat (445663) 500000)), ((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (4471) 25000), (mkRat (394971) 1000000)), ((mkRat (4167) 31250), (mkRat (209057) 1000000)), ((mkRat (242943) 1000000), (mkRat (496059) 1000000)), ((mkRat (183829) 500000), (mkRat (387) 500)), ((mkRat (240491) 1000000), (mkRat (548843) 1000000)), ((mkRat (388683) 500000), 1), ((mkRat (606363) 1000000), (mkRat (867393) 1000000)), ((mkRat (263989) 500000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (471211) 1000000), (mkRat (423513) 500000)), ((mkRat (471647) 1000000), (mkRat (787049) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage0Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage0CutBox3 bittt_node_rmmppppmmmmpppmmmpStage0CutData4 = some bittt_node_rmmppppmmmmpppmmmpStage0CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage0CutData5 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmpppmmmpStage0CutBox5 : Box := [((mkRat (347) 500), (mkRat (445663) 500000)), ((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (4471) 25000), (mkRat (394971) 1000000)), ((mkRat (4167) 31250), (mkRat (209057) 1000000)), ((mkRat (242943) 1000000), (mkRat (96667) 200000)), ((mkRat (9707) 25000), (mkRat (136009) 200000)), ((mkRat (240491) 1000000), (mkRat (548843) 1000000)), ((mkRat (388683) 500000), 1), ((mkRat (606363) 1000000), (mkRat (867393) 1000000)), ((mkRat (263989) 500000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (472897) 1000000), (mkRat (423513) 500000)), ((mkRat (15069) 31250), (mkRat (787049) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage0Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage0CutBox4 bittt_node_rmmppppmmmmpppmmmpStage0CutData5 = some bittt_node_rmmppppmmmmpppmmmpStage0CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage0CutData6 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmmpppmmmpStage0CutBox6 : Box := [((mkRat (347) 500), (mkRat (445663) 500000)), ((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (38441) 200000)), ((mkRat (4471) 25000), (mkRat (394971) 1000000)), ((mkRat (4167) 31250), (mkRat (12921) 62500)), ((mkRat (242943) 1000000), (mkRat (96667) 200000)), ((mkRat (9707) 25000), (mkRat (136009) 200000)), ((mkRat (240491) 1000000), (mkRat (268653) 500000)), ((mkRat (388683) 500000), 1), ((mkRat (606363) 1000000), (mkRat (867393) 1000000)), ((mkRat (263989) 500000), (mkRat (880159) 1000000)), ((mkRat (924137) 1000000), 1), ((mkRat (472897) 1000000), (mkRat (423513) 500000)), ((mkRat (270407) 500000), (mkRat (787049) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage0Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage0CutBox5 bittt_node_rmmppppmmmmpppmmmpStage0CutData6 = some bittt_node_rmmppppmmmmpppmmmpStage0CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage0CutData7 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmmmpppmmmpStage0CutBox7 : Box := [((mkRat (347) 500), (mkRat (445663) 500000)), ((mkRat (347) 500), (mkRat (445663) 500000)), ((mkRat (52169) 500000), (mkRat (38441) 200000)), ((mkRat (4471) 25000), (mkRat (394971) 1000000)), ((mkRat (4167) 31250), (mkRat (12921) 62500)), ((mkRat (242943) 1000000), (mkRat (96667) 200000)), ((mkRat (9707) 25000), (mkRat (136009) 200000)), ((mkRat (240491) 1000000), (mkRat (268653) 500000)), ((mkRat (388683) 500000), 1), ((mkRat (606363) 1000000), (mkRat (216753) 250000)), ((mkRat (263989) 500000), (mkRat (878149) 1000000)), ((mkRat (924137) 1000000), 1), ((mkRat (472897) 1000000), (mkRat (33327) 40000)), ((mkRat (270407) 500000), (mkRat (787049) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage0Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage0CutBox6 bittt_node_rmmppppmmmmpppmmmpStage0CutData7 = some bittt_node_rmmppppmmmmpppmmmpStage0CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage0CutData8 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmmmmpppmmmpStage0CutBox8 : Box := [((mkRat (347) 500), (mkRat (445663) 500000)), ((mkRat (347) 500), (mkRat (218963) 250000)), ((mkRat (52169) 500000), (mkRat (38441) 200000)), ((mkRat (93147) 500000), (mkRat (394971) 1000000)), ((mkRat (4167) 31250), (mkRat (12921) 62500)), ((mkRat (242943) 1000000), (mkRat (96667) 200000)), ((mkRat (9707) 25000), (mkRat (136009) 200000)), ((mkRat (240491) 1000000), (mkRat (268653) 500000)), ((mkRat (802441) 1000000), 1), ((mkRat (303497) 500000), (mkRat (216753) 250000)), ((mkRat (72807) 125000), (mkRat (878149) 1000000)), ((mkRat (924137) 1000000), 1), ((mkRat (472897) 1000000), (mkRat (33327) 40000)), ((mkRat (270407) 500000), (mkRat (787049) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage0Cut8_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage0CutBox7 bittt_node_rmmppppmmmmpppmmmpStage0CutData8 = some bittt_node_rmmppppmmmmpppmmmpStage0CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage0CutData9 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmmmmpppmmmpStage0CutBox9 : Box := [((mkRat (347) 500), (mkRat (110749) 125000)), ((mkRat (347) 500), (mkRat (218963) 250000)), ((mkRat (52169) 500000), (mkRat (38441) 200000)), ((mkRat (93147) 500000), (mkRat (394971) 1000000)), ((mkRat (4167) 31250), (mkRat (12921) 62500)), ((mkRat (242943) 1000000), (mkRat (96667) 200000)), ((mkRat (9707) 25000), (mkRat (136009) 200000)), ((mkRat (262817) 1000000), (mkRat (268653) 500000)), ((mkRat (802441) 1000000), 1), ((mkRat (303497) 500000), (mkRat (432781) 500000)), ((mkRat (72807) 125000), (mkRat (878061) 1000000)), ((mkRat (924137) 1000000), 1), ((mkRat (483593) 1000000), (mkRat (33327) 40000)), ((mkRat (270407) 500000), (mkRat (787049) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage0Cut9_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage0CutBox8 bittt_node_rmmppppmmmmpppmmmpStage0CutData9 = some bittt_node_rmmppppmmmmpppmmmpStage0CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage0CutData10 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmmmmpppmmmpStage0CutBox10 : Box := [((mkRat (347) 500), (mkRat (110749) 125000)), ((mkRat (347) 500), (mkRat (218963) 250000)), ((mkRat (52169) 500000), (mkRat (38441) 200000)), ((mkRat (93147) 500000), (mkRat (394971) 1000000)), ((mkRat (69129) 500000), (mkRat (12921) 62500)), ((mkRat (62857) 250000), (mkRat (96667) 200000)), ((mkRat (9707) 25000), (mkRat (656469) 1000000)), ((mkRat (262817) 1000000), (mkRat (523609) 1000000)), ((mkRat (802441) 1000000), 1), ((mkRat (303497) 500000), (mkRat (432781) 500000)), ((mkRat (72807) 125000), (mkRat (878061) 1000000)), ((mkRat (924137) 1000000), 1), ((mkRat (483593) 1000000), (mkRat (33327) 40000)), ((mkRat (270407) 500000), (mkRat (783113) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage0Cut10_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage0CutBox9 bittt_node_rmmppppmmmmpppmmmpStage0CutData10 = some bittt_node_rmmppppmmmmpppmmmpStage0CutBox10 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage0CutData11 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppmmmmpppmmmpStage0CutBox11 : Box := [((mkRat (347) 500), (mkRat (110749) 125000)), ((mkRat (347) 500), (mkRat (218963) 250000)), ((mkRat (52169) 500000), (mkRat (185297) 1000000)), ((mkRat (93147) 500000), (mkRat (394971) 1000000)), ((mkRat (69129) 500000), (mkRat (205129) 1000000)), ((mkRat (62857) 250000), (mkRat (472563) 1000000)), ((mkRat (49279) 125000), (mkRat (656469) 1000000)), ((mkRat (262817) 1000000), (mkRat (523609) 1000000)), ((mkRat (802441) 1000000), 1), ((mkRat (303497) 500000), (mkRat (432781) 500000)), ((mkRat (72807) 125000), (mkRat (878061) 1000000)), ((mkRat (924137) 1000000), 1), ((mkRat (487409) 1000000), (mkRat (33327) 40000)), ((mkRat (270407) 500000), (mkRat (783113) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage0Cut11_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage0CutBox10 bittt_node_rmmppppmmmmpppmmmpStage0CutData11 = some bittt_node_rmmppppmmmmpppmmmpStage0CutBox11 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage0CutData12 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppmmmmpppmmmpStage0CutBox12 : Box := [((mkRat (347) 500), (mkRat (110749) 125000)), ((mkRat (347) 500), (mkRat (218963) 250000)), ((mkRat (52169) 500000), (mkRat (185297) 1000000)), ((mkRat (93147) 500000), (mkRat (394857) 1000000)), ((mkRat (69129) 500000), (mkRat (205129) 1000000)), ((mkRat (62857) 250000), (mkRat (472563) 1000000)), ((mkRat (49279) 125000), (mkRat (656469) 1000000)), ((mkRat (262817) 1000000), (mkRat (523609) 1000000)), ((mkRat (802441) 1000000), 1), ((mkRat (303497) 500000), (mkRat (432781) 500000)), ((mkRat (72807) 125000), (mkRat (877829) 1000000)), ((mkRat (930497) 1000000), 1), ((mkRat (487409) 1000000), (mkRat (415523) 500000)), ((mkRat (273657) 500000), (mkRat (783113) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage0Cut12_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage0CutBox11 bittt_node_rmmppppmmmmpppmmmpStage0CutData12 = some bittt_node_rmmppppmmmmpppmmmpStage0CutBox12 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage0CutData13 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.updates.drop 60).take 5
def bittt_node_rmmppppmmmmpppmmmpStage0CutBox13 : Box := [((mkRat (347) 500), (mkRat (110749) 125000)), ((mkRat (347) 500), (mkRat (27071) 31250)), ((mkRat (53091) 500000), (mkRat (185297) 1000000)), ((mkRat (93147) 500000), (mkRat (394857) 1000000)), ((mkRat (69129) 500000), (mkRat (205129) 1000000)), ((mkRat (62857) 250000), (mkRat (472563) 1000000)), ((mkRat (49279) 125000), (mkRat (656469) 1000000)), ((mkRat (262817) 1000000), (mkRat (523609) 1000000)), ((mkRat (807079) 1000000), 1), ((mkRat (303497) 500000), (mkRat (865517) 1000000)), ((mkRat (59053) 100000), (mkRat (877829) 1000000)), ((mkRat (930497) 1000000), 1), ((mkRat (487409) 1000000), (mkRat (415523) 500000)), ((mkRat (273657) 500000), (mkRat (783113) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage0Cut13_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage0CutBox12 bittt_node_rmmppppmmmmpppmmmpStage0CutData13 = some bittt_node_rmmppppmmmmpppmmmpStage0CutBox13 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage0CutData14 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.updates.drop 65).take 5
def bittt_node_rmmppppmmmmpppmmmpStage0CutBox14 : Box := [((mkRat (347) 500), (mkRat (176781) 200000)), ((mkRat (347) 500), (mkRat (27071) 31250)), ((mkRat (53091) 500000), (mkRat (185297) 1000000)), ((mkRat (95259) 500000), (mkRat (394857) 1000000)), ((mkRat (69129) 500000), (mkRat (205129) 1000000)), ((mkRat (62857) 250000), (mkRat (472563) 1000000)), ((mkRat (49279) 125000), (mkRat (656469) 1000000)), ((mkRat (262817) 1000000), (mkRat (523609) 1000000)), ((mkRat (807079) 1000000), 1), ((mkRat (304673) 500000), (mkRat (864631) 1000000)), ((mkRat (59053) 100000), (mkRat (35101) 40000)), ((mkRat (930497) 1000000), 1), ((mkRat (487409) 1000000), (mkRat (415523) 500000)), ((mkRat (273657) 500000), (mkRat (783113) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage0Cut14_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage0CutBox13 bittt_node_rmmppppmmmmpppmmmpStage0CutData14 = some bittt_node_rmmppppmmmmpppmmmpStage0CutBox14 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage0CutData15 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.updates.drop 70).take 5
def bittt_node_rmmppppmmmmpppmmmpStage0CutBox15 : Box := [((mkRat (347) 500), (mkRat (176781) 200000)), ((mkRat (347) 500), (mkRat (27071) 31250)), ((mkRat (53091) 500000), (mkRat (185297) 1000000)), ((mkRat (95259) 500000), (mkRat (394857) 1000000)), ((mkRat (140901) 1000000), (mkRat (205129) 1000000)), ((mkRat (127693) 500000), (mkRat (472563) 1000000)), ((mkRat (49279) 125000), (mkRat (656469) 1000000)), ((mkRat (68001) 250000), (mkRat (128873) 250000)), ((mkRat (807079) 1000000), 1), ((mkRat (304673) 500000), (mkRat (864631) 1000000)), ((mkRat (59053) 100000), (mkRat (35101) 40000)), ((mkRat (930497) 1000000), 1), ((mkRat (122747) 250000), (mkRat (415523) 500000)), ((mkRat (273657) 500000), (mkRat (783113) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage0Cut15_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage0CutBox14 bittt_node_rmmppppmmmmpppmmmpStage0CutData15 = some bittt_node_rmmppppmmmmpppmmmpStage0CutBox15 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage0CutData16 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.updates.drop 75).take 5
def bittt_node_rmmppppmmmmpppmmmpStage0CutBox16 : Box := [((mkRat (347) 500), (mkRat (176781) 200000)), ((mkRat (347) 500), (mkRat (27071) 31250)), ((mkRat (53091) 500000), (mkRat (45417) 250000)), ((mkRat (95259) 500000), (mkRat (394857) 1000000)), ((mkRat (140901) 1000000), (mkRat (205129) 1000000)), ((mkRat (127693) 500000), (mkRat (467963) 1000000)), ((mkRat (99273) 250000), (mkRat (322523) 500000)), ((mkRat (68001) 250000), (mkRat (128873) 250000)), ((mkRat (807079) 1000000), 1), ((mkRat (304673) 500000), (mkRat (864631) 1000000)), ((mkRat (59053) 100000), (mkRat (35101) 40000)), ((mkRat (930497) 1000000), 1), ((mkRat (122747) 250000), (mkRat (415523) 500000)), ((mkRat (273657) 500000), (mkRat (390721) 500000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage0Cut16_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage0CutBox15 bittt_node_rmmppppmmmmpppmmmpStage0CutData16 = some bittt_node_rmmppppmmmmpppmmmpStage0CutBox16 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage0CutData17 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.updates.drop 80).take 5
def bittt_node_rmmppppmmmmpppmmmpStage0CutBox17 : Box := [((mkRat (347) 500), (mkRat (176781) 200000)), ((mkRat (347) 500), (mkRat (27071) 31250)), ((mkRat (53091) 500000), (mkRat (45417) 250000)), ((mkRat (95259) 500000), (mkRat (393609) 1000000)), ((mkRat (140901) 1000000), (mkRat (203111) 1000000)), ((mkRat (127693) 500000), (mkRat (467963) 1000000)), ((mkRat (99273) 250000), (mkRat (322523) 500000)), ((mkRat (68001) 250000), (mkRat (128873) 250000)), ((mkRat (807079) 1000000), 1), ((mkRat (304673) 500000), (mkRat (864631) 1000000)), ((mkRat (59053) 100000), (mkRat (35101) 40000)), ((mkRat (37411) 40000), 1), ((mkRat (122747) 250000), (mkRat (414839) 500000)), ((mkRat (551301) 1000000), (mkRat (390721) 500000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage0Cut17_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage0CutBox16 bittt_node_rmmppppmmmmpppmmmpStage0CutData17 = some bittt_node_rmmppppmmmmpppmmmpStage0CutBox17 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage0CutData18 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.updates.drop 85).take 2
def bittt_node_rmmppppmmmmpppmmmpStage0CutBox18 : Box := [((mkRat (347) 500), (mkRat (176781) 200000)), ((mkRat (347) 500), (mkRat (27071) 31250)), ((mkRat (53091) 500000), (mkRat (45417) 250000)), ((mkRat (95259) 500000), (mkRat (393609) 1000000)), ((mkRat (140901) 1000000), (mkRat (203111) 1000000)), ((mkRat (127693) 500000), (mkRat (467963) 1000000)), ((mkRat (99273) 250000), (mkRat (322523) 500000)), ((mkRat (68001) 250000), (mkRat (128873) 250000)), ((mkRat (807079) 1000000), 1), ((mkRat (304673) 500000), (mkRat (864603) 1000000)), ((mkRat (59053) 100000), (mkRat (438691) 500000)), ((mkRat (37411) 40000), 1), ((mkRat (122747) 250000), (mkRat (414839) 500000)), ((mkRat (551301) 1000000), (mkRat (390721) 500000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage0Cut18_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage0CutBox17 bittt_node_rmmppppmmmmpppmmmpStage0CutData18 = some bittt_node_rmmppppmmmmpppmmmpStage0CutBox18 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage0Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.updates = some bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppmmmpStage0CutData1 ++ (bittt_node_rmmppppmmmmpppmmmpStage0CutData2 ++ (bittt_node_rmmppppmmmmpppmmmpStage0CutData3 ++ (bittt_node_rmmppppmmmmpppmmmpStage0CutData4 ++ (bittt_node_rmmppppmmmmpppmmmpStage0CutData5 ++ (bittt_node_rmmppppmmmmpppmmmpStage0CutData6 ++ (bittt_node_rmmppppmmmmpppmmmpStage0CutData7 ++ (bittt_node_rmmppppmmmmpppmmmpStage0CutData8 ++ (bittt_node_rmmppppmmmmpppmmmpStage0CutData9 ++ (bittt_node_rmmppppmmmmpppmmmpStage0CutData10 ++ (bittt_node_rmmppppmmmmpppmmmpStage0CutData11 ++ (bittt_node_rmmppppmmmmpppmmmpStage0CutData12 ++ (bittt_node_rmmppppmmmmpppmmmpStage0CutData13 ++ (bittt_node_rmmppppmmmmpppmmmpStage0CutData14 ++ (bittt_node_rmmppppmmmmpppmmmpStage0CutData15 ++ (bittt_node_rmmppppmmmmpppmmmpStage0CutData16 ++ (bittt_node_rmmppppmmmmpppmmmpStage0CutData17 ++ (bittt_node_rmmppppmmmmpppmmmpStage0CutData18)))))))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppmmmpStage0CutBox18 = bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage0Input updates = some bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage0Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage0Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage0Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage0Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage0Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage0Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage0Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage0Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage0Cut9_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage0Cut10_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage0Cut11_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage0Cut12_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage0Cut13_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage0Cut14_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage0Cut15_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage0Cut16_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage0Cut17_checked (bittt_node_rmmppppmmmmpppmmmpStage0Cut18_checked)))))))))))))))))))

theorem bittt_node_rmmppppmmmmpppmmmpStage0Coordinate_checked :
    bittt_node_rmmppppmmmmpppmmmpStage0.coordinate.check .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input bittt_node_rmmppppmmmmpppmmmpStage0Facts5 bittt_node_rmmppppmmmmpppmmmpStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmmmpStage0Factors_checked bittt_node_rmmppppmmmmpppmmmpStage0Cuts_checked

theorem bittt_node_rmmppppmmmmpppmmmpStage0_checked : bittt_node_rmmppppmmmmpppmmmpStage0.check .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmmmpStage0Signs_checked bittt_node_rmmppppmmmmpppmmmpStage0Area_checked (bittt_node_rmmppppmmmmpppmmmpStage0Records_eq ▸ bittt_node_rmmppppmmmmpppmmmpStage0Coordinate_checked)

def bittt_node_rmmppppmmmmpppmmmpStage1Input : Box := [((mkRat (347) 500), (mkRat (176781) 200000)), ((mkRat (347) 500), (mkRat (27071) 31250)), ((mkRat (53091) 500000), (mkRat (45417) 250000)), ((mkRat (95259) 500000), (mkRat (393609) 1000000)), ((mkRat (140901) 1000000), (mkRat (203111) 1000000)), ((mkRat (127693) 500000), (mkRat (467963) 1000000)), ((mkRat (99273) 250000), (mkRat (322523) 500000)), ((mkRat (68001) 250000), (mkRat (128873) 250000)), ((mkRat (807079) 1000000), 1), ((mkRat (304673) 500000), (mkRat (864603) 1000000)), ((mkRat (59053) 100000), (mkRat (438691) 500000)), ((mkRat (37411) 40000), 1), ((mkRat (122747) 250000), (mkRat (414839) 500000)), ((mkRat (551301) 1000000), (mkRat (390721) 500000))]

def bittt_node_rmmppppmmmmpppmmmpStage1Facts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))

def bittt_node_rmmppppmmmmpppmmmpStage1SignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmmpStage1.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmmpStage1Facts1 : List SFact := bittt_node_rmmppppmmmmpppmmmpStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmpStage1Facts0
theorem bittt_node_rmmppppmmmmpppmmmpStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts0 bittt_node_rmmppppmmmmpppmmmpStage1SignData1 = some bittt_node_rmmppppmmmmpppmmmpStage1Facts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage1SignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmmpStage1.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmmpStage1Facts2 : List SFact := bittt_node_rmmppppmmmmpppmmmpStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmpStage1Facts1
theorem bittt_node_rmmppppmmmmpppmmmpStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts1 bittt_node_rmmppppmmmmpppmmmpStage1SignData2 = some bittt_node_rmmppppmmmmpppmmmpStage1Facts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage1SignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmmpStage1.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmmpStage1Facts3 : List SFact := bittt_node_rmmppppmmmmpppmmmpStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmpStage1Facts2
theorem bittt_node_rmmppppmmmmpppmmmpStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts2 bittt_node_rmmppppmmmmpppmmmpStage1SignData3 = some bittt_node_rmmppppmmmmpppmmmpStage1Facts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage1SignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmmpStage1.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmmpStage1Facts4 : List SFact := bittt_node_rmmppppmmmmpppmmmpStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmpStage1Facts3
theorem bittt_node_rmmppppmmmmpppmmmpStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts3 bittt_node_rmmppppmmmmpppmmmpStage1SignData4 = some bittt_node_rmmppppmmmmpppmmmpStage1Facts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage1SignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmmpStage1.signs.drop 32).take 7
def bittt_node_rmmppppmmmmpppmmmpStage1Facts5 : List SFact := bittt_node_rmmppppmmmmpppmmmpStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmpStage1Facts4
theorem bittt_node_rmmppppmmmmpppmmmpStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts4 bittt_node_rmmppppmmmmpppmmmpStage1SignData5 = some bittt_node_rmmppppmmmmpppmmmpStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Signs_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts0 bittt_node_rmmppppmmmmpppmmmpStage1.signs = some bittt_node_rmmppppmmmmpppmmmpStage1Facts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmmpStage1SignData1 ++ (bittt_node_rmmppppmmmmpppmmmpStage1SignData2 ++ (bittt_node_rmmppppmmmmpppmmmpStage1SignData3 ++ (bittt_node_rmmppppmmmmpppmmmpStage1SignData4 ++ (bittt_node_rmmppppmmmmpppmmmpStage1SignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmmpStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts0 steps = some bittt_node_rmmppppmmmmpppmmmpStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmmpStage1Signs1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmpStage1Signs2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmpStage1Signs3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmpStage1Signs4_checked (bittt_node_rmmppppmmmmpppmmmpStage1Signs5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmmpStage1Seeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Seeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Seeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Seeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Seeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Seeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Seeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Seeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Seeds8_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage1.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Seeds9_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage1.area.seeds (72,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Seeds10_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage1.area.seeds (80,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Seeds_checked : bittt_node_rmmppppmmmmpppmmmpStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 8), (80, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmpStage1Seeds0_checked, bittt_node_rmmppppmmmmpppmmmpStage1Seeds1_checked, bittt_node_rmmppppmmmmpppmmmpStage1Seeds2_checked, bittt_node_rmmppppmmmmpppmmmpStage1Seeds3_checked, bittt_node_rmmppppmmmmpppmmmpStage1Seeds4_checked, bittt_node_rmmppppmmmmpppmmmpStage1Seeds5_checked, bittt_node_rmmppppmmmmpppmmmpStage1Seeds6_checked, bittt_node_rmmppppmmmmpppmmmpStage1Seeds7_checked, bittt_node_rmmppppmmmmpppmmmpStage1Seeds8_checked, bittt_node_rmmppppmmmmpppmmmpStage1Seeds9_checked, bittt_node_rmmppppmmmmpppmmmpStage1Seeds10_checked]

def bittt_node_rmmppppmmmmpppmmmpStage1Records : Array Endpoint := #[⟨12, true, ((mkRat (120409) 250000))⟩,
    ⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (33054873) 250000000))⟩,
    ⟨15, true, ((mkRat (48892647) 500000000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (42593209) 125000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨28, true, ((mkRat (12981617) 20000000))⟩,
    ⟨34, true, ((mkRat (232123460047) 250000000000))⟩,
    ⟨37, true, ((mkRat (213839) 500000))⟩,
    ⟨38, true, ((mkRat (96985345853) 125000000000))⟩,
    ⟨39, true, ((mkRat (50071882137) 125000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨134, true, ((mkRat (124941894383) 500000000000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (58144851837) 500000000000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (3076353093) 25000000000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (279) 1000))⟩,
    ⟨257, true, ((mkRat (41000005261) 125000000000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (10485463119) 25000000000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (18830177971) 200000000000))⟩,
    ⟨459, true, ((mkRat (93444092907) 1000000000000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (176781) 200000))⟩,
    ⟨15, false, ((mkRat (35906165691) 200000000000))⟩,
    ⟨17, false, ((mkRat (176781) 200000))⟩,
    ⟨23, false, ((mkRat (1229483607) 7812500000))⟩,
    ⟨24, false, ((mkRat (27071) 31250))⟩,
    ⟨27, false, ((mkRat (23405667813) 31250000000))⟩,
    ⟨28, false, ((mkRat (27071) 31250))⟩,
    ⟨34, false, ((mkRat (244942604431) 250000000000))⟩,
    ⟨35, false, ((mkRat (226500925009) 500000000000))⟩,
    ⟨37, false, ((mkRat (389452868811) 500000000000))⟩,
    ⟨38, false, ((mkRat (46864817177) 50000000000))⟩,
    ⟨47, false, ((mkRat (220977154693) 250000000000))⟩,
    ⟨48, false, ((mkRat (13983905551) 20000000000))⟩,
    ⟨123, false, ((mkRat (198276261) 500000000))⟩,
    ⟨124, false, ((mkRat (269121939) 500000000))⟩,
    ⟨128, false, ((mkRat (17521843691) 20000000000))⟩,
    ⟨134, false, ((mkRat (268685227581) 500000000000))⟩,
    ⟨137, false, ((mkRat (758421) 1000000))⟩,
    ⟨145, false, ((mkRat (33871363327) 125000000000))⟩,
    ⟨157, false, ((mkRat (312899664449) 500000000000))⟩,
    ⟨238, false, ((mkRat (8119929699) 25000000000))⟩,
    ⟨248, false, ((mkRat (42929) 62500))⟩,
    ⟨358, false, ((mkRat (74958305391) 100000000000))⟩,
    ⟨359, false, ((mkRat (138675616763) 250000000000))⟩,
    ⟨457, false, ((mkRat (311067354733) 500000000000))⟩,
    ⟨16, true, ((mkRat (56757) 200000))⟩,
    ⟨46, true, ((mkRat (5603) 20000))⟩,
    ⟨49, true, ((mkRat (69861) 250000))⟩,
    ⟨124, true, ((mkRat (302289) 1000000))⟩,
    ⟨146, false, ((mkRat (88061) 250000))⟩,
    ⟨25, true, ((mkRat (178643) 1000000))⟩,
    ⟨35, true, ((mkRat (226699) 1000000))⟩,
    ⟨57, true, ((mkRat (64709) 500000))⟩,
    ⟨26, true, ((mkRat (203131) 1000000))⟩,
    ⟨267, true, ((mkRat (84059) 500000))⟩,
    ⟨234, true, ((mkRat (98699) 500000))⟩,
    ⟨137, true, ((mkRat (3067) 10000))⟩,
    ⟨357, true, ((mkRat (339157) 1000000))⟩,
    ⟨147, true, ((mkRat (21979) 200000))⟩,
    ⟨458, true, ((mkRat (228581) 1000000))⟩,
    ⟨459, true, ((mkRat (143383) 1000000))⟩,
    ⟨279, true, ((mkRat (151879) 1000000))⟩,
    ⟨379, true, ((mkRat (4799) 50000))⟩,
    ⟨36, true, ((mkRat (3547) 20000))⟩,
    ⟨146, true, ((mkRat (5247) 25000))⟩,
    ⟨156, true, ((mkRat (65813) 500000))⟩,
    ⟨346, true, ((mkRat (163787) 1000000))⟩,
    ⟨456, true, ((mkRat (80077) 500000))⟩,
    ⟨169, true, ((mkRat (13927) 100000))⟩,
    ⟨369, true, ((mkRat (94887) 1000000))⟩,
    ⟨249, true, ((mkRat (32679) 250000))⟩,
    ⟨256, true, ((mkRat (99813) 1000000))⟩,
    ⟨258, true, ((mkRat (266007) 500000))⟩,
    ⟨79, true, ((mkRat (136297) 1000000))⟩,
    ⟨16, true, ((mkRat (322411) 1000000))⟩,
    ⟨19, false, ((mkRat (40913) 62500))⟩,
    ⟨345, false, ((mkRat (82509) 125000))⟩,
    ⟨46, true, ((mkRat (173077) 500000))⟩,
    ⟨48, true, ((mkRat (414581) 1000000))⟩,
    ⟨49, true, ((mkRat (329383) 1000000))⟩,
    ⟨78, true, ((mkRat (322297) 1000000))⟩,
    ⟨137, true, ((mkRat (390447) 1000000))⟩,
    ⟨124, true, ((mkRat (9897) 25000))⟩,
    ⟨135, true, ((mkRat (158813) 500000))⟩,
    ⟨167, true, ((mkRat (32527) 100000))⟩,
    ⟨245, true, ((mkRat (352967) 1000000))⟩,
    ⟨247, true, ((mkRat (75119) 200000))⟩,
    ⟨259, true, ((mkRat (285813) 1000000))⟩,
    ⟨347, true, ((mkRat (14099) 50000))⟩,
    ⟨359, true, ((mkRat (280887) 1000000))⟩,
    ⟨159, true, ((mkRat (145399) 1000000))⟩,
    ⟨178, true, ((mkRat (108327) 1000000))⟩,
    ⟨458, true, ((mkRat (45827) 200000))⟩,
    ⟨459, true, ((mkRat (88971) 500000))⟩,
    ⟨239, true, ((mkRat (1521) 12500))⟩,
    ⟨489, true, ((mkRat (25367) 200000))⟩,
    ⟨235, true, ((mkRat (123709) 1000000))⟩,
    ⟨567, true, ((mkRat (62999) 500000))⟩,
    ⟨145, true, ((mkRat (96373) 1000000))⟩,
    ⟨346, true, ((mkRat (89279) 500000))⟩,
    ⟨367, true, ((mkRat (173243) 1000000))⟩,
    ⟨369, true, ((mkRat (3437) 25000))⟩,
    ⟨569, true, ((mkRat (116941) 1000000))⟩,
    ⟨245, false, ((mkRat (564871) 1000000))⟩,
    ⟨568, true, ((mkRat (51777) 250000))⟩,
    ⟨57, true, ((mkRat (135177) 1000000))⟩,
    ⟨157, false, ((mkRat (619743) 1000000))⟩,
    ⟨258, false, ((mkRat (727187) 1000000))⟩,
    ⟨267, true, ((mkRat (184809) 1000000))⟩,
    ⟨367, true, ((mkRat (88523) 500000))⟩,
    ⟨19, false, ((mkRat (129113) 200000))⟩,
    ⟨239, true, ((mkRat (125519) 1000000))⟩,
    ⟨368, true, ((mkRat (24461) 100000))⟩,
    ⟨36, true, ((mkRat (192143) 1000000))⟩,
    ⟨46, true, ((mkRat (363743) 1000000))⟩,
    ⟨256, true, ((mkRat (50093) 500000))⟩,
    ⟨149, true, ((mkRat (56441) 500000))⟩,
    ⟨69, true, ((mkRat (4171) 31250))⟩,
    ⟨134, true, ((mkRat (137963) 500000))⟩,
    ⟨37, true, ((mkRat (462189) 1000000))⟩,
    ⟨39, true, ((mkRat (92619) 200000))⟩,
    ⟨48, true, ((mkRat (83027) 200000))⟩,
    ⟨49, true, ((mkRat (181971) 500000))⟩,
    ⟨257, true, ((mkRat (410993) 1000000))⟩,
    ⟨345, true, ((mkRat (13491) 31250))⟩,
    ⟨348, true, ((mkRat (62567) 200000))⟩,
    ⟨357, true, ((mkRat (99011) 250000))⟩,
    ⟨359, true, ((mkRat (347421) 1000000))⟩,
    ⟨147, true, ((mkRat (6131) 50000))⟩,
    ⟨139, true, ((mkRat (49073) 250000))⟩,
    ⟨346, true, ((mkRat (91283) 500000))⟩,
    ⟨458, true, ((mkRat (46221) 200000))⟩,
    ⟨178, true, ((mkRat (117729) 1000000))⟩,
    ⟨279, true, ((mkRat (165817) 1000000))⟩,
    ⟨379, true, ((mkRat (59011) 500000))⟩,
    ⟨159, true, ((mkRat (367) 2000))⟩,
    ⟨146, true, ((mkRat (221501) 1000000))⟩,
    ⟨156, true, ((mkRat (68463) 500000))⟩,
    ⟨456, true, ((mkRat (166091) 1000000))⟩,
    ⟨249, true, ((mkRat (69791) 500000))⟩,
    ⟨459, true, ((mkRat (11279) 62500))⟩,
    ⟨169, true, ((mkRat (84921) 500000))⟩,
    ⟨256, true, ((mkRat (100377) 1000000))⟩,
    ⟨258, true, ((mkRat (266127) 500000))⟩,
    ⟨79, true, ((mkRat (17379) 125000))⟩,
    ⟨16, true, ((mkRat (327711) 1000000))⟩,
    ⟨19, true, ((mkRat (74857) 200000))⟩,
    ⟨48, true, ((mkRat (83421) 200000))⟩,
    ⟨49, true, ((mkRat (5726) 15625))⟩,
    ⟨78, true, ((mkRat (40629) 125000))⟩,
    ⟨124, true, ((mkRat (407501) 1000000))⟩,
    ⟨135, true, ((mkRat (161463) 500000))⟩,
    ⟨137, true, ((mkRat (203657) 500000))⟩,
    ⟨167, true, ((mkRat (177921) 500000))⟩,
    ⟨245, true, ((mkRat (89867) 250000))⟩,
    ⟨247, true, ((mkRat (398399) 1000000))⟩,
    ⟨345, true, ((mkRat (441657) 1000000))⟩,
    ⟨347, true, ((mkRat (152011) 500000))⟩,
    ⟨458, true, ((mkRat (14733) 62500))⟩,
    ⟨459, true, ((mkRat (99003) 500000))⟩,
    ⟨489, true, ((mkRat (1271) 10000))⟩,
    ⟨235, true, ((mkRat (1559) 12500))⟩,
    ⟨567, true, ((mkRat (8179) 62500))⟩,
    ⟨145, true, ((mkRat (98613) 1000000))⟩,
    ⟨367, true, ((mkRat (182117) 1000000))⟩,
    ⟨369, true, ((mkRat (73193) 500000))⟩,
    ⟨35, false, ((mkRat (222557) 500000))⟩,
    ⟨568, true, ((mkRat (210641) 1000000))⟩,
    ⟨569, true, ((mkRat (123377) 1000000))⟩,
    ⟨57, true, ((mkRat (135541) 1000000))⟩,
    ⟨157, false, ((mkRat (771) 1250))⟩,
    ⟨267, true, ((mkRat (188749) 1000000))⟩,
    ⟨367, true, ((mkRat (183769) 1000000))⟩,
    ⟨19, false, ((mkRat (161107) 250000))⟩,
    ⟨239, true, ((mkRat (125827) 1000000))⟩,
    ⟨379, true, ((mkRat (15141) 125000))⟩,
    ⟨368, true, ((mkRat (125389) 500000))⟩,
    ⟨36, true, ((mkRat (2419) 12500))⟩,
    ⟨46, true, ((mkRat (183997) 500000))⟩,
    ⟨256, true, ((mkRat (101083) 1000000))⟩,
    ⟨149, true, ((mkRat (116391) 1000000))⟩,
    ⟨69, true, ((mkRat (134107) 1000000))⟩,
    ⟨134, true, ((mkRat (142013) 500000))⟩,
    ⟨37, true, ((mkRat (470289) 1000000))⟩,
    ⟨39, true, ((mkRat (474013) 1000000))⟩,
    ⟨48, true, ((mkRat (13179) 31250))⟩,
    ⟨49, true, ((mkRat (192003) 500000))⟩,
    ⟨137, true, ((mkRat (20521) 50000))⟩,
    ⟨257, true, ((mkRat (52587) 125000))⟩,
    ⟨348, true, ((mkRat (3131) 10000))⟩,
    ⟨357, true, ((mkRat (407633) 1000000))⟩,
    ⟨359, true, ((mkRat (362763) 1000000))⟩,
    ⟨147, true, ((mkRat (12843) 100000))⟩,
    ⟨139, true, ((mkRat (101643) 500000))⟩,
    ⟨346, true, ((mkRat (91767) 500000))⟩,
    ⟨248, true, ((mkRat (38343) 125000))⟩,
    ⟨249, true, ((mkRat (143241) 1000000))⟩,
    ⟨458, true, ((mkRat (118639) 500000))⟩,
    ⟨178, true, ((mkRat (24049) 200000))⟩,
    ⟨279, true, ((mkRat (168071) 1000000))⟩,
    ⟨379, true, ((mkRat (7709) 62500))⟩,
    ⟨159, true, ((mkRat (3044) 15625))⟩,
    ⟨146, true, ((mkRat (6967) 31250))⟩,
    ⟨156, true, ((mkRat (68801) 500000))⟩,
    ⟨456, true, ((mkRat (167533) 1000000))⟩,
    ⟨169, true, ((mkRat (21927) 125000))⟩,
    ⟨345, true, ((mkRat (112277) 250000))⟩,
    ⟨258, true, ((mkRat (532839) 1000000))⟩,
    ⟨79, true, ((mkRat (34923) 250000))⟩,
    ⟨479, true, ((mkRat (4683) 50000))⟩,
    ⟨16, true, ((mkRat (328387) 1000000))⟩,
    ⟨19, true, ((mkRat (385601) 1000000))⟩,
    ⟨35, false, ((mkRat (437663) 1000000))⟩,
    ⟨48, true, ((mkRat (211639) 500000))⟩,
    ⟨78, true, ((mkRat (81423) 250000))⟩,
    ⟨124, true, ((mkRat (25559) 62500))⟩,
    ⟨135, true, ((mkRat (161801) 500000))⟩,
    ⟨137, true, ((mkRat (41963) 100000))⟩,
    ⟨167, true, ((mkRat (45177) 125000))⟩,
    ⟨245, true, ((mkRat (22601) 62500))⟩,
    ⟨247, true, ((mkRat (101243) 250000))⟩,
    ⟨347, true, ((mkRat (77501) 250000))⟩,
    ⟨458, true, ((mkRat (47653) 200000))⟩,
    ⟨459, true, ((mkRat (205537) 1000000))⟩,
    ⟨489, true, ((mkRat (511) 4000))⟩,
    ⟨235, true, ((mkRat (124823) 1000000))⟩,
    ⟨567, true, ((mkRat (16467) 125000))⟩,
    ⟨145, true, ((mkRat (12387) 125000))⟩,
    ⟨367, true, ((mkRat (184389) 1000000))⟩,
    ⟨369, true, ((mkRat (147849) 1000000))⟩,
    ⟨568, true, ((mkRat (21097) 100000))⟩,
    ⟨569, true, ((mkRat (125209) 1000000))⟩,
    ⟨57, true, ((mkRat (135629) 1000000))⟩,
    ⟨157, false, ((mkRat (615693) 1000000))⟩,
    ⟨267, true, ((mkRat (47471) 250000))⟩,
    ⟨367, true, ((mkRat (186931) 1000000))⟩,
    ⟨19, false, ((mkRat (643997) 1000000))⟩,
    ⟨239, true, ((mkRat (62951) 500000))⟩,
    ⟨379, true, ((mkRat (124957) 1000000))⟩,
    ⟨368, true, ((mkRat (125531) 500000))⟩,
    ⟨36, true, ((mkRat (48463) 250000))⟩,
    ⟨46, true, ((mkRat (184563) 500000))⟩,
    ⟨256, true, ((mkRat (2531) 25000))⟩,
    ⟨149, true, ((mkRat (7341) 62500))⟩,
    ⟨69, true, ((mkRat (33569) 250000))⟩,
    ⟨134, true, ((mkRat (35629) 125000))⟩,
    ⟨39, true, ((mkRat (475977) 1000000))⟩,
    ⟨48, true, ((mkRat (84853) 200000))⟩,
    ⟨49, true, ((mkRat (391537) 1000000))⟩,
    ⟨137, true, ((mkRat (421243) 1000000))⟩,
    ⟨257, true, ((mkRat (21143) 50000))⟩,
    ⟨348, true, ((mkRat (251) 800))⟩,
    ⟨357, true, ((mkRat (411667) 1000000))⟩,
    ⟨359, true, ((mkRat (183029) 500000))⟩,
    ⟨147, true, ((mkRat (64899) 500000))⟩,
    ⟨139, true, ((mkRat (25543) 125000))⟩,
    ⟨346, true, ((mkRat (11487) 62500))⟩,
    ⟨248, true, ((mkRat (76929) 250000))⟩,
    ⟨249, true, ((mkRat (144759) 1000000))⟩,
    ⟨458, true, ((mkRat (242901) 1000000))⟩,
    ⟨178, true, ((mkRat (24169) 200000))⟩,
    ⟨279, true, ((mkRat (1687) 10000))⟩,
    ⟨379, true, ((mkRat (12581) 100000))⟩,
    ⟨159, true, ((mkRat (198113) 1000000))⟩,
    ⟨146, true, ((mkRat (55781) 250000))⟩,
    ⟨156, true, ((mkRat (137693) 1000000))⟩,
    ⟨456, true, ((mkRat (21061) 125000))⟩,
    ⟨134, true, ((mkRat (57043) 200000))⟩,
    ⟨169, true, ((mkRat (176729) 1000000))⟩,
    ⟨345, true, ((mkRat (225429) 500000))⟩,
    ⟨258, true, ((mkRat (533373) 1000000))⟩,
    ⟨79, true, ((mkRat (69999) 500000))⟩,
    ⟨479, true, ((mkRat (93983) 1000000))⟩,
    ⟨16, true, ((mkRat (164239) 500000))⟩,
    ⟨19, true, ((mkRat (194449) 500000))⟩,
    ⟨35, false, ((mkRat (435913) 1000000))⟩,
    ⟨48, true, ((mkRat (428901) 1000000))⟩,
    ⟨78, true, ((mkRat (162999) 500000))⟩,
    ⟨124, true, ((mkRat (102281) 250000))⟩,
    ⟨135, true, ((mkRat (323693) 1000000))⟩,
    ⟨137, true, ((mkRat (211577) 500000))⟩,
    ⟨167, true, ((mkRat (362729) 1000000))⟩,
    ⟨245, true, ((mkRat (45341) 125000))⟩,
    ⟨247, true, ((mkRat (203721) 500000))⟩,
    ⟨347, true, ((mkRat (312793) 1000000))⟩,
    ⟨459, true, ((mkRat (104299) 500000))⟩,
    ⟨489, true, ((mkRat (128341) 1000000))⟩,
    ⟨235, true, ((mkRat (15607) 125000))⟩,
    ⟨567, true, ((mkRat (131951) 1000000))⟩,
    ⟨145, true, ((mkRat (19857) 200000))⟩,
    ⟨369, true, ((mkRat (74067) 500000))⟩,
    ⟨568, true, ((mkRat (211049) 1000000))⟩,
    ⟨569, true, ((mkRat (62801) 500000))⟩,
    ⟨57, true, ((mkRat (135669) 1000000))⟩,
    ⟨157, false, ((mkRat (615431) 1000000))⟩,
    ⟨267, true, ((mkRat (190311) 1000000))⟩,
    ⟨367, true, ((mkRat (94011) 500000))⟩,
    ⟨19, false, ((mkRat (128779) 200000))⟩,
    ⟨239, true, ((mkRat (125921) 1000000))⟩,
    ⟨379, true, ((mkRat (15769) 125000))⟩,
    ⟨368, true, ((mkRat (7851) 31250))⟩,
    ⟨36, true, ((mkRat (193941) 1000000))⟩,
    ⟨46, true, ((mkRat (46239) 125000))⟩,
    ⟨256, true, ((mkRat (6333) 62500))⟩,
    ⟨149, true, ((mkRat (117627) 1000000))⟩,
    ⟨69, true, ((mkRat (67197) 500000))⟩,
    ⟨39, true, ((mkRat (476469) 1000000))⟩,
    ⟨49, true, ((mkRat (197299) 500000))⟩,
    ⟨137, true, ((mkRat (52937) 125000))⟩,
    ⟨257, true, ((mkRat (42359) 100000))⟩,
    ⟨348, true, ((mkRat (314341) 1000000))⟩,
    ⟨357, true, ((mkRat (412973) 1000000))⟩,
    ⟨359, true, ((mkRat (22921) 62500))⟩,
    ⟨147, true, ((mkRat (130103) 1000000))⟩,
    ⟨139, true, ((mkRat (6393) 31250))⟩,
    ⟨346, true, ((mkRat (45993) 250000))⟩,
    ⟨248, true, ((mkRat (309069) 1000000))⟩,
    ⟨249, true, ((mkRat (1163) 8000))⟩,
    ⟨458, true, ((mkRat (977) 4000))⟩,
    ⟨178, true, ((mkRat (60501) 500000))⟩,
    ⟨279, true, ((mkRat (168883) 1000000))⟩,
    ⟨379, true, ((mkRat (126401) 1000000))⟩,
    ⟨159, true, ((mkRat (7971) 40000))⟩,
    ⟨146, true, ((mkRat (111573) 500000))⟩,
    ⟨156, true, ((mkRat (137709) 1000000))⟩,
    ⟨456, true, ((mkRat (84369) 500000))⟩,
    ⟨134, true, ((mkRat (285391) 1000000))⟩,
    ⟨169, true, ((mkRat (177151) 1000000))⟩,
    ⟨345, true, ((mkRat (90307) 200000))⟩,
    ⟨258, true, ((mkRat (533501) 1000000))⟩,
    ⟨79, true, ((mkRat (140071) 1000000))⟩,
    ⟨479, true, ((mkRat (18833) 200000))⟩,
    ⟨16, true, ((mkRat (164247) 500000))⟩,
    ⟨19, true, ((mkRat (19503) 50000))⟩,
    ⟨35, false, ((mkRat (108809) 250000))⟩,
    ⟨48, true, ((mkRat (1721) 4000))⟩,
    ⟨78, true, ((mkRat (326071) 1000000))⟩,
    ⟨124, true, ((mkRat (204573) 500000))⟩,
    ⟨135, true, ((mkRat (323709) 1000000))⟩,
    ⟨137, true, ((mkRat (423977) 1000000))⟩,
    ⟨167, true, ((mkRat (363151) 1000000))⟩,
    ⟨245, true, ((mkRat (181533) 500000))⟩,
    ⟨247, true, ((mkRat (408423) 1000000))⟩,
    ⟨347, true, ((mkRat (156783) 500000))⟩,
    ⟨459, true, ((mkRat (209769) 1000000))⟩,
    ⟨489, true, ((mkRat (128483) 1000000))⟩,
    ⟨235, true, ((mkRat (1951) 15625))⟩,
    ⟨567, true, ((mkRat (66009) 500000))⟩,
    ⟨145, true, ((mkRat (99339) 1000000))⟩,
    ⟨369, true, ((mkRat (5929) 40000))⟩,
    ⟨568, true, ((mkRat (21107) 100000))⟩,
    ⟨569, true, ((mkRat (125683) 1000000))⟩,
    ⟨57, true, ((mkRat (135679) 1000000))⟩,
    ⟨157, false, ((mkRat (61537) 100000))⟩,
    ⟨267, true, ((mkRat (190481) 1000000))⟩,
    ⟨367, true, ((mkRat (188297) 1000000))⟩,
    ⟨19, false, ((mkRat (643871) 1000000))⟩,
    ⟨239, true, ((mkRat (5037) 40000))⟩,
    ⟨379, true, ((mkRat (126487) 1000000))⟩,
    ⟨368, true, ((mkRat (251367) 1000000))⟩,
    ⟨36, true, ((mkRat (194003) 1000000))⟩,
    ⟨46, true, ((mkRat (370103) 1000000))⟩,
    ⟨256, true, ((mkRat (2027) 20000))⟩,
    ⟨149, true, ((mkRat (14707) 125000))⟩,
    ⟨69, true, ((mkRat (67211) 500000))⟩,
    ⟨39, true, ((mkRat (9533) 20000))⟩,
    ⟨49, true, ((mkRat (395769) 1000000))⟩,
    ⟨137, true, ((mkRat (424063) 1000000))⟩,
    ⟨257, true, ((mkRat (423849) 1000000))⟩,
    ⟨348, true, ((mkRat (314483) 1000000))⟩,
    ⟨357, true, ((mkRat (82663) 200000))⟩,
    ⟨359, true, ((mkRat (91727) 250000))⟩,
    ⟨147, true, ((mkRat (130179) 1000000))⟩,
    ⟨139, true, ((mkRat (102357) 500000))⟩,
    ⟨346, true, ((mkRat (36803) 200000))⟩,
    ⟨248, true, ((mkRat (309441) 1000000))⟩,
    ⟨249, true, ((mkRat (145611) 1000000))⟩,
    ⟨458, true, ((mkRat (122387) 500000))⟩,
    ⟨178, true, ((mkRat (121041) 1000000))⟩,
    ⟨279, true, ((mkRat (84469) 500000))⟩,
    ⟨379, true, ((mkRat (126551) 1000000))⟩,
    ⟨159, true, ((mkRat (24963) 125000))⟩,
    ⟨146, true, ((mkRat (223149) 1000000))⟩,
    ⟨156, true, ((mkRat (8607) 62500))⟩,
    ⟨456, true, ((mkRat (42207) 250000))⟩,
    ⟨134, true, ((mkRat (285413) 1000000))⟩,
    ⟨169, true, ((mkRat (177307) 1000000))⟩,
    ⟨345, true, ((mkRat (451697) 1000000))⟩,
    ⟨258, true, ((mkRat (533551) 1000000))⟩,
    ⟨79, true, ((mkRat (14009) 100000))⟩,
    ⟨479, true, ((mkRat (94213) 1000000))⟩,
    ⟨16, true, ((mkRat (328497) 1000000))⟩,
    ⟨19, true, ((mkRat (390489) 1000000))⟩,
    ⟨35, false, ((mkRat (217537) 500000))⟩,
    ⟨48, true, ((mkRat (215387) 500000))⟩,
    ⟨78, true, ((mkRat (32609) 100000))⟩,
    ⟨124, true, ((mkRat (409149) 1000000))⟩,
    ⟨135, true, ((mkRat (5058) 15625))⟩,
    ⟨137, true, ((mkRat (84853) 200000))⟩,
    ⟨167, true, ((mkRat (363307) 1000000))⟩,
    ⟨245, true, ((mkRat (181589) 500000))⟩,
    ⟨247, true, ((mkRat (204381) 500000))⟩,
    ⟨347, true, ((mkRat (78441) 250000))⟩,
    ⟨459, true, ((mkRat (105103) 500000))⟩,
    ⟨489, true, ((mkRat (64269) 500000))⟩,
    ⟨235, true, ((mkRat (24973) 200000))⟩,
    ⟨567, true, ((mkRat (66021) 500000))⟩,
    ⟨145, true, ((mkRat (24839) 250000))⟩,
    ⟨369, true, ((mkRat (74127) 500000))⟩,
    ⟨568, true, ((mkRat (42217) 200000))⟩,
    ⟨569, true, ((mkRat (15713) 125000))⟩,
    ⟨57, true, ((mkRat (67841) 500000))⟩,
    ⟨157, false, ((mkRat (307677) 500000))⟩,
    ⟨267, true, ((mkRat (190539) 1000000))⟩,
    ⟨367, true, ((mkRat (188381) 1000000))⟩,
    ⟨19, false, ((mkRat (128773) 200000))⟩,
    ⟨239, true, ((mkRat (62963) 500000))⟩,
    ⟨379, true, ((mkRat (25317) 200000))⟩,
    ⟨368, true, ((mkRat (1257) 5000))⟩,
    ⟨36, true, ((mkRat (97009) 500000))⟩,
    ⟨46, true, ((mkRat (74037) 200000))⟩,
    ⟨256, true, ((mkRat (101359) 1000000))⟩,
    ⟨149, true, ((mkRat (117661) 1000000))⟩,
    ⟨69, true, ((mkRat (26887) 200000))⟩,
    ⟨39, true, ((mkRat (476707) 1000000))⟩,
    ⟨49, true, ((mkRat (198103) 500000))⟩,
    ⟨137, true, ((mkRat (424299) 1000000))⟩,
    ⟨257, true, ((mkRat (21197) 50000))⟩,
    ⟨348, true, ((mkRat (157269) 500000))⟩,
    ⟨357, true, ((mkRat (413423) 1000000))⟩,
    ⟨359, true, ((mkRat (183479) 500000))⟩,
    ⟨147, true, ((mkRat (65099) 500000))⟩,
    ⟨139, true, ((mkRat (102371) 500000))⟩,
    ⟨346, true, ((mkRat (92017) 500000))⟩,
    ⟨248, true, ((mkRat (154793) 500000))⟩,
    ⟨249, true, ((mkRat (145699) 1000000))⟩,
    ⟨458, true, ((mkRat (2449) 10000))⟩,
    ⟨178, true, ((mkRat (121051) 1000000))⟩,
    ⟨279, true, ((mkRat (168957) 1000000))⟩,
    ⟨379, true, ((mkRat (126607) 1000000))⟩,
    ⟨159, true, ((mkRat (199859) 1000000))⟩,
    ⟨156, true, ((mkRat (137713) 1000000))⟩,
    ⟨456, true, ((mkRat (42213) 250000))⟩,
    ⟨134, true, ((mkRat (35677) 125000))⟩,
    ⟨169, true, ((mkRat (88681) 500000))⟩,
    ⟨345, true, ((mkRat (225877) 500000))⟩,
    ⟨258, true, ((mkRat (533563) 1000000))⟩,
    ⟨79, true, ((mkRat (140097) 1000000))⟩,
    ⟨479, true, ((mkRat (94231) 1000000))⟩,
    ⟨16, true, ((mkRat (164249) 500000))⟩,
    ⟨19, true, ((mkRat (97661) 250000))⟩,
    ⟨35, false, ((mkRat (435017) 1000000))⟩,
    ⟨48, true, ((mkRat (4309) 10000))⟩,
    ⟨78, true, ((mkRat (326097) 1000000))⟩,
    ⟨135, true, ((mkRat (323713) 1000000))⟩,
    ⟨137, true, ((mkRat (424349) 1000000))⟩,
    ⟨167, true, ((mkRat (181681) 500000))⟩,
    ⟨245, true, ((mkRat (363211) 1000000))⟩,
    ⟨247, true, ((mkRat (408887) 1000000))⟩,
    ⟨347, true, ((mkRat (156919) 500000))⟩,
    ⟨459, true, ((mkRat (3287) 15625))⟩,
    ⟨489, true, ((mkRat (16069) 125000))⟩,
    ⟨235, true, ((mkRat (62433) 500000))⟩,
    ⟨567, true, ((mkRat (132051) 1000000))⟩,
    ⟨145, true, ((mkRat (99361) 1000000))⟩,
    ⟨369, true, ((mkRat (148263) 1000000))⟩,
    ⟨568, true, ((mkRat (211089) 1000000))⟩,
    ⟨569, true, ((mkRat (12571) 100000))⟩,
    ⟨57, true, ((mkRat (135683) 1000000))⟩,
    ⟨157, false, ((mkRat (12307) 20000))⟩,
    ⟨267, true, ((mkRat (190561) 1000000))⟩,
    ⟨367, true, ((mkRat (188409) 1000000))⟩,
    ⟨19, false, ((mkRat (643863) 1000000))⟩,
    ⟨379, true, ((mkRat (25323) 200000))⟩,
    ⟨368, true, ((mkRat (251413) 1000000))⟩,
    ⟨36, true, ((mkRat (24253) 125000))⟩,
    ⟨46, true, ((mkRat (74041) 200000))⟩,
    ⟨256, true, ((mkRat (101361) 1000000))⟩,
    ⟨149, true, ((mkRat (58831) 500000))⟩,
    ⟨69, true, ((mkRat (67219) 500000))⟩,
    ⟨39, true, ((mkRat (19069) 40000))⟩,
    ⟨49, true, ((mkRat (24773) 62500))⟩,
    ⟨137, true, ((mkRat (424357) 1000000))⟩,
    ⟨257, true, ((mkRat (423973) 1000000))⟩,
    ⟨348, true, ((mkRat (39319) 125000))⟩,
    ⟨357, true, ((mkRat (20673) 50000))⟩,
    ⟨359, true, ((mkRat (366973) 1000000))⟩,
    ⟨147, true, ((mkRat (130203) 1000000))⟩,
    ⟨139, true, ((mkRat (51187) 250000))⟩,
    ⟨346, true, ((mkRat (92019) 500000))⟩,
    ⟨248, true, ((mkRat (309621) 1000000))⟩,
    ⟨249, true, ((mkRat (36433) 250000))⟩,
    ⟨458, true, ((mkRat (15309) 62500))⟩,
    ⟨178, true, ((mkRat (60527) 500000))⟩,
    ⟨279, true, ((mkRat (168963) 1000000))⟩,
    ⟨379, true, ((mkRat (63311) 500000))⟩,
    ⟨159, true, ((mkRat (49979) 250000))⟩,
    ⟨456, true, ((mkRat (168859) 1000000))⟩,
    ⟨169, true, ((mkRat (177381) 1000000))⟩,
    ⟨345, true, ((mkRat (451767) 1000000))⟩,
    ⟨258, true, ((mkRat (533567) 1000000))⟩,
    ⟨79, true, ((mkRat (140099) 1000000))⟩,
    ⟨479, true, ((mkRat (18847) 200000))⟩,
    ⟨19, true, ((mkRat (390701) 1000000))⟩,
    ⟨35, false, ((mkRat (108751) 250000))⟩,
    ⟨48, true, ((mkRat (13467) 31250))⟩,
    ⟨137, true, ((mkRat (42437) 100000))⟩,
    ⟨167, true, ((mkRat (363381) 1000000))⟩,
    ⟨247, true, ((mkRat (40893) 100000))⟩,
    ⟨347, true, ((mkRat (313857) 1000000))⟩,
    ⟨459, true, ((mkRat (210427) 1000000))⟩,
    ⟨489, true, ((mkRat (32139) 250000))⟩,
    ⟨567, true, ((mkRat (66027) 500000))⟩,
    ⟨369, true, ((mkRat (74133) 500000))⟩,
    ⟨568, true, ((mkRat (21109) 100000))⟩,
    ⟨569, true, ((mkRat (125711) 1000000))⟩,
    ⟨157, false, ((mkRat (615349) 1000000))⟩,
    ⟨267, true, ((mkRat (23821) 125000))⟩,
    ⟨367, true, ((mkRat (2944) 15625))⟩,
    ⟨368, true, ((mkRat (31427) 125000))⟩,
    ⟨36, true, ((mkRat (97013) 500000))⟩,
    ⟨46, true, ((mkRat (370211) 1000000))⟩,
    ⟨256, true, ((mkRat (50681) 500000))⟩,
    ⟨39, true, ((mkRat (47673) 100000))⟩,
    ⟨49, true, ((mkRat (396427) 1000000))⟩,
    ⟨257, true, ((mkRat (26499) 62500))⟩,
    ⟨348, true, ((mkRat (78639) 250000))⟩,
    ⟨359, true, ((mkRat (366977) 1000000))⟩,
    ⟨346, true, ((mkRat (4601) 25000))⟩,
    ⟨248, true, ((mkRat (309633) 1000000))⟩,
    ⟨458, true, ((mkRat (122477) 500000))⟩,
    ⟨279, true, ((mkRat (33793) 200000))⟩,
    ⟨456, true, ((mkRat (168861) 1000000))⟩,
    ⟨345, true, ((mkRat (112943) 250000))⟩,
    ⟨479, true, ((mkRat (94237) 1000000))⟩,
    ⟨35, false, ((mkRat (434999) 1000000))⟩,
    ⟨48, true, ((mkRat (215477) 500000))⟩,
    ⟨459, true, ((mkRat (210449) 1000000))⟩,
    ⟨369, true, ((mkRat (148267) 1000000))⟩,
    ⟨568, true, ((mkRat (211091) 1000000))⟩,
    ⟨569, true, ((mkRat (7857) 62500))⟩,
    ⟨368, true, ((mkRat (251417) 1000000))⟩,
    ⟨46, true, ((mkRat (185107) 500000))⟩,
    ⟨69, true, ((mkRat (134439) 1000000))⟩,
    ⟨39, true, ((mkRat (119183) 250000))⟩,
    ⟨49, true, ((mkRat (396449) 1000000))⟩,
    ⟨359, true, ((mkRat (366979) 1000000))⟩,
    ⟨458, true, ((mkRat (122479) 500000))⟩,
    ⟨169, true, ((mkRat (17739) 100000))⟩,
    ⟨48, true, ((mkRat (215479) 500000))⟩,
    ⟨167, true, ((mkRat (36339) 100000))⟩]
theorem bittt_node_rmmppppmmmmpppmmmpStage1Records_eq : bittt_node_rmmppppmmmmpppmmmpStage1Records = bittt_node_rmmppppmmmmpppmmmpStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area0_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area1_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area2_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area3_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area4_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area5_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area6_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area7_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area8_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area9_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area10_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area11_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area12_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area13_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area14_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area15_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area16_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area17_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area18_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area19_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area20_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area21_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area22_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area23_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area24_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area25_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area26_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area27_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area28_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area29_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area30_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area31_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area32_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area33_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area34_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area35_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area36_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area37_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area38_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area39_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area40_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area41_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area42_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records (504,2) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Area_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.area.check .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmmmpStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 2)] bittt_node_rmmppppmmmmpppmmmpStage1Records_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmmmpStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmpStage1Area0_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area1_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area2_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area3_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area4_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area5_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area6_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area7_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area8_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area9_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area10_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area11_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area12_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area13_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area14_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area15_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area16_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area17_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area18_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area19_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area20_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area21_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area22_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area23_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area24_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area25_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area26_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area27_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area28_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area29_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area30_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area31_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area32_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area33_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area34_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area35_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area36_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area37_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area38_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area39_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area40_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area41_checked, bittt_node_rmmppppmmmmpppmmmpStage1Area42_checked]

theorem bittt_node_rmmppppmmmmpppmmmpStage1Factors0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Factors1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Factors2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Factors3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.factors (24,3)).all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Factors_checked : bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmpStage1Factors0_checked, bittt_node_rmmppppmmmmpppmmmpStage1Factors1_checked, bittt_node_rmmppppmmmmpppmmmpStage1Factors2_checked, bittt_node_rmmppppmmmmpppmmmpStage1Factors3_checked]

def bittt_node_rmmppppmmmmpppmmmpStage1CutData1 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.updates.drop 0).take 5
def bittt_node_rmmppppmmmmpppmmmpStage1CutBox1 : Box := [((mkRat (347) 500), (mkRat (176781) 200000)), ((mkRat (347) 500), (mkRat (430699) 500000)), ((mkRat (26839) 250000), (mkRat (45417) 250000)), ((mkRat (95259) 500000), (mkRat (393609) 1000000)), ((mkRat (140901) 1000000), (mkRat (203111) 1000000)), ((mkRat (127693) 500000), (mkRat (467963) 1000000)), ((mkRat (99273) 250000), (mkRat (322523) 500000)), ((mkRat (68001) 250000), (mkRat (128873) 250000)), ((mkRat (810091) 1000000), 1), ((mkRat (305133) 500000), (mkRat (864603) 1000000)), ((mkRat (76143) 125000), (mkRat (438691) 500000)), ((mkRat (37411) 40000), 1), ((mkRat (122747) 250000), (mkRat (414839) 500000)), ((mkRat (551301) 1000000), (mkRat (390721) 500000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage1Cut1_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1CutData1 = some bittt_node_rmmppppmmmmpppmmmpStage1CutBox1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage1CutData2 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.updates.drop 5).take 5
def bittt_node_rmmppppmmmmpppmmmpStage1CutBox2 : Box := [((mkRat (347) 500), (mkRat (881003) 1000000)), ((mkRat (347) 500), (mkRat (430699) 500000)), ((mkRat (26839) 250000), (mkRat (45417) 250000)), ((mkRat (104871) 500000), (mkRat (393609) 1000000)), ((mkRat (140901) 1000000), (mkRat (203111) 1000000)), ((mkRat (127693) 500000), (mkRat (467963) 1000000)), ((mkRat (99273) 250000), (mkRat (322523) 500000)), ((mkRat (68001) 250000), (mkRat (128873) 250000)), ((mkRat (810091) 1000000), 1), ((mkRat (305133) 500000), (mkRat (860663) 1000000)), ((mkRat (76143) 125000), (mkRat (877187) 1000000)), ((mkRat (37411) 40000), 1), ((mkRat (63427) 125000), (mkRat (414839) 500000)), ((mkRat (551301) 1000000), (mkRat (390721) 500000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage1Cut2_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage1CutBox1 bittt_node_rmmppppmmmmpppmmmpStage1CutData2 = some bittt_node_rmmppppmmmmpppmmmpStage1CutBox2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage1CutData3 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.updates.drop 10).take 5
def bittt_node_rmmppppmmmmpppmmmpStage1CutBox3 : Box := [((mkRat (347) 500), (mkRat (881003) 1000000)), ((mkRat (347) 500), (mkRat (430699) 500000)), ((mkRat (26839) 250000), (mkRat (45417) 250000)), ((mkRat (104871) 500000), (mkRat (393609) 1000000)), ((mkRat (29313) 200000), (mkRat (203111) 1000000)), ((mkRat (262291) 1000000), (mkRat (467963) 1000000)), ((mkRat (99273) 250000), (mkRat (322523) 500000)), ((mkRat (27677) 100000), (mkRat (510303) 1000000)), ((mkRat (810091) 1000000), 1), ((mkRat (305133) 500000), (mkRat (860663) 1000000)), ((mkRat (76143) 125000), (mkRat (877187) 1000000)), ((mkRat (37411) 40000), 1), ((mkRat (63427) 125000), (mkRat (414839) 500000)), ((mkRat (551301) 1000000), (mkRat (777683) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage1Cut3_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage1CutBox2 bittt_node_rmmppppmmmmpppmmmpStage1CutData3 = some bittt_node_rmmppppmmmmpppmmmpStage1CutBox3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage1CutData4 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.updates.drop 15).take 5
def bittt_node_rmmppppmmmmpppmmmpStage1CutBox4 : Box := [((mkRat (347) 500), (mkRat (881003) 1000000)), ((mkRat (347) 500), (mkRat (430699) 500000)), ((mkRat (26839) 250000), (mkRat (45417) 250000)), ((mkRat (104871) 500000), (mkRat (393609) 1000000)), ((mkRat (29313) 200000), (mkRat (203111) 1000000)), ((mkRat (262291) 1000000), (mkRat (56849) 125000)), ((mkRat (53533) 125000), (mkRat (638929) 1000000)), ((mkRat (27677) 100000), (mkRat (508903) 1000000)), ((mkRat (810091) 1000000), 1), ((mkRat (305133) 500000), (mkRat (860663) 1000000)), ((mkRat (76143) 125000), (mkRat (877187) 1000000)), ((mkRat (37411) 40000), 1), ((mkRat (512079) 1000000), (mkRat (414839) 500000)), ((mkRat (551301) 1000000), (mkRat (777683) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage1Cut4_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage1CutBox3 bittt_node_rmmppppmmmmpppmmmpStage1CutData4 = some bittt_node_rmmppppmmmmpppmmmpStage1CutBox4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage1CutData5 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.updates.drop 20).take 5
def bittt_node_rmmppppmmmmpppmmmpStage1CutBox5 : Box := [((mkRat (347) 500), (mkRat (881003) 1000000)), ((mkRat (347) 500), (mkRat (430699) 500000)), ((mkRat (26839) 250000), (mkRat (174129) 1000000)), ((mkRat (104871) 500000), (mkRat (393609) 1000000)), ((mkRat (29313) 200000), (mkRat (100609) 500000)), ((mkRat (262291) 1000000), (mkRat (56849) 125000)), ((mkRat (53533) 125000), (mkRat (638929) 1000000)), ((mkRat (27677) 100000), (mkRat (508903) 1000000)), ((mkRat (810091) 1000000), 1), ((mkRat (305133) 500000), (mkRat (860663) 1000000)), ((mkRat (76143) 125000), (mkRat (877187) 1000000)), ((mkRat (235709) 250000), 1), ((mkRat (512079) 1000000), (mkRat (201769) 250000)), ((mkRat (286191) 500000), (mkRat (777683) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage1Cut5_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage1CutBox4 bittt_node_rmmppppmmmmpppmmmpStage1CutData5 = some bittt_node_rmmppppmmmmpppmmmpStage1CutBox5 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage1CutData6 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.updates.drop 25).take 5
def bittt_node_rmmppppmmmmpppmmmpStage1CutBox6 : Box := [((mkRat (347) 500), (mkRat (881003) 1000000)), ((mkRat (347) 500), (mkRat (430699) 500000)), ((mkRat (26991) 250000), (mkRat (174129) 1000000)), ((mkRat (104871) 500000), (mkRat (392811) 1000000)), ((mkRat (29313) 200000), (mkRat (100609) 500000)), ((mkRat (262291) 1000000), (mkRat (56849) 125000)), ((mkRat (53533) 125000), (mkRat (638929) 1000000)), ((mkRat (27677) 100000), (mkRat (19791) 40000)), ((mkRat (810091) 1000000), 1), ((mkRat (305133) 500000), (mkRat (860529) 1000000)), ((mkRat (76143) 125000), (mkRat (175309) 200000)), ((mkRat (235709) 250000), 1), ((mkRat (512079) 1000000), (mkRat (201769) 250000)), ((mkRat (286191) 500000), (mkRat (777683) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage1Cut6_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage1CutBox5 bittt_node_rmmppppmmmmpppmmmpStage1CutData6 = some bittt_node_rmmppppmmmmpppmmmpStage1CutBox6 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage1CutData7 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.updates.drop 30).take 5
def bittt_node_rmmppppmmmmpppmmmpStage1CutBox7 : Box := [((mkRat (347) 500), (mkRat (881003) 1000000)), ((mkRat (347) 500), (mkRat (425821) 500000)), ((mkRat (26991) 250000), (mkRat (174129) 1000000)), ((mkRat (53511) 250000), (mkRat (392811) 1000000)), ((mkRat (29313) 200000), (mkRat (100609) 500000)), ((mkRat (262291) 1000000), (mkRat (56849) 125000)), ((mkRat (53533) 125000), (mkRat (638929) 1000000)), ((mkRat (27677) 100000), (mkRat (19791) 40000)), ((mkRat (410999) 500000), 1), ((mkRat (305773) 500000), (mkRat (860529) 1000000)), ((mkRat (62871) 100000), (mkRat (175309) 200000)), ((mkRat (235709) 250000), 1), ((mkRat (512079) 1000000), (mkRat (201769) 250000)), ((mkRat (286191) 500000), (mkRat (777683) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage1Cut7_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage1CutBox6 bittt_node_rmmppppmmmmpppmmmpStage1CutData7 = some bittt_node_rmmppppmmmmpppmmmpStage1CutBox7 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage1CutData8 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.updates.drop 35).take 5
def bittt_node_rmmppppmmmmpppmmmpStage1CutBox8 : Box := [((mkRat (347) 500), (mkRat (87807) 100000)), ((mkRat (347) 500), (mkRat (425821) 500000)), ((mkRat (26991) 250000), (mkRat (174129) 1000000)), ((mkRat (53511) 250000), (mkRat (392811) 1000000)), ((mkRat (29313) 200000), (mkRat (100609) 500000)), ((mkRat (262291) 1000000), (mkRat (56849) 125000)), ((mkRat (53533) 125000), (mkRat (638929) 1000000)), ((mkRat (70557) 250000), (mkRat (19791) 40000)), ((mkRat (410999) 500000), 1), ((mkRat (305773) 500000), (mkRat (859597) 1000000)), ((mkRat (62871) 100000), (mkRat (876423) 1000000)), ((mkRat (235709) 250000), 1), ((mkRat (514179) 1000000), (mkRat (201769) 250000)), ((mkRat (286191) 500000), (mkRat (777683) 1000000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage1Cut8_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage1CutBox7 bittt_node_rmmppppmmmmpppmmmpStage1CutData8 = some bittt_node_rmmppppmmmmpppmmmpStage1CutBox8 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage1CutData9 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.updates.drop 40).take 5
def bittt_node_rmmppppmmmmpppmmmpStage1CutBox9 : Box := [((mkRat (347) 500), (mkRat (87807) 100000)), ((mkRat (347) 500), (mkRat (425821) 500000)), ((mkRat (26991) 250000), (mkRat (174129) 1000000)), ((mkRat (53511) 250000), (mkRat (392811) 1000000)), ((mkRat (149141) 1000000), (mkRat (100609) 500000)), ((mkRat (53311) 200000), (mkRat (56849) 125000)), ((mkRat (53533) 125000), (mkRat (157287) 250000)), ((mkRat (70557) 250000), (mkRat (241799) 500000)), ((mkRat (410999) 500000), 1), ((mkRat (305773) 500000), (mkRat (859597) 1000000)), ((mkRat (62871) 100000), (mkRat (876423) 1000000)), ((mkRat (235709) 250000), 1), ((mkRat (514179) 1000000), (mkRat (201769) 250000)), ((mkRat (286191) 500000), (mkRat (193893) 250000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage1Cut9_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage1CutBox8 bittt_node_rmmppppmmmmpppmmmpStage1CutData9 = some bittt_node_rmmppppmmmmpppmmmpStage1CutBox9 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage1CutData10 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.updates.drop 45).take 5
def bittt_node_rmmppppmmmmpppmmmpStage1CutBox10 : Box := [((mkRat (347) 500), (mkRat (87807) 100000)), ((mkRat (347) 500), (mkRat (425821) 500000)), ((mkRat (26991) 250000), (mkRat (170387) 1000000)), ((mkRat (53511) 250000), (mkRat (392811) 1000000)), ((mkRat (149141) 1000000), (mkRat (100609) 500000)), ((mkRat (53311) 200000), (mkRat (449371) 1000000)), ((mkRat (430623) 1000000), (mkRat (157287) 250000)), ((mkRat (70557) 250000), (mkRat (241799) 500000)), ((mkRat (410999) 500000), 1), ((mkRat (305773) 500000), (mkRat (859597) 1000000)), ((mkRat (62871) 100000), (mkRat (876423) 1000000)), ((mkRat (235709) 250000), 1), ((mkRat (518963) 1000000), (mkRat (805783) 1000000)), ((mkRat (286191) 500000), (mkRat (193893) 250000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage1Cut10_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage1CutBox9 bittt_node_rmmppppmmmmpppmmmpStage1CutData10 = some bittt_node_rmmppppmmmmpppmmmpStage1CutBox10 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage1CutData11 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.updates.drop 50).take 5
def bittt_node_rmmppppmmmmpppmmmpStage1CutBox11 : Box := [((mkRat (347) 500), (mkRat (87807) 100000)), ((mkRat (347) 500), (mkRat (425821) 500000)), ((mkRat (26991) 250000), (mkRat (170387) 1000000)), ((mkRat (53511) 250000), (mkRat (392397) 1000000)), ((mkRat (149141) 1000000), (mkRat (40007) 200000)), ((mkRat (53311) 200000), (mkRat (449371) 1000000)), ((mkRat (430623) 1000000), (mkRat (157287) 250000)), ((mkRat (70557) 250000), (mkRat (118151) 250000)), ((mkRat (410999) 500000), 1), ((mkRat (305773) 500000), (mkRat (859597) 1000000)), ((mkRat (62871) 100000), (mkRat (876423) 1000000)), ((mkRat (946643) 1000000), 1), ((mkRat (518963) 1000000), (mkRat (805783) 1000000)), ((mkRat (143867) 250000), (mkRat (193893) 250000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage1Cut11_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage1CutBox10 bittt_node_rmmppppmmmmpppmmmpStage1CutData11 = some bittt_node_rmmppppmmmmpppmmmpStage1CutBox11 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage1CutData12 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.updates.drop 55).take 5
def bittt_node_rmmppppmmmmpppmmmpStage1CutBox12 : Box := [((mkRat (347) 500), (mkRat (87807) 100000)), ((mkRat (347) 500), (mkRat (425821) 500000)), ((mkRat (273) 2500), (mkRat (170387) 1000000)), ((mkRat (53511) 250000), (mkRat (392397) 1000000)), ((mkRat (149141) 1000000), (mkRat (40007) 200000)), ((mkRat (53311) 200000), (mkRat (449371) 1000000)), ((mkRat (430623) 1000000), (mkRat (157287) 250000)), ((mkRat (70557) 250000), (mkRat (118151) 250000)), ((mkRat (824897) 1000000), 1), ((mkRat (305773) 500000), (mkRat (171913) 200000)), ((mkRat (633581) 1000000), (mkRat (87627) 100000)), ((mkRat (946643) 1000000), 1), ((mkRat (518963) 1000000), (mkRat (805783) 1000000)), ((mkRat (143867) 250000), (mkRat (193893) 250000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage1Cut12_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage1CutBox11 bittt_node_rmmppppmmmmpppmmmpStage1CutData12 = some bittt_node_rmmppppmmmmpppmmmpStage1CutBox12 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage1CutData13 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.updates.drop 60).take 5
def bittt_node_rmmppppmmmmpppmmmpStage1CutBox13 : Box := [((mkRat (347) 500), (mkRat (87807) 100000)), ((mkRat (347) 500), (mkRat (211631) 250000)), ((mkRat (273) 2500), (mkRat (170387) 1000000)), ((mkRat (2163) 10000), (mkRat (392397) 1000000)), ((mkRat (149141) 1000000), (mkRat (40007) 200000)), ((mkRat (53311) 200000), (mkRat (449371) 1000000)), ((mkRat (430623) 1000000), (mkRat (157287) 250000)), ((mkRat (70557) 250000), (mkRat (118151) 250000)), ((mkRat (824897) 1000000), 1), ((mkRat (612839) 1000000), (mkRat (5369) 6250)), ((mkRat (633581) 1000000), (mkRat (876061) 1000000)), ((mkRat (946643) 1000000), 1), ((mkRat (518963) 1000000), (mkRat (805783) 1000000)), ((mkRat (143867) 250000), (mkRat (193893) 250000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage1Cut13_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage1CutBox12 bittt_node_rmmppppmmmmpppmmmpStage1CutData13 = some bittt_node_rmmppppmmmmpppmmmpStage1CutBox13 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage1CutData14 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.updates.drop 65).take 5
def bittt_node_rmmppppmmmmpppmmmpStage1CutBox14 : Box := [((mkRat (347) 500), (mkRat (876533) 1000000)), ((mkRat (347) 500), (mkRat (211631) 250000)), ((mkRat (273) 2500), (mkRat (170387) 1000000)), ((mkRat (2163) 10000), (mkRat (392397) 1000000)), ((mkRat (30131) 200000), (mkRat (40007) 200000)), ((mkRat (268949) 1000000), (mkRat (449371) 1000000)), ((mkRat (430623) 1000000), (mkRat (157287) 250000)), ((mkRat (57417) 200000), (mkRat (118151) 250000)), ((mkRat (824897) 1000000), 1), ((mkRat (612839) 1000000), (mkRat (5369) 6250)), ((mkRat (633581) 1000000), (mkRat (876061) 1000000)), ((mkRat (946643) 1000000), 1), ((mkRat (518963) 1000000), (mkRat (805783) 1000000)), ((mkRat (143867) 250000), (mkRat (154891) 200000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage1Cut14_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage1CutBox13 bittt_node_rmmppppmmmmpppmmmpStage1CutData14 = some bittt_node_rmmppppmmmmpppmmmpStage1CutBox14 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage1CutData15 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.updates.drop 70).take 5
def bittt_node_rmmppppmmmmpppmmmpStage1CutBox15 : Box := [((mkRat (347) 500), (mkRat (876533) 1000000)), ((mkRat (347) 500), (mkRat (211631) 250000)), ((mkRat (273) 2500), (mkRat (170387) 1000000)), ((mkRat (2163) 10000), (mkRat (392397) 1000000)), ((mkRat (30131) 200000), (mkRat (40007) 200000)), ((mkRat (268949) 1000000), (mkRat (111609) 250000)), ((mkRat (43231) 100000), (mkRat (623151) 1000000)), ((mkRat (57417) 200000), (mkRat (118151) 250000)), ((mkRat (824897) 1000000), 1), ((mkRat (612839) 1000000), (mkRat (5369) 6250)), ((mkRat (633581) 1000000), (mkRat (876061) 1000000)), ((mkRat (946643) 1000000), 1), ((mkRat (260461) 500000), (mkRat (804989) 1000000)), ((mkRat (143867) 250000), (mkRat (154891) 200000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage1Cut15_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage1CutBox14 bittt_node_rmmppppmmmmpppmmmpStage1CutData15 = some bittt_node_rmmppppmmmmpppmmmpStage1CutBox15 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage1CutData16 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.updates.drop 75).take 5
def bittt_node_rmmppppmmmmpppmmmpStage1CutBox16 : Box := [((mkRat (347) 500), (mkRat (876533) 1000000)), ((mkRat (347) 500), (mkRat (211631) 250000)), ((mkRat (273) 2500), (mkRat (84099) 500000)), ((mkRat (2163) 10000), (mkRat (195777) 500000)), ((mkRat (30131) 200000), (mkRat (198699) 1000000)), ((mkRat (268949) 1000000), (mkRat (111609) 250000)), ((mkRat (43231) 100000), (mkRat (623151) 1000000)), ((mkRat (57417) 200000), (mkRat (118151) 250000)), ((mkRat (824897) 1000000), 1), ((mkRat (612839) 1000000), (mkRat (5369) 6250)), ((mkRat (633581) 1000000), (mkRat (876061) 1000000)), ((mkRat (949611) 1000000), 1), ((mkRat (260461) 500000), (mkRat (804989) 1000000)), ((mkRat (577951) 1000000), (mkRat (154891) 200000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage1Cut16_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage1CutBox15 bittt_node_rmmppppmmmmpppmmmpStage1CutData16 = some bittt_node_rmmppppmmmmpppmmmpStage1CutBox16 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpStage1CutData17 : List Cut := (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.updates.drop 80).take 3
def bittt_node_rmmppppmmmmpppmmmpStage1CutBox17 : Box := [((mkRat (347) 500), (mkRat (876533) 1000000)), ((mkRat (347) 500), (mkRat (211631) 250000)), ((mkRat (273) 2500), (mkRat (84099) 500000)), ((mkRat (2163) 10000), (mkRat (195777) 500000)), ((mkRat (30131) 200000), (mkRat (198699) 1000000)), ((mkRat (268949) 1000000), (mkRat (111609) 250000)), ((mkRat (43231) 100000), (mkRat (623151) 1000000)), ((mkRat (57417) 200000), (mkRat (234657) 500000)), ((mkRat (824897) 1000000), 1), ((mkRat (612839) 1000000), (mkRat (429511) 500000)), ((mkRat (633581) 1000000), (mkRat (437987) 500000)), ((mkRat (949611) 1000000), 1), ((mkRat (260461) 500000), (mkRat (804989) 1000000)), ((mkRat (577951) 1000000), (mkRat (154891) 200000))]
theorem bittt_node_rmmppppmmmmpppmmmpStage1Cut17_checked : fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage1CutBox16 bittt_node_rmmppppmmmmpppmmmpStage1CutData17 = some bittt_node_rmmppppmmmmpppmmmpStage1CutBox17 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpStage1Cuts_checked :
    fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.updates = some bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.final := by
  let chunks := bittt_node_rmmppppmmmmpppmmmpStage1CutData1 ++ (bittt_node_rmmppppmmmmpppmmmpStage1CutData2 ++ (bittt_node_rmmppppmmmmpppmmmpStage1CutData3 ++ (bittt_node_rmmppppmmmmpppmmmpStage1CutData4 ++ (bittt_node_rmmppppmmmmpppmmmpStage1CutData5 ++ (bittt_node_rmmppppmmmmpppmmmpStage1CutData6 ++ (bittt_node_rmmppppmmmmpppmmmpStage1CutData7 ++ (bittt_node_rmmppppmmmmpppmmmpStage1CutData8 ++ (bittt_node_rmmppppmmmmpppmmmpStage1CutData9 ++ (bittt_node_rmmppppmmmmpppmmmpStage1CutData10 ++ (bittt_node_rmmppppmmmmpppmmmpStage1CutData11 ++ (bittt_node_rmmppppmmmmpppmmmpStage1CutData12 ++ (bittt_node_rmmppppmmmmpppmmmpStage1CutData13 ++ (bittt_node_rmmppppmmmmpppmmmpStage1CutData14 ++ (bittt_node_rmmppppmmmmpppmmmpStage1CutData15 ++ (bittt_node_rmmppppmmmmpppmmmpStage1CutData16 ++ (bittt_node_rmmppppmmmmpppmmmpStage1CutData17))))))))))))))))
  have hUpdates : chunks = bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rmmppppmmmmpppmmmpStage1CutBox17 = bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage1Input updates = some bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmmppppmmmmpppmmmpStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage1Cut1_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage1Cut2_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage1Cut3_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage1Cut4_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage1Cut5_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage1Cut6_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage1Cut7_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage1Cut8_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage1Cut9_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage1Cut10_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage1Cut11_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage1Cut12_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage1Cut13_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage1Cut14_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage1Cut15_checked (fastRefineBox_compose bittt_node_rmmppppmmmmpppmmmpStage1Cut16_checked (bittt_node_rmmppppmmmmpppmmmpStage1Cut17_checked))))))))))))))))))

theorem bittt_node_rmmppppmmmmpppmmmpStage1Coordinate_checked :
    bittt_node_rmmppppmmmmpppmmmpStage1.coordinate.check .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input bittt_node_rmmppppmmmmpppmmmpStage1Facts5 bittt_node_rmmppppmmmmpppmmmpStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmmppppmmmmpppmmmpStage1Factors_checked bittt_node_rmmppppmmmmpppmmmpStage1Cuts_checked

theorem bittt_node_rmmppppmmmmpppmmmpStage1_checked : bittt_node_rmmppppmmmmpppmmmpStage1.check .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmmppppmmmmpppmmmpStage1Signs_checked bittt_node_rmmppppmmmmpppmmmpStage1Area_checked (bittt_node_rmmppppmmmmpppmmmpStage1Records_eq ▸ bittt_node_rmmppppmmmmpppmmmpStage1Coordinate_checked)

def bittt_node_rmmppppmmmmpppmmmpEndInput : Box := [((mkRat (347) 500), (mkRat (876533) 1000000)), ((mkRat (347) 500), (mkRat (211631) 250000)), ((mkRat (273) 2500), (mkRat (84099) 500000)), ((mkRat (2163) 10000), (mkRat (195777) 500000)), ((mkRat (30131) 200000), (mkRat (198699) 1000000)), ((mkRat (268949) 1000000), (mkRat (111609) 250000)), ((mkRat (43231) 100000), (mkRat (623151) 1000000)), ((mkRat (57417) 200000), (mkRat (234657) 500000)), ((mkRat (824897) 1000000), 1), ((mkRat (612839) 1000000), (mkRat (429511) 500000)), ((mkRat (633581) 1000000), (mkRat (437987) 500000)), ((mkRat (949611) 1000000), 1), ((mkRat (260461) 500000), (mkRat (804989) 1000000)), ((mkRat (577951) 1000000), (mkRat (154891) 200000))]

def bittt_node_rmmppppmmmmpppmmmpEndFacts0 : List SFact := (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))))

def bittt_node_rmmppppmmmmpppmmmpEndSignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmmpEnd.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmmpEndFacts1 : List SFact := bittt_node_rmmppppmmmmpppmmmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmpEndFacts0
theorem bittt_node_rmmppppmmmmpppmmmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts0 bittt_node_rmmppppmmmmpppmmmpEndSignData1 = some bittt_node_rmmppppmmmmpppmmmpEndFacts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpEndSignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmmpEnd.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmmpEndFacts2 : List SFact := bittt_node_rmmppppmmmmpppmmmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmpEndFacts1
theorem bittt_node_rmmppppmmmmpppmmmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts1 bittt_node_rmmppppmmmmpppmmmpEndSignData2 = some bittt_node_rmmppppmmmmpppmmmpEndFacts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpEndSignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmmpEnd.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmmpEndFacts3 : List SFact := bittt_node_rmmppppmmmmpppmmmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmpEndFacts2
theorem bittt_node_rmmppppmmmmpppmmmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts2 bittt_node_rmmppppmmmmpppmmmpEndSignData3 = some bittt_node_rmmppppmmmmpppmmmpEndFacts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpEndSignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmmpEnd.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmmpEndFacts4 : List SFact := bittt_node_rmmppppmmmmpppmmmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmpEndFacts3
theorem bittt_node_rmmppppmmmmpppmmmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts3 bittt_node_rmmppppmmmmpppmmmpEndSignData4 = some bittt_node_rmmppppmmmmpppmmmpEndFacts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmpEndSignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmmpEnd.signs.drop 32).take 7
def bittt_node_rmmppppmmmmpppmmmpEndFacts5 : List SFact := bittt_node_rmmppppmmmmpppmmmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmmpEndFacts4
theorem bittt_node_rmmppppmmmmpppmmmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts4 bittt_node_rmmppppmmmmpppmmmpEndSignData5 = some bittt_node_rmmppppmmmmpppmmmpEndFacts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts0 bittt_node_rmmppppmmmmpppmmmpEnd.signs = some bittt_node_rmmppppmmmmpppmmmpEndFacts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmmpEndSignData1 ++ (bittt_node_rmmppppmmmmpppmmmpEndSignData2 ++ (bittt_node_rmmppppmmmmpppmmmpEndSignData3 ++ (bittt_node_rmmppppmmmmpppmmmpEndSignData4 ++ (bittt_node_rmmppppmmmmpppmmmpEndSignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts0 steps = some bittt_node_rmmppppmmmmpppmmmpEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmmpEndSigns1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmpEndSigns2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmpEndSigns3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmmpEndSigns4_checked (bittt_node_rmmppppmmmmpppmmmpEndSigns5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmmpEndSeeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndSeeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndSeeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndSeeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndSeeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndSeeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndSeeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndSeeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndSeeds8_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpEnd.area.seeds (64,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndSeeds9_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpEnd.area.seeds (72,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndSeeds10_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmmpEnd.area.seeds (80,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndSeeds_checked : bittt_node_rmmppppmmmmpppmmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 8), (72, 8), (80, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmpEndSeeds0_checked, bittt_node_rmmppppmmmmpppmmmpEndSeeds1_checked, bittt_node_rmmppppmmmmpppmmmpEndSeeds2_checked, bittt_node_rmmppppmmmmpppmmmpEndSeeds3_checked, bittt_node_rmmppppmmmmpppmmmpEndSeeds4_checked, bittt_node_rmmppppmmmmpppmmmpEndSeeds5_checked, bittt_node_rmmppppmmmmpppmmmpEndSeeds6_checked, bittt_node_rmmppppmmmmpppmmmpEndSeeds7_checked, bittt_node_rmmppppmmmmpppmmmpEndSeeds8_checked, bittt_node_rmmppppmmmmpppmmmpEndSeeds9_checked, bittt_node_rmmppppmmmmpppmmmpEndSeeds10_checked]

def bittt_node_rmmppppmmmmpppmmmpEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (120409) 250000))⟩,
    ⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (750561) 5000000))⟩,
    ⟨15, true, ((mkRat (10455457) 100000000))⟩,
    ⟨16, true, ((mkRat (15001157) 50000000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (90379967) 250000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (347) 500))⟩,
    ⟨28, true, ((mkRat (329515017) 500000000))⟩,
    ⟨34, true, ((mkRat (233535350077) 250000000000))⟩,
    ⟨37, true, ((mkRat (444641) 1000000))⟩,
    ⟨38, true, ((mkRat (200568481287) 250000000000))⟩,
    ⟨39, true, ((mkRat (221276730089) 500000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨127, true, ((mkRat (347) 500))⟩,
    ⟨134, true, ((mkRat (553359721) 2000000000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (104373119527) 200000000000))⟩,
    ⟨146, true, ((mkRat (14145748847) 100000000000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨159, true, ((mkRat (105902713757) 1000000000000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (8799316671) 62500000000))⟩,
    ⟨239, true, ((mkRat (23309307419) 250000000000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨247, true, ((mkRat (279) 1000))⟩,
    ⟨257, true, ((mkRat (42343048349) 125000000000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (224234326901) 500000000000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨359, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (62453251457) 500000000000))⟩,
    ⟨459, true, ((mkRat (115110948527) 1000000000000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨569, true, ((mkRat (93) 1000))⟩,
    ⟨578, true, ((mkRat (279) 1000))⟩,
    ⟨579, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (876533) 1000000))⟩,
    ⟨14, false, ((mkRat (171605001141) 500000000000))⟩,
    ⟨15, false, ((mkRat (174166230567) 1000000000000))⟩,
    ⟨17, false, ((mkRat (876533) 1000000))⟩,
    ⟨18, false, ((mkRat (383910059071) 500000000000))⟩,
    ⟨23, false, ((mkRat (17797955469) 125000000000))⟩,
    ⟨24, false, ((mkRat (211631) 250000))⟩,
    ⟨27, false, ((mkRat (90897842441) 125000000000))⟩,
    ⟨28, false, ((mkRat (211631) 250000))⟩,
    ⟨34, false, ((mkRat (24409501) 25000000))⟩,
    ⟨35, false, ((mkRat (214992237) 500000000))⟩,
    ⟨37, false, ((mkRat (1922358119) 2500000000))⟩,
    ⟨38, false, ((mkRat (2327032387) 2500000000))⟩,
    ⟨45, false, ((mkRat (1405253313) 10000000000))⟩,
    ⟨47, false, ((mkRat (8674429243) 10000000000))⟩,
    ⟨48, false, ((mkRat (6705731407) 10000000000))⟩,
    ⟨123, false, ((mkRat (38494851) 100000000))⟩,
    ⟨124, false, ((mkRat (26538741) 50000000))⟩,
    ⟨127, false, ((mkRat (432190183) 500000000))⟩,
    ⟨128, false, ((mkRat (17446757937) 20000000000))⟩,
    ⟨134, false, ((mkRat (334362987) 625000000))⟩,
    ⟨137, false, ((mkRat (374911) 500000))⟩,
    ⟨145, false, ((mkRat (262434714969) 1000000000000))⟩,
    ⟨157, false, ((mkRat (120989176059) 200000000000))⟩,
    ⟨234, false, ((mkRat (1931740923) 5000000000))⟩,
    ⟨238, false, ((mkRat (158081177481) 500000000000))⟩,
    ⟨248, false, ((mkRat (329837) 500000))⟩,
    ⟨347, false, ((mkRat (2938177507) 5000000000))⟩,
    ⟨358, false, ((mkRat (368391748263) 500000000000))⟩,
    ⟨457, false, ((mkRat (119667970509) 200000000000))⟩,
    ⟨46, true, ((mkRat (155453) 500000))⟩,
    ⟨49, true, ((mkRat (30111) 100000))⟩,
    ⟨124, true, ((mkRat (327457) 1000000))⟩,
    ⟨146, false, ((mkRat (13791) 40000))⟩,
    ⟨157, true, ((mkRat (145951) 500000))⟩,
    ⟨25, true, ((mkRat (2932) 15625))⟩,
    ⟨35, true, ((mkRat (120409) 500000))⟩,
    ⟨26, true, ((mkRat (205989) 1000000))⟩,
    ⟨267, true, ((mkRat (42621) 250000))⟩,
    ⟨234, true, ((mkRat (105217) 500000))⟩,
    ⟨137, true, ((mkRat (324309) 1000000))⟩,
    ⟨357, true, ((mkRat (177789) 500000))⟩,
    ⟨147, true, ((mkRat (117067) 1000000))⟩,
    ⟨346, true, ((mkRat (22489) 125000))⟩,
    ⟨458, true, ((mkRat (2471) 10000))⟩,
    ⟨459, true, ((mkRat (157341) 1000000))⟩,
    ⟨57, true, ((mkRat (136073) 1000000))⟩,
    ⟨279, true, ((mkRat (79383) 500000))⟩,
    ⟨379, true, ((mkRat (2613) 25000))⟩,
    ⟨258, true, ((mkRat (505429) 1000000))⟩,
    ⟨278, true, ((mkRat (11711) 100000))⟩,
    ⟨36, true, ((mkRat (192787) 1000000))⟩,
    ⟨146, true, ((mkRat (219391) 1000000))⟩,
    ⟨27, true, ((mkRat (462729) 1000000))⟩,
    ⟨156, true, ((mkRat (134137) 1000000))⟩,
    ⟨456, true, ((mkRat (170013) 1000000))⟩,
    ⟨169, true, ((mkRat (78349) 500000))⟩,
    ⟨257, true, ((mkRat (192297) 500000))⟩,
    ⟨159, true, ((mkRat (160959) 1000000))⟩,
    ⟨369, true, ((mkRat (105493) 1000000))⟩,
    ⟨249, true, ((mkRat (26443) 200000))⟩,
    ⟨256, true, ((mkRat (5117) 50000))⟩,
    ⟨258, true, ((mkRat (536867) 1000000))⟩,
    ⟨79, true, ((mkRat (18107) 125000))⟩,
    ⟨16, true, ((mkRat (331691) 1000000))⟩,
    ⟨19, false, ((mkRat (638677) 1000000))⟩,
    ⟨345, false, ((mkRat (642563) 1000000))⟩,
    ⟨46, true, ((mkRat (356013) 1000000))⟩,
    ⟨48, true, ((mkRat (4331) 10000))⟩,
    ⟨49, true, ((mkRat (343341) 1000000))⟩,
    ⟨78, true, ((mkRat (41357) 125000))⟩,
    ⟨137, true, ((mkRat (402051) 1000000))⟩,
    ⟨124, true, ((mkRat (405391) 1000000))⟩,
    ⟨135, true, ((mkRat (320137) 1000000))⟩,
    ⟨167, true, ((mkRat (171349) 500000))⟩,
    ⟨245, true, ((mkRat (365353) 1000000))⟩,
    ⟨247, true, ((mkRat (383981) 1000000))⟩,
    ⟨259, true, ((mkRat (14417) 50000))⟩,
    ⟨348, true, ((mkRat (298537) 1000000))⟩,
    ⟨347, true, ((mkRat (7263) 25000))⟩,
    ⟨359, true, ((mkRat (291493) 1000000))⟩,
    ⟨178, true, ((mkRat (57007) 500000))⟩,
    ⟨459, true, ((mkRat (11527) 62500))⟩,
    ⟨239, true, ((mkRat (61869) 500000))⟩,
    ⟨489, true, ((mkRat (32271) 250000))⟩,
    ⟨235, true, ((mkRat (31279) 250000))⟩,
    ⟨567, true, ((mkRat (129359) 1000000))⟩,
    ⟨145, true, ((mkRat (109323) 1000000))⟩,
    ⟨346, true, ((mkRat (1529) 8000))⟩,
    ⟨367, true, ((mkRat (35939) 200000))⟩,
    ⟨369, true, ((mkRat (144329) 1000000))⟩,
    ⟨569, true, ((mkRat (58991) 500000))⟩,
    ⟨245, false, ((mkRat (26853) 50000))⟩,
    ⟨568, true, ((mkRat (212321) 1000000))⟩,
    ⟨157, false, ((mkRat (601357) 1000000))⟩,
    ⟨258, false, ((mkRat (703209) 1000000))⟩,
    ⟨67, false, ((mkRat (229157) 1000000))⟩,
    ⟨267, true, ((mkRat (188879) 1000000))⟩,
    ⟨367, true, ((mkRat (181759) 1000000))⟩,
    ⟨19, false, ((mkRat (158089) 250000))⟩,
    ⟨159, false, ((mkRat (415357) 1000000))⟩,
    ⟨239, true, ((mkRat (126731) 1000000))⟩,
    ⟨279, true, ((mkRat (41701) 250000))⟩,
    ⟨368, true, ((mkRat (53329) 200000))⟩,
    ⟨36, true, ((mkRat (20683) 100000))⟩,
    ⟨678, true, ((mkRat (37081) 250000))⟩,
    ⟨46, true, ((mkRat (378323) 1000000))⟩,
    ⟨256, true, ((mkRat (5191) 50000))⟩,
    ⟨149, true, ((mkRat (23649) 200000))⟩,
    ⟨69, true, ((mkRat (137347) 1000000))⟩,
    ⟨134, true, ((mkRat (144407) 500000))⟩,
    ⟨39, true, ((mkRat (244253) 500000))⟩,
    ⟨49, true, ((mkRat (5788) 15625))⟩,
    ⟨247, true, ((mkRat (392019) 1000000))⟩,
    ⟨257, true, ((mkRat (211029) 500000))⟩,
    ⟨345, true, ((mkRat (227069) 500000))⟩,
    ⟨348, true, ((mkRat (78771) 250000))⟩,
    ⟨357, true, ((mkRat (202059) 500000))⟩,
    ⟨359, true, ((mkRat (355311) 1000000))⟩,
    ⟨147, true, ((mkRat (126971) 1000000))⟩,
    ⟨267, true, ((mkRat (190287) 1000000))⟩,
    ⟨139, true, ((mkRat (210603) 1000000))⟩,
    ⟨134, true, ((mkRat (290711) 1000000))⟩,
    ⟨346, true, ((mkRat (196671) 1000000))⟩,
    ⟨248, true, ((mkRat (317301) 1000000))⟩,
    ⟨249, true, ((mkRat (7297) 50000))⟩,
    ⟨458, true, ((mkRat (248327) 1000000))⟩,
    ⟨57, true, ((mkRat (711) 5000))⟩,
    ⟨178, true, ((mkRat (122833) 1000000))⟩,
    ⟨279, true, ((mkRat (86299) 500000))⟩,
    ⟨379, true, ((mkRat (12671) 100000))⟩,
    ⟨158, true, ((mkRat (298411) 1000000))⟩,
    ⟨159, true, ((mkRat (12259) 62500))⟩,
    ⟨146, true, ((mkRat (114679) 500000))⟩,
    ⟨156, true, ((mkRat (139853) 1000000))⟩,
    ⟨456, true, ((mkRat (175231) 1000000))⟩,
    ⟨459, true, ((mkRat (94241) 500000))⟩,
    ⟨134, true, ((mkRat (149319) 500000))⟩,
    ⟨169, true, ((mkRat (18163) 100000))⟩,
    ⟨367, true, ((mkRat (188549) 1000000))⟩,
    ⟨26, true, ((mkRat (208963) 1000000))⟩,
    ⟨258, true, ((mkRat (67123) 125000))⟩,
    ⟨79, true, ((mkRat (147657) 1000000))⟩,
    ⟨479, true, ((mkRat (47723) 500000))⟩,
    ⟨16, true, ((mkRat (337407) 1000000))⟩,
    ⟨19, true, ((mkRat (196849) 500000))⟩,
    ⟨37, true, ((mkRat (488379) 1000000))⟩,
    ⟨48, true, ((mkRat (434327) 1000000))⟩,
    ⟨49, true, ((mkRat (187241) 500000))⟩,
    ⟨78, true, ((mkRat (333657) 1000000))⟩,
    ⟨124, true, ((mkRat (207679) 500000))⟩,
    ⟨135, true, ((mkRat (325853) 1000000))⟩,
    ⟨167, true, ((mkRat (36763) 100000))⟩,
    ⟨245, true, ((mkRat (372051) 1000000))⟩,
    ⟨247, true, ((mkRat (12937) 31250))⟩,
    ⟨257, true, ((mkRat (211733) 500000))⟩,
    ⟨345, true, ((mkRat (232451) 500000))⟩,
    ⟨347, true, ((mkRat (78789) 250000))⟩,
    ⟨459, true, ((mkRat (204577) 1000000))⟩,
    ⟨489, true, ((mkRat (64607) 500000))⟩,
    ⟨567, true, ((mkRat (133797) 1000000))⟩,
    ⟨235, true, ((mkRat (125931) 1000000))⟩,
    ⟨145, true, ((mkRat (55803) 500000))⟩,
    ⟨367, true, ((mkRat (7651) 40000))⟩,
    ⟨369, true, ((mkRat (6061) 40000))⟩,
    ⟨35, false, ((mkRat (418479) 1000000))⟩,
    ⟨568, true, ((mkRat (107859) 500000))⟩,
    ⟨569, true, ((mkRat (4989) 40000))⟩,
    ⟨157, false, ((mkRat (598761) 1000000))⟩,
    ⟨267, true, ((mkRat (24267) 125000))⟩,
    ⟨19, false, ((mkRat (315649) 500000))⟩,
    ⟨159, false, ((mkRat (412761) 1000000))⟩,
    ⟨239, true, ((mkRat (31751) 250000))⟩,
    ⟨279, true, ((mkRat (34713) 200000))⟩,
    ⟨368, true, ((mkRat (270279) 1000000))⟩,
    ⟨36, true, ((mkRat (52227) 250000))⟩,
    ⟨678, true, ((mkRat (149929) 1000000))⟩,
    ⟨46, true, ((mkRat (95589) 250000))⟩,
    ⟨256, true, ((mkRat (2093) 20000))⟩,
    ⟨149, true, ((mkRat (24261) 200000))⟩,
    ⟨69, true, ((mkRat (68987) 500000))⟩,
    ⟨39, true, ((mkRat (498407) 1000000))⟩,
    ⟨49, true, ((mkRat (390577) 1000000))⟩,
    ⟨247, true, ((mkRat (414951) 1000000))⟩,
    ⟨257, true, ((mkRat (432583) 1000000))⟩,
    ⟨348, true, ((mkRat (157607) 500000))⟩,
    ⟨357, true, ((mkRat (52259) 125000))⟩,
    ⟨359, true, ((mkRat (1477) 4000))⟩,
    ⟨147, true, ((mkRat (132473) 1000000))⟩,
    ⟨267, true, ((mkRat (38861) 200000))⟩,
    ⟨139, true, ((mkRat (109387) 500000))⟩,
    ⟨346, true, ((mkRat (98837) 500000))⟩,
    ⟨248, true, ((mkRat (158829) 500000))⟩,
    ⟨249, true, ((mkRat (75141) 500000))⟩,
    ⟨458, true, ((mkRat (128773) 500000))⟩,
    ⟨57, true, ((mkRat (71981) 500000))⟩,
    ⟨178, true, ((mkRat (125359) 1000000))⟩,
    ⟨279, true, ((mkRat (174981) 1000000))⟩,
    ⟨379, true, ((mkRat (16561) 125000))⟩,
    ⟨158, true, ((mkRat (75339) 250000))⟩,
    ⟨159, true, ((mkRat (207957) 1000000))⟩,
    ⟨146, true, ((mkRat (28829) 125000))⟩,
    ⟨156, true, ((mkRat (140757) 1000000))⟩,
    ⟨456, true, ((mkRat (44293) 250000))⟩,
    ⟨134, true, ((mkRat (154291) 500000))⟩,
    ⟨169, true, ((mkRat (187069) 1000000))⟩,
    ⟨367, true, ((mkRat (7867) 40000))⟩,
    ⟨26, true, ((mkRat (210233) 1000000))⟩,
    ⟨258, true, ((mkRat (268931) 500000))⟩,
    ⟨79, true, ((mkRat (74193) 500000))⟩,
    ⟨479, true, ((mkRat (96801) 1000000))⟩,
    ⟨16, true, ((mkRat (338311) 1000000))⟩,
    ⟨19, true, ((mkRat (405511) 1000000))⟩,
    ⟨48, true, ((mkRat (221773) 500000))⟩,
    ⟨78, true, ((mkRat (167193) 500000))⟩,
    ⟨124, true, ((mkRat (52079) 125000))⟩,
    ⟨135, true, ((mkRat (326757) 1000000))⟩,
    ⟨137, true, ((mkRat (222131) 500000))⟩,
    ⟨167, true, ((mkRat (373069) 1000000))⟩,
    ⟨245, true, ((mkRat (187411) 500000))⟩,
    ⟨247, true, ((mkRat (26379) 62500))⟩,
    ⟨257, true, ((mkRat (27047) 62500))⟩,
    ⟨345, true, ((mkRat (233923) 500000))⟩,
    ⟨357, true, ((mkRat (26467) 62500))⟩,
    ⟨459, true, ((mkRat (52927) 250000))⟩,
    ⟨489, true, ((mkRat (8137) 62500))⟩,
    ⟨567, true, ((mkRat (67337) 500000))⟩,
    ⟨235, true, ((mkRat (7877) 62500))⟩,
    ⟨145, true, ((mkRat (112237) 1000000))⟩,
    ⟨369, true, ((mkRat (152897) 1000000))⟩,
    ⟨35, false, ((mkRat (83107) 200000))⟩,
    ⟨568, true, ((mkRat (10811) 50000))⟩,
    ⟨569, true, ((mkRat (126411) 1000000))⟩,
    ⟨157, false, ((mkRat (597647) 1000000))⟩,
    ⟨267, true, ((mkRat (195551) 1000000))⟩,
    ⟨19, false, ((mkRat (630841) 1000000))⟩,
    ⟨239, true, ((mkRat (127083) 1000000))⟩,
    ⟨279, true, ((mkRat (87667) 500000))⟩,
    ⟨379, true, ((mkRat (33757) 250000))⟩,
    ⟨368, true, ((mkRat (270573) 1000000))⟩,
    ⟨36, true, ((mkRat (52321) 250000))⟩,
    ⟨678, true, ((mkRat (150219) 1000000))⟩,
    ⟨46, true, ((mkRat (96023) 250000))⟩,
    ⟨256, true, ((mkRat (104877) 1000000))⟩,
    ⟨149, true, ((mkRat (122639) 1000000))⟩,
    ⟨69, true, ((mkRat (34561) 250000))⟩,
    ⟨39, true, ((mkRat (20017) 40000))⟩,
    ⟨49, true, ((mkRat (99427) 250000))⟩,
    ⟨137, true, ((mkRat (223401) 500000))⟩,
    ⟨247, true, ((mkRat (422417) 1000000))⟩,
    ⟨257, true, ((mkRat (217551) 500000))⟩,
    ⟨348, true, ((mkRat (9881) 31250))⟩,
    ⟨357, true, ((mkRat (424349) 1000000))⟩,
    ⟨359, true, ((mkRat (93077) 250000))⟩,
    ⟨147, true, ((mkRat (133859) 1000000))⟩,
    ⟨267, true, ((mkRat (195613) 1000000))⟩,
    ⟨139, true, ((mkRat (28261) 125000))⟩,
    ⟨346, true, ((mkRat (39621) 200000))⟩,
    ⟨248, true, ((mkRat (16017) 50000))⟩,
    ⟨249, true, ((mkRat (151819) 1000000))⟩,
    ⟨458, true, ((mkRat (26003) 100000))⟩,
    ⟨57, true, ((mkRat (72377) 500000))⟩,
    ⟨178, true, ((mkRat (25201) 200000))⟩,
    ⟨279, true, ((mkRat (175699) 1000000))⟩,
    ⟨379, true, ((mkRat (3389) 25000))⟩,
    ⟨158, true, ((mkRat (304843) 1000000))⟩,
    ⟨159, true, ((mkRat (6621) 31250))⟩,
    ⟨146, true, ((mkRat (46159) 200000))⟩,
    ⟨156, true, ((mkRat (70481) 500000))⟩,
    ⟨456, true, ((mkRat (177813) 1000000))⟩,
    ⟨134, true, ((mkRat (309853) 1000000))⟩,
    ⟨169, true, ((mkRat (37679) 200000))⟩,
    ⟨367, true, ((mkRat (99699) 500000))⟩,
    ⟨26, true, ((mkRat (105317) 500000))⟩,
    ⟨258, true, ((mkRat (538099) 1000000))⟩,
    ⟨79, true, ((mkRat (74387) 500000))⟩,
    ⟨479, true, ((mkRat (97299) 1000000))⟩,
    ⟨16, true, ((mkRat (84629) 250000))⟩,
    ⟨19, true, ((mkRat (204713) 500000))⟩,
    ⟨48, true, ((mkRat (44603) 100000))⟩,
    ⟨78, true, ((mkRat (167387) 500000))⟩,
    ⟨124, true, ((mkRat (83359) 200000))⟩,
    ⟨135, true, ((mkRat (163481) 500000))⟩,
    ⟨137, true, ((mkRat (56831) 125000))⟩,
    ⟨167, true, ((mkRat (74879) 200000))⟩,
    ⟨245, true, ((mkRat (37569) 100000))⟩,
    ⟨247, true, ((mkRat (424817) 1000000))⟩,
    ⟨257, true, ((mkRat (108791) 250000))⟩,
    ⟨345, true, ((mkRat (234459) 500000))⟩,
    ⟨357, true, ((mkRat (6673) 15625))⟩,
    ⟨459, true, ((mkRat (53701) 250000))⟩,
    ⟨489, true, ((mkRat (16307) 125000))⟩,
    ⟨567, true, ((mkRat (67437) 500000))⟩,
    ⟨235, true, ((mkRat (126069) 1000000))⟩,
    ⟨145, true, ((mkRat (112409) 1000000))⟩,
    ⟨369, true, ((mkRat (19153) 125000))⟩,
    ⟨35, false, ((mkRat (414463) 1000000))⟩,
    ⟨568, true, ((mkRat (216311) 1000000))⟩,
    ⟨569, true, ((mkRat (6339) 50000))⟩,
    ⟨157, false, ((mkRat (298683) 500000))⟩,
    ⟨267, true, ((mkRat (98017) 500000))⟩,
    ⟨19, false, ((mkRat (25229) 40000))⟩,
    ⟨239, true, ((mkRat (25421) 200000))⟩,
    ⟨279, true, ((mkRat (10987) 62500))⟩,
    ⟨379, true, ((mkRat (137269) 1000000))⟩,
    ⟨368, true, ((mkRat (135419) 500000))⟩,
    ⟨36, true, ((mkRat (104723) 500000))⟩,
    ⟨678, true, ((mkRat (18793) 125000))⟩,
    ⟨46, true, ((mkRat (38451) 100000))⟩,
    ⟨256, true, ((mkRat (104933) 1000000))⟩,
    ⟨149, true, ((mkRat (61411) 500000))⟩,
    ⟨69, true, ((mkRat (138309) 1000000))⟩,
    ⟨39, true, ((mkRat (500979) 1000000))⟩,
    ⟨49, true, ((mkRat (100201) 250000))⟩,
    ⟨137, true, ((mkRat (456357) 1000000))⟩,
    ⟨247, true, ((mkRat (42491) 100000))⟩,
    ⟨257, true, ((mkRat (435841) 1000000))⟩,
    ⟨348, true, ((mkRat (39557) 125000))⟩,
    ⟨357, true, ((mkRat (53409) 125000))⟩,
    ⟨359, true, ((mkRat (93251) 250000))⟩,
    ⟨147, true, ((mkRat (134191) 1000000))⟩,
    ⟨267, true, ((mkRat (3921) 20000))⟩,
    ⟨139, true, ((mkRat (227189) 1000000))⟩,
    ⟨346, true, ((mkRat (198209) 1000000))⟩,
    ⟨248, true, ((mkRat (321063) 1000000))⟩,
    ⟨249, true, ((mkRat (76243) 500000))⟩,
    ⟨458, true, ((mkRat (260943) 1000000))⟩,
    ⟨57, true, ((mkRat (145123) 1000000))⟩,
    ⟨178, true, ((mkRat (126193) 1000000))⟩,
    ⟨279, true, ((mkRat (175897) 1000000))⟩,
    ⟨379, true, ((mkRat (68783) 500000))⟩,
    ⟨158, true, ((mkRat (38221) 125000))⟩,
    ⟨159, true, ((mkRat (53301) 250000))⟩,
    ⟨146, true, ((mkRat (7213) 31250))⟩,
    ⟨156, true, ((mkRat (17629) 125000))⟩,
    ⟨456, true, ((mkRat (178057) 1000000))⟩,
    ⟨134, true, ((mkRat (310019) 1000000))⟩,
    ⟨169, true, ((mkRat (188851) 1000000))⟩,
    ⟨367, true, ((mkRat (40083) 200000))⟩,
    ⟨26, true, ((mkRat (105369) 500000))⟩,
    ⟨258, true, ((mkRat (107637) 200000))⟩,
    ⟨79, true, ((mkRat (149027) 1000000))⟩,
    ⟨479, true, ((mkRat (19483) 200000))⟩,
    ⟨16, true, ((mkRat (169293) 500000))⟩,
    ⟨19, true, ((mkRat (205379) 500000))⟩,
    ⟨48, true, ((mkRat (446943) 1000000))⟩,
    ⟨78, true, ((mkRat (335027) 1000000))⟩,
    ⟨124, true, ((mkRat (26051) 62500))⟩,
    ⟨135, true, ((mkRat (40879) 125000))⟩,
    ⟨137, true, ((mkRat (91551) 200000))⟩,
    ⟨167, true, ((mkRat (374851) 1000000))⟩,
    ⟨245, true, ((mkRat (37599) 100000))⟩,
    ⟨247, true, ((mkRat (212899) 500000))⟩,
    ⟨257, true, ((mkRat (435857) 1000000))⟩,
    ⟨345, true, ((mkRat (234633) 500000))⟩,
    ⟨357, true, ((mkRat (428289) 1000000))⟩,
    ⟨459, true, ((mkRat (108017) 500000))⟩,
    ⟨489, true, ((mkRat (130553) 1000000))⟩,
    ⟨567, true, ((mkRat (67473) 500000))⟩,
    ⟨235, true, ((mkRat (126079) 1000000))⟩,
    ⟨145, true, ((mkRat (22493) 200000))⟩,
    ⟨369, true, ((mkRat (4791) 31250))⟩,
    ⟨35, false, ((mkRat (82823) 200000))⟩,
    ⟨568, true, ((mkRat (216351) 1000000))⟩,
    ⟨569, true, ((mkRat (25373) 200000))⟩,
    ⟨157, false, ((mkRat (597293) 1000000))⟩,
    ⟨267, true, ((mkRat (98103) 500000))⟩,
    ⟨19, false, ((mkRat (126139) 200000))⟩,
    ⟨239, true, ((mkRat (127111) 1000000))⟩,
    ⟨279, true, ((mkRat (175921) 1000000))⟩,
    ⟨379, true, ((mkRat (137959) 1000000))⟩,
    ⟨368, true, ((mkRat (67727) 250000))⟩,
    ⟨36, true, ((mkRat (41897) 200000))⟩,
    ⟨678, true, ((mkRat (75187) 500000))⟩,
    ⟨46, true, ((mkRat (384671) 1000000))⟩,
    ⟨256, true, ((mkRat (52477) 500000))⟩,
    ⟨149, true, ((mkRat (2457) 20000))⟩,
    ⟨69, true, ((mkRat (69167) 500000))⟩,
    ⟨39, true, ((mkRat (501131) 1000000))⟩,
    ⟨49, true, ((mkRat (201017) 500000))⟩,
    ⟨137, true, ((mkRat (114537) 250000))⟩,
    ⟨247, true, ((mkRat (212911) 500000))⟩,
    ⟨257, true, ((mkRat (218053) 500000))⟩,
    ⟨348, true, ((mkRat (316553) 1000000))⟩,
    ⟨357, true, ((mkRat (428361) 1000000))⟩,
    ⟨359, true, ((mkRat (373177) 1000000))⟩,
    ⟨147, true, ((mkRat (33571) 250000))⟩,
    ⟨267, true, ((mkRat (19621) 100000))⟩,
    ⟨139, true, ((mkRat (227379) 1000000))⟩,
    ⟨346, true, ((mkRat (198249) 1000000))⟩,
    ⟨248, true, ((mkRat (321329) 1000000))⟩,
    ⟨249, true, ((mkRat (152751) 1000000))⟩,
    ⟨458, true, ((mkRat (6531) 25000))⟩,
    ⟨57, true, ((mkRat (7263) 50000))⟩,
    ⟨178, true, ((mkRat (31567) 250000))⟩,
    ⟨279, true, ((mkRat (4399) 25000))⟩,
    ⟨379, true, ((mkRat (138031) 1000000))⟩,
    ⟨158, true, ((mkRat (153053) 500000))⟩,
    ⟨159, true, ((mkRat (213689) 1000000))⟩,
    ⟨146, true, ((mkRat (230819) 1000000))⟩,
    ⟨156, true, ((mkRat (141057) 1000000))⟩,
    ⟨456, true, ((mkRat (89071) 500000))⟩,
    ⟨134, true, ((mkRat (310041) 1000000))⟩,
    ⟨169, true, ((mkRat (47253) 250000))⟩,
    ⟨367, true, ((mkRat (200789) 1000000))⟩,
    ⟨26, true, ((mkRat (26347) 125000))⟩,
    ⟨258, true, ((mkRat (269107) 500000))⟩,
    ⟨79, true, ((mkRat (74543) 500000))⟩,
    ⟨479, true, ((mkRat (24363) 250000))⟩,
    ⟨16, true, ((mkRat (338611) 1000000))⟩,
    ⟨19, true, ((mkRat (411243) 1000000))⟩,
    ⟨48, true, ((mkRat (11181) 25000))⟩,
    ⟨78, true, ((mkRat (167543) 500000))⟩,
    ⟨124, true, ((mkRat (416819) 1000000))⟩,
    ⟨135, true, ((mkRat (327057) 1000000))⟩,
    ⟨137, true, ((mkRat (45841) 100000))⟩,
    ⟨167, true, ((mkRat (93753) 250000))⟩,
    ⟨245, true, ((mkRat (11753) 31250))⟩,
    ⟨247, true, ((mkRat (426163) 1000000))⟩,
    ⟨257, true, ((mkRat (43611) 100000))⟩,
    ⟨345, true, ((mkRat (469391) 1000000))⟩,
    ⟨357, true, ((mkRat (85747) 200000))⟩,
    ⟨459, true, ((mkRat (216509) 1000000))⟩,
    ⟨489, true, ((mkRat (16323) 125000))⟩,
    ⟨567, true, ((mkRat (13497) 100000))⟩,
    ⟨235, true, ((mkRat (126081) 1000000))⟩,
    ⟨145, true, ((mkRat (28121) 250000))⟩,
    ⟨369, true, ((mkRat (76669) 500000))⟩,
    ⟨35, false, ((mkRat (41399) 100000))⟩,
    ⟨568, true, ((mkRat (5409) 25000))⟩,
    ⟨569, true, ((mkRat (63443) 500000))⟩,
    ⟨157, false, ((mkRat (59727) 100000))⟩,
    ⟨136, false, ((mkRat (195727) 1000000))⟩,
    ⟨267, true, ((mkRat (196269) 1000000))⟩,
    ⟨19, false, ((mkRat (126137) 200000))⟩,
    ⟨239, true, ((mkRat (15889) 125000))⟩,
    ⟨279, true, ((mkRat (175967) 1000000))⟩,
    ⟨379, true, ((mkRat (27627) 200000))⟩,
    ⟨368, true, ((mkRat (135467) 500000))⟩,
    ⟨36, true, ((mkRat (419) 2000))⟩,
    ⟨678, true, ((mkRat (75193) 500000))⟩,
    ⟨46, true, ((mkRat (192359) 500000))⟩,
    ⟨256, true, ((mkRat (104959) 1000000))⟩,
    ⟨149, true, ((mkRat (24571) 200000))⟩,
    ⟨69, true, ((mkRat (138341) 1000000))⟩,
    ⟨39, true, ((mkRat (501179) 1000000))⟩,
    ⟨49, true, ((mkRat (402509) 1000000))⟩,
    ⟨137, true, ((mkRat (229257) 500000))⟩,
    ⟨247, true, ((mkRat (42617) 100000))⟩,
    ⟨257, true, ((mkRat (218099) 500000))⟩,
    ⟨348, true, ((mkRat (39573) 125000))⟩,
    ⟨357, true, ((mkRat (428759) 1000000))⟩,
    ⟨359, true, ((mkRat (46653) 125000))⟩,
    ⟨147, true, ((mkRat (1679) 12500))⟩,
    ⟨267, true, ((mkRat (196271) 1000000))⟩,
    ⟨139, true, ((mkRat (227419) 1000000))⟩,
    ⟨346, true, ((mkRat (198261) 1000000))⟩,
    ⟨248, true, ((mkRat (64283) 200000))⟩,
    ⟨249, true, ((mkRat (152853) 1000000))⟩,
    ⟨458, true, ((mkRat (261347) 1000000))⟩,
    ⟨57, true, ((mkRat (145311) 1000000))⟩,
    ⟨178, true, ((mkRat (126291) 1000000))⟩,
    ⟨279, true, ((mkRat (175981) 1000000))⟩,
    ⟨379, true, ((mkRat (27631) 200000))⟩,
    ⟨158, true, ((mkRat (306217) 1000000))⟩,
    ⟨159, true, ((mkRat (21387) 100000))⟩,
    ⟨156, true, ((mkRat (70533) 500000))⟩,
    ⟨456, true, ((mkRat (44543) 250000))⟩,
    ⟨134, true, ((mkRat (77511) 250000))⟩,
    ⟨169, true, ((mkRat (189071) 1000000))⟩,
    ⟨367, true, ((mkRat (6279) 31250))⟩,
    ⟨26, true, ((mkRat (105393) 500000))⟩,
    ⟨258, true, ((mkRat (33639) 62500))⟩,
    ⟨79, true, ((mkRat (74551) 500000))⟩,
    ⟨479, true, ((mkRat (12183) 125000))⟩,
    ⟨16, true, ((mkRat (16931) 50000))⟩,
    ⟨19, true, ((mkRat (12857) 31250))⟩,
    ⟨48, true, ((mkRat (447347) 1000000))⟩,
    ⟨78, true, ((mkRat (167551) 500000))⟩,
    ⟨135, true, ((mkRat (163533) 500000))⟩,
    ⟨137, true, ((mkRat (229287) 500000))⟩,
    ⟨167, true, ((mkRat (375071) 1000000))⟩,
    ⟨245, true, ((mkRat (376131) 1000000))⟩,
    ⟨247, true, ((mkRat (213149) 500000))⟩,
    ⟨257, true, ((mkRat (2181) 5000))⟩,
    ⟨345, true, ((mkRat (469433) 1000000))⟩,
    ⟨357, true, ((mkRat (214449) 500000))⟩,
    ⟨459, true, ((mkRat (216691) 1000000))⟩,
    ⟨489, true, ((mkRat (32649) 250000))⟩,
    ⟨567, true, ((mkRat (134979) 1000000))⟩,
    ⟨235, true, ((mkRat (63041) 500000))⟩,
    ⟨145, true, ((mkRat (11249) 100000))⟩,
    ⟨369, true, ((mkRat (30669) 200000))⟩,
    ⟨35, false, ((mkRat (103487) 250000))⟩,
    ⟨568, true, ((mkRat (54091) 250000))⟩,
    ⟨569, true, ((mkRat (126891) 1000000))⟩,
    ⟨157, false, ((mkRat (298631) 500000))⟩,
    ⟨267, true, ((mkRat (196293) 1000000))⟩,
    ⟨239, true, ((mkRat (127113) 1000000))⟩,
    ⟨279, true, ((mkRat (10999) 62500))⟩,
    ⟨379, true, ((mkRat (34547) 250000))⟩,
    ⟨368, true, ((mkRat (270941) 1000000))⟩,
    ⟨36, true, ((mkRat (6547) 31250))⟩,
    ⟨678, true, ((mkRat (150389) 1000000))⟩,
    ⟨46, true, ((mkRat (12023) 31250))⟩,
    ⟨256, true, ((mkRat (52481) 500000))⟩,
    ⟨149, true, ((mkRat (15357) 125000))⟩,
    ⟨69, true, ((mkRat (17293) 125000))⟩,
    ⟨39, true, ((mkRat (501193) 1000000))⟩,
    ⟨49, true, ((mkRat (402691) 1000000))⟩,
    ⟨137, true, ((mkRat (458607) 1000000))⟩,
    ⟨247, true, ((mkRat (426301) 1000000))⟩,
    ⟨257, true, ((mkRat (218117) 500000))⟩,
    ⟨348, true, ((mkRat (79149) 250000))⟩,
    ⟨357, true, ((mkRat (428907) 1000000))⟩,
    ⟨359, true, ((mkRat (93309) 250000))⟩,
    ⟨147, true, ((mkRat (134331) 1000000))⟩,
    ⟨139, true, ((mkRat (227427) 1000000))⟩,
    ⟨346, true, ((mkRat (39653) 200000))⟩,
    ⟨248, true, ((mkRat (321447) 1000000))⟩,
    ⟨249, true, ((mkRat (152893) 1000000))⟩,
    ⟨458, true, ((mkRat (261383) 1000000))⟩,
    ⟨57, true, ((mkRat (145329) 1000000))⟩,
    ⟨178, true, ((mkRat (63149) 500000))⟩,
    ⟨279, true, ((mkRat (175989) 1000000))⟩,
    ⟨379, true, ((mkRat (27639) 200000))⟩,
    ⟨158, true, ((mkRat (306257) 1000000))⟩,
    ⟨159, true, ((mkRat (213937) 1000000))⟩,
    ⟨156, true, ((mkRat (141069) 1000000))⟩,
    ⟨456, true, ((mkRat (178183) 1000000))⟩,
    ⟨169, true, ((mkRat (189093) 1000000))⟩,
    ⟨367, true, ((mkRat (10049) 50000))⟩,
    ⟨26, true, ((mkRat (21079) 100000))⟩,
    ⟨79, true, ((mkRat (149107) 1000000))⟩,
    ⟨479, true, ((mkRat (24367) 250000))⟩,
    ⟨16, true, ((mkRat (338623) 1000000))⟩,
    ⟨19, true, ((mkRat (411491) 1000000))⟩,
    ⟨48, true, ((mkRat (447383) 1000000))⟩,
    ⟨78, true, ((mkRat (335107) 1000000))⟩,
    ⟨135, true, ((mkRat (327069) 1000000))⟩,
    ⟨167, true, ((mkRat (375093) 1000000))⟩,
    ⟨247, true, ((mkRat (8527) 20000))⟩,
    ⟨345, true, ((mkRat (58681) 125000))⟩,
    ⟨459, true, ((mkRat (5419) 25000))⟩,
    ⟨489, true, ((mkRat (130599) 1000000))⟩,
    ⟨567, true, ((mkRat (67491) 500000))⟩,
    ⟨369, true, ((mkRat (38337) 250000))⟩,
    ⟨35, false, ((mkRat (413933) 1000000))⟩,
    ⟨568, true, ((mkRat (43273) 200000))⟩,
    ⟨157, false, ((mkRat (29863) 50000))⟩,
    ⟨267, true, ((mkRat (98151) 500000))⟩,
    ⟨368, true, ((mkRat (54189) 200000))⟩,
    ⟨36, true, ((mkRat (104753) 500000))⟩,
    ⟨678, true, ((mkRat (15039) 100000))⟩,
    ⟨46, true, ((mkRat (192371) 500000))⟩,
    ⟨69, true, ((mkRat (27669) 200000))⟩,
    ⟨39, true, ((mkRat (501199) 1000000))⟩,
    ⟨49, true, ((mkRat (10069) 25000))⟩,
    ⟨257, true, ((mkRat (218123) 500000))⟩,
    ⟨348, true, ((mkRat (316599) 1000000))⟩,
    ⟨357, true, ((mkRat (214481) 500000))⟩,
    ⟨147, true, ((mkRat (67167) 500000))⟩,
    ⟨346, true, ((mkRat (198267) 1000000))⟩,
    ⟨248, true, ((mkRat (321457) 1000000))⟩,
    ⟨249, true, ((mkRat (38227) 250000))⟩,
    ⟨458, true, ((mkRat (65349) 250000))⟩,
    ⟨57, true, ((mkRat (18167) 125000))⟩,
    ⟨178, true, ((mkRat (1263) 10000))⟩,
    ⟨279, true, ((mkRat (175991) 1000000))⟩,
    ⟨158, true, ((mkRat (30627) 100000))⟩,
    ⟨156, true, ((mkRat (141071) 1000000))⟩,
    ⟨456, true, ((mkRat (178187) 1000000))⟩,
    ⟨169, true, ((mkRat (189101) 1000000))⟩,
    ⟨26, true, ((mkRat (210791) 1000000))⟩,
    ⟨258, true, ((mkRat (538229) 1000000))⟩,
    ⟨479, true, ((mkRat (9747) 100000))⟩,
    ⟨16, true, ((mkRat (2709) 8000))⟩,
    ⟨48, true, ((mkRat (111849) 250000))⟩,
    ⟨135, true, ((mkRat (327071) 1000000))⟩,
    ⟨167, true, ((mkRat (375101) 1000000))⟩,
    ⟨247, true, ((mkRat (426369) 1000000))⟩,
    ⟨345, true, ((mkRat (234727) 500000))⟩,
    ⟨459, true, ((mkRat (108393) 500000))⟩,
    ⟨567, true, ((mkRat (134983) 1000000))⟩,
    ⟨369, true, ((mkRat (153349) 1000000))⟩,
    ⟨58, false, ((mkRat (103933) 500000))⟩,
    ⟨157, false, ((mkRat (597259) 1000000))⟩,
    ⟨267, true, ((mkRat (98153) 500000))⟩,
    ⟨46, true, ((mkRat (48093) 125000))⟩,
    ⟨256, true, ((mkRat (104963) 1000000))⟩,
    ⟨39, true, ((mkRat (1253) 2500))⟩,
    ⟨49, true, ((mkRat (201393) 500000))⟩,
    ⟨257, true, ((mkRat (109063) 250000))⟩,
    ⟨249, true, ((mkRat (152913) 1000000))⟩,
    ⟨279, true, ((mkRat (175993) 1000000))⟩,
    ⟨169, true, ((mkRat (11819) 62500))⟩,
    ⟨26, true, ((mkRat (26349) 125000))⟩,
    ⟨167, true, ((mkRat (5861) 15625))⟩,
    ⟨247, true, ((mkRat (53297) 125000))⟩,
    ⟨126, false, ((mkRat (89157) 500000))⟩,
    ⟨356, false, ((mkRat (98083) 500000))⟩,
    ⟨267, true, ((mkRat (196307) 1000000))⟩,
    ⟨246, false, ((mkRat (197461) 1000000))⟩]
theorem bittt_node_rmmppppmmmmpppmmmpEndRecords_eq : bittt_node_rmmppppmmmmpppmmmpEndRecords = bittt_node_rmmppppmmmmpppmmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmmmpEndArea0_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea1_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea2_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea3_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea4_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea5_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea6_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea7_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea8_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea9_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea10_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea11_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea12_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea13_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea14_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea15_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea16_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea17_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea18_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea19_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea20_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea21_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea22_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea23_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea24_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea25_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea26_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea27_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (324,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea28_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (336,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea29_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (348,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea30_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (360,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea31_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (372,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea32_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (384,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea33_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (396,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea34_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (408,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea35_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (420,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea36_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (432,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea37_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (444,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea38_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (456,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea39_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (468,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea40_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (480,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea41_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (492,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea42_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (504,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea43_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (516,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea44_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (528,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea45_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (540,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea46_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (552,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea47_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 bittt_node_rmmppppmmmmpppmmmpEndRecords (564,9) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmmpEndArea_checked :
    bittt_node_rmmppppmmmmpppmmmpEnd.area.check .bittt bittt_node_rmmppppmmmmpppmmmpEndInput bittt_node_rmmppppmmmmpppmmmpEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmmmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 9)] bittt_node_rmmppppmmmmpppmmmpEndRecords_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmmpEndArea0_checked, bittt_node_rmmppppmmmmpppmmmpEndArea1_checked, bittt_node_rmmppppmmmmpppmmmpEndArea2_checked, bittt_node_rmmppppmmmmpppmmmpEndArea3_checked, bittt_node_rmmppppmmmmpppmmmpEndArea4_checked, bittt_node_rmmppppmmmmpppmmmpEndArea5_checked, bittt_node_rmmppppmmmmpppmmmpEndArea6_checked, bittt_node_rmmppppmmmmpppmmmpEndArea7_checked, bittt_node_rmmppppmmmmpppmmmpEndArea8_checked, bittt_node_rmmppppmmmmpppmmmpEndArea9_checked, bittt_node_rmmppppmmmmpppmmmpEndArea10_checked, bittt_node_rmmppppmmmmpppmmmpEndArea11_checked, bittt_node_rmmppppmmmmpppmmmpEndArea12_checked, bittt_node_rmmppppmmmmpppmmmpEndArea13_checked, bittt_node_rmmppppmmmmpppmmmpEndArea14_checked, bittt_node_rmmppppmmmmpppmmmpEndArea15_checked, bittt_node_rmmppppmmmmpppmmmpEndArea16_checked, bittt_node_rmmppppmmmmpppmmmpEndArea17_checked, bittt_node_rmmppppmmmmpppmmmpEndArea18_checked, bittt_node_rmmppppmmmmpppmmmpEndArea19_checked, bittt_node_rmmppppmmmmpppmmmpEndArea20_checked, bittt_node_rmmppppmmmmpppmmmpEndArea21_checked, bittt_node_rmmppppmmmmpppmmmpEndArea22_checked, bittt_node_rmmppppmmmmpppmmmpEndArea23_checked, bittt_node_rmmppppmmmmpppmmmpEndArea24_checked, bittt_node_rmmppppmmmmpppmmmpEndArea25_checked, bittt_node_rmmppppmmmmpppmmmpEndArea26_checked, bittt_node_rmmppppmmmmpppmmmpEndArea27_checked, bittt_node_rmmppppmmmmpppmmmpEndArea28_checked, bittt_node_rmmppppmmmmpppmmmpEndArea29_checked, bittt_node_rmmppppmmmmpppmmmpEndArea30_checked, bittt_node_rmmppppmmmmpppmmmpEndArea31_checked, bittt_node_rmmppppmmmmpppmmmpEndArea32_checked, bittt_node_rmmppppmmmmpppmmmpEndArea33_checked, bittt_node_rmmppppmmmmpppmmmpEndArea34_checked, bittt_node_rmmppppmmmmpppmmmpEndArea35_checked, bittt_node_rmmppppmmmmpppmmmpEndArea36_checked, bittt_node_rmmppppmmmmpppmmmpEndArea37_checked, bittt_node_rmmppppmmmmpppmmmpEndArea38_checked, bittt_node_rmmppppmmmmpppmmmpEndArea39_checked, bittt_node_rmmppppmmmmpppmmmpEndArea40_checked, bittt_node_rmmppppmmmmpppmmmpEndArea41_checked, bittt_node_rmmppppmmmmpppmmmpEndArea42_checked, bittt_node_rmmppppmmmmpppmmmpEndArea43_checked, bittt_node_rmmppppmmmmpppmmmpEndArea44_checked, bittt_node_rmmppppmmmmpppmmmpEndArea45_checked, bittt_node_rmmppppmmmmpppmmmpEndArea46_checked, bittt_node_rmmppppmmmmpppmmmpEndArea47_checked]

theorem bittt_node_rmmppppmmmmpppmmmpEnd_checked : bittt_node_rmmppppmmmmpppmmmpEnd.check .bittt bittt_node_rmmppppmmmmpppmmmpEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))) = true := by
  apply WeightedLeaf.check_of_parts bittt_node_rmmppppmmmmpppmmmpEndSigns_checked bittt_node_rmmppppmmmmpppmmmpEndArea_checked
  rw [← bittt_node_rmmppppmmmmpppmmmpEndRecords_eq]
  decide +kernel

def bittt_node_rmmppppmmmmpppmmmp : Branch :=
  .refine bittt_node_rmmppppmmmmpppmmmpStage0 (.refine bittt_node_rmmppppmmmmpppmmmpStage1 (.weighted bittt_node_rmmppppmmmmpppmmmpEnd))

theorem bittt_node_rmmppppmmmmpppmmmp_checked : bittt_node_rmmppppmmmmpppmmmp.check .bittt [((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (496059) 1000000)), ((mkRat (183829) 500000), (mkRat (792861) 1000000)), ((mkRat (237893) 1000000), (mkRat (137437) 250000)), ((mkRat (388683) 500000), 1), ((mkRat (9259) 20000), (mkRat (880161) 1000000)), ((mkRat (511561) 1000000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (108471) 250000), (mkRat (211857) 250000)), ((mkRat (234323) 500000), (mkRat (794297) 1000000))] (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))) = true := by
  change bittt_node_rmmppppmmmmpppmmmpStage0.check .bittt bittt_node_rmmppppmmmmpppmmmpStage0Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))) && (bittt_node_rmmppppmmmmpppmmmpStage1.check .bittt bittt_node_rmmppppmmmmpppmmmpStage1Input (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))) && (bittt_node_rmmppppmmmmpppmmmpEnd.check .bittt bittt_node_rmmppppmmmmpppmmmpEndInput (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 7, 9) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))))) = true
  rw [bittt_node_rmmppppmmmmpppmmmpStage0_checked, bittt_node_rmmppppmmmmpppmmmpStage1_checked, bittt_node_rmmppppmmmmpppmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
