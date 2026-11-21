module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmmppppmmmmpppmmp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmmppppmmmmpppmmpEnd : AreaLeaf :=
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
    .support ⟨(1, 5, 9), [], 7, ((5, 7, 9), true)⟩ 3 7 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 9), [], 1, ((1, 6, 9), true)⟩ 4 1 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩],
    ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 6) false [5], ((mkRat (279) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (2010171) 3906250))),
    (.floor (0, 1, 8) false, ((mkRat (171264973) 500000000))),
    (.floor (0, 1, 9) false, ((mkRat (146563431) 500000000))),
    (.floor (0, 3, 4) true, ((mkRat (915969524779) 1000000000000))),
    (.floor (0, 3, 5) true, ((mkRat (181114914193) 1000000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.floor (0, 3, 8) true, ((mkRat (718891292591) 1000000000000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 6) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) true [], ((mkRat (93) 1000))),
    (.floor (3, 4, 5) true, ((mkRat (168180624447) 500000000000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (446379) 500000))),
    (.cap (0, 1, 7) false .box, ((mkRat (446379) 500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989148819439) 1000000000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (101500566469) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (12545613591) 15625000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (948586452529) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (119061637817) 125000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (392883338663) 500000000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (96863682087) 125000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (538966139901) 1000000000000))),
    (.cap (1, 3, 5) false .box, ((mkRat (117589716907) 200000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (825145063129) 1000000000000))),
    (.cap (1, 4, 7) false .box, ((mkRat (49997622453) 125000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (64428569137) 125000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (86894711169) 125000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (69515589769) 100000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (97114964239) 125000000000))),
    (.cap (5, 7, 8) true .box, ((mkRat (74661707793) 125000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [46, 8, 12], ⟨areaIndex (3, 4, 5), false, ((mkRat (357517) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [49, 37, 19], ⟨areaIndex (0, 3, 9), false, ((mkRat (762587) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [56, 40, 27], ⟨areaIndex (1, 4, 9), false, ((mkRat (213981) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [7, 16, 11, 12, 51], ⟨areaIndex (0, 3, 5), true, ((mkRat (38699) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 8⟩), [7, 16, 11, 12, 47], ⟨areaIndex (0, 4, 8), true, ((mkRat (74897) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 7⟩), [22, 1, 24, 0, 45], ⟨areaIndex (1, 3, 4), true, ((mkRat (226573) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [67, 9, 21, 7, 44], ⟨areaIndex (3, 4, 6), true, ((mkRat (5951) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [29, 0, 67, 10, 46], ⟨areaIndex (1, 3, 7), true, ((mkRat (259657) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 8⟩), [30, 0, 67, 11, 46], ⟨areaIndex (1, 3, 8), true, ((mkRat (180209) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [68, 65, 32, 7, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (75671) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 6, 8⟩), [33, 21, 32, 70, 54], ⟨areaIndex (3, 6, 8), true, ((mkRat (2606) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [29, 1, 24, 7, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (147771) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [28, 16, 33, 12, 47], ⟨areaIndex (4, 5, 8), true, ((mkRat (188813) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [29, 27, 40, 69, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (125243) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [20, 66, 33, 1, 70, 12, 46], ⟨areaIndex (1, 5, 8), true, ((mkRat (91819) 500000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [24, 17, 40, 2, 27, 12, 64], ⟨areaIndex (0, 5, 7), true, ((mkRat (202097) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 4 7 9), [40, 3, 27, 13, 26, 18, 56], ⟨areaIndex (0, 6, 9), true, ((mkRat (37841) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 5 6), [20, 18, 32, 4, 21, 77, 48], ⟨areaIndex (1, 5, 6), true, ((mkRat (115329) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [28, 18, 32, 14, 68, 77, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (149301) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [24, 19, 40, 5, 27, 66, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (110547) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [29, 2, 14, 20, 10, 23, 46], ⟨areaIndex (1, 5, 7), true, ((mkRat (248213) 1000000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [7, 27, 29, 6, 10, 81, 50], ⟨areaIndex (1, 3, 9), true, ((mkRat (51919) 250000))⟩⟩,
    ⟨.relation (.six 3 8 0 5 6 7), [15, 36, 18, 33, 77, 72, 49], ⟨areaIndex (5, 6, 7), true, ((mkRat (112691) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 3 5 8), [20, 41, 33, 81, 76, 31, 55], ⟨areaIndex (4, 5, 9), true, ((mkRat (145119) 1000000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 38, 73, 18, 1, 34, 46], ⟨areaIndex (1, 6, 7), true, ((mkRat (5807) 25000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 40, 7, 27, 1, 75, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (59883) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 41, 73, 19, 1, 37, 46], ⟨areaIndex (1, 8, 9), true, ((mkRat (5089) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [79, 2, 15], ⟨areaIndex (0, 1, 6), true, ((mkRat (301329) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [76, 2, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (184819) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [34, 71, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (168671) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [80, 12, 15], ⟨areaIndex (0, 4, 6), true, ((mkRat (335301) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 7)), [50, 12, 77], ⟨areaIndex (4, 5, 7), false, ((mkRat (657397) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [74, 12, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (374813) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [85, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (331119) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 95, 87], ⟨areaIndex (0, 4, 7), true, ((mkRat (361767) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 50, 87], ⟨areaIndex (0, 4, 9), false, ((mkRat (560079) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [32, 21, 79], ⟨areaIndex (1, 3, 5), true, ((mkRat (301329) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [37, 83, 88], ⟨areaIndex (1, 3, 8), true, ((mkRat (50307) 125000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [40, 81, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (296547) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 75, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (311243) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 34, 84], ⟨areaIndex (3, 5, 7), true, ((mkRat (298691) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [44, 98, 65, 2, 96, 100, 101], ⟨areaIndex (4, 5, 7), true, ((mkRat (442197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [44, 98, 65, 2, 94, 25, 30], ⟨areaIndex (4, 5, 8), true, ((mkRat (41499) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [44, 98, 65, 2, 95, 81, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (88587) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 7, 9, false⟩, [44, 98, 65, 2, 87, 27, 75], ⟨areaIndex (5, 7, 9), true, ((mkRat (166029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [44, 21, 71, 89, 7, 73], ⟨areaIndex (3, 4, 6), true, ((mkRat (72759) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [44, 21, 71, 89, 96, 100, 101], ⟨areaIndex (4, 6, 7), true, ((mkRat (345987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [44, 21, 71, 89, 95, 81, 31], ⟨areaIndex (4, 6, 9), true, ((mkRat (120779) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 9, false⟩, [44, 21, 71, 89, 87, 27, 75], ⟨areaIndex (6, 7, 9), true, ((mkRat (25077) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 5, 8, true⟩, [63, 35, 78, 71, 16, 33, 42], ⟨areaIndex (5, 6, 8), true, ((mkRat (21229) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 5, 0, 3, false⟩, [50, 103, 77, 12, 7, 91], ⟨areaIndex (0, 3, 5), true, ((mkRat (45457) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 3, false⟩, [97, 105, 17, 12, 44, 73, 83], ⟨areaIndex (1, 3, 5), false, ((mkRat (512719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [97, 105, 17, 12, 46, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (322607) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [97, 105, 17, 12, 18, 108, 110], ⟨areaIndex (5, 6, 7), true, ((mkRat (28077) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 1, 4, true⟩, [52, 43, 19, 87, 1, 100, 25], ⟨areaIndex (1, 4, 9), true, ((mkRat (29357) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 3, 8, false⟩, [113, 32, 79, 21, 99, 33], ⟨areaIndex (3, 6, 8), true, ((mkRat (198881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 5, true⟩, [113, 32, 79, 21, 23, 114], ⟨areaIndex (4, 5, 6), false, ((mkRat (9857) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [56, 40, 27, 116, 0, 7, 91], ⟨areaIndex (0, 3, 9), true, ((mkRat (277403) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 4, false⟩, [56, 40, 27, 116, 1, 50], ⟨areaIndex (0, 4, 9), false, ((mkRat (24397) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [56, 40, 27, 116, 89, 92, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (12361) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [56, 40, 27, 116, 69, 101], ⟨areaIndex (3, 7, 9), true, ((mkRat (6637) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 6, 7, false⟩, [56, 40, 27, 116, 86, 108], ⟨areaIndex (6, 7, 9), true, ((mkRat (134453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 8), 9, 3, 5, true⟩, [57, 43, 88, 27, 98, 102, 33], ⟨areaIndex (3, 5, 9), true, ((mkRat (370493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [114, 80, 32, 107, 7, 112], ⟨areaIndex (0, 3, 6), true, ((mkRat (91643) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [114, 80, 32, 107, 101, 102], ⟨areaIndex (3, 6, 7), true, ((mkRat (112227) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 5, false⟩, [58, 40, 122, 31, 98, 23, 82], ⟨areaIndex (1, 5, 9), true, ((mkRat (28327) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [60, 111, 117, 32, 7, 12, 94], ⟨areaIndex (0, 4, 6), true, ((mkRat (175803) 500000))⟩⟩,
    ⟨.barycentric ⟨(5, 7, 8), 9, 1, 4, true⟩, [61, 43, 42, 106, 23, 100, 25], ⟨areaIndex (1, 4, 9), true, ((mkRat (31173) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [127, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (65527) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [126, 125, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (388513) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [49, 119, 19], ⟨areaIndex (3, 8, 9), false, ((mkRat (300781) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [103, 12, 77], ⟨areaIndex (0, 4, 7), true, ((mkRat (368647) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [104, 12, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (78699) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [105, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (181587) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [120, 12, 17], ⟨areaIndex (4, 5, 9), false, ((mkRat (15097) 50000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [40, 129, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (77673) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 122, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (15937) 50000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 109, 123], ⟨areaIndex (4, 6, 7), true, ((mkRat (43529) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 17, 119, 12, 120], ⟨areaIndex (0, 3, 5), true, ((mkRat (11213) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [12, 121, 128, 17, 120], ⟨areaIndex (0, 5, 6), true, ((mkRat (10471) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [73, 140, 98, 7, 44], ⟨areaIndex (3, 4, 5), true, ((mkRat (401963) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [73, 125, 21, 7, 44], ⟨areaIndex (3, 4, 6), true, ((mkRat (156093) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 7⟩), [138, 0, 73, 131, 46], ⟨areaIndex (1, 3, 7), true, ((mkRat (339713) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [143, 140, 32, 7, 114], ⟨areaIndex (0, 3, 6), true, ((mkRat (199843) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 5, 8⟩), [30, 98, 33, 73, 114], ⟨areaIndex (1, 3, 8), true, ((mkRat (448187) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [138, 1, 137, 7, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (329899) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [143, 115, 32, 139, 118], ⟨areaIndex (3, 6, 7), true, ((mkRat (34429) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 5, 7⟩), [31, 106, 124, 40, 136], ⟨areaIndex (3, 7, 9), true, ((mkRat (165253) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [98, 134, 33, 1, 146, 12, 46], ⟨areaIndex (1, 5, 8), true, ((mkRat (11363) 50000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 7 9), [144, 135, 149, 1, 27, 7, 50], ⟨areaIndex (1, 3, 9), true, ((mkRat (235097) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [137, 17, 40, 2, 27, 12, 64], ⟨areaIndex (0, 5, 7), true, ((mkRat (215871) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [142, 18, 32, 133, 143, 152, 48], ⟨areaIndex (4, 5, 6), true, ((mkRat (173923) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 4 7 9), [137, 19, 40, 90, 27, 134, 52], ⟨areaIndex (1, 4, 9), true, ((mkRat (64437) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [98, 121, 32, 130, 21, 17, 63], ⟨areaIndex (1, 5, 6), true, ((mkRat (129447) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 8), [12, 146, 16, 147, 134, 98, 44], ⟨areaIndex (4, 5, 8), true, ((mkRat (213869) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 9), [12, 151, 17, 147, 135, 98, 44], ⟨areaIndex (4, 5, 9), true, ((mkRat (181437) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [31, 2, 135, 98, 119, 23, 46], ⟨areaIndex (1, 5, 9), true, ((mkRat (85771) 500000))⟩⟩,
    ⟨.relation (.six 1 9 0 3 4 7), [7, 27, 138, 130, 131, 154, 50], ⟨areaIndex (1, 3, 9), true, ((mkRat (251639) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 1 3 5 8), [98, 39, 33, 137, 150, 138, 93], ⟨areaIndex (1, 3, 8), true, ((mkRat (240403) 500000))⟩⟩,
    ⟨.relation (.six 6 7 0 1 3 4), [0, 139, 147, 18, 1, 148, 46], ⟨areaIndex (1, 6, 7), true, ((mkRat (288289) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [0, 40, 7, 27, 1, 149, 53], ⟨areaIndex (0, 7, 9), true, ((mkRat (306319) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 3 4), [0, 41, 147, 19, 1, 37, 46], ⟨areaIndex (1, 8, 9), true, ((mkRat (105011) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [155, 2, 141], ⟨areaIndex (0, 1, 6), true, ((mkRat (327157) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [158, 2, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (178771) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [46, 140, 12], ⟨areaIndex (3, 4, 5), false, ((mkRat (38489) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [148, 145, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (430559) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [153, 12, 141], ⟨areaIndex (0, 4, 6), true, ((mkRat (371633) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [156, 12, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (399869) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [157, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (367437) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 170, 162], ⟨areaIndex (0, 4, 7), true, ((mkRat (191689) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 50, 170], ⟨areaIndex (0, 7, 9), false, ((mkRat (492057) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [32, 21, 155], ⟨areaIndex (1, 3, 5), true, ((mkRat (315447) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [40, 154, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (157437) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 8)), [166, 33, 156], ⟨areaIndex (3, 4, 8), true, ((mkRat (58409) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 149, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (351253) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 148, 115], ⟨areaIndex (3, 5, 7), true, ((mkRat (371101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [44, 173, 140, 2, 171, 174, 176], ⟨areaIndex (4, 5, 7), true, ((mkRat (478331) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [44, 173, 140, 2, 169, 25, 175], ⟨areaIndex (4, 5, 8), true, ((mkRat (222163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [44, 173, 140, 2, 170, 154, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (201233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [44, 21, 145, 164, 7, 147], ⟨areaIndex (3, 4, 6), true, ((mkRat (33853) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 9, false⟩, [44, 21, 145, 164, 119, 159], ⟨areaIndex (3, 6, 9), true, ((mkRat (28531) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [44, 21, 145, 164, 171, 174, 176], ⟨areaIndex (4, 6, 7), true, ((mkRat (187639) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [44, 21, 145, 164, 170, 154, 31], ⟨areaIndex (4, 6, 9), true, ((mkRat (64809) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 7, 9, false⟩, [44, 21, 145, 164, 162, 27, 149], ⟨areaIndex (6, 7, 9), true, ((mkRat (141699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 5, 8, true⟩, [63, 182, 121, 145, 16, 33, 42], ⟨areaIndex (5, 6, 8), true, ((mkRat (62217) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 4, true⟩, [50, 40, 162, 170, 1, 174], ⟨areaIndex (1, 4, 9), true, ((mkRat (130547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 3, false⟩, [120, 180, 17, 12, 44, 147, 159], ⟨areaIndex (1, 3, 5), false, ((mkRat (88321) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 7, false⟩, [120, 180, 17, 12, 45, 174, 27], ⟨areaIndex (1, 5, 7), false, ((mkRat (29669) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [120, 180, 17, 12, 46, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (297183) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 8, true⟩, [120, 180, 17, 12, 49, 59, 132], ⟨areaIndex (3, 5, 8), false, ((mkRat (388407) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [120, 180, 17, 12, 18, 183, 185], ⟨areaIndex (5, 6, 7), true, ((mkRat (156083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 3, 8, false⟩, [188, 32, 155, 21, 160, 33], ⟨areaIndex (3, 6, 8), true, ((mkRat (15463) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 3), 6, 4, 5, true⟩, [188, 32, 155, 21, 23, 190], ⟨areaIndex (4, 5, 6), false, ((mkRat (8111) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [56, 40, 27, 187, 0, 7, 167], ⟨areaIndex (0, 3, 9), true, ((mkRat (24187) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [56, 40, 27, 187, 164, 168, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (212229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 6, 7, false⟩, [56, 40, 27, 187, 161, 183], ⟨areaIndex (6, 7, 9), true, ((mkRat (77143) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 8), 9, 3, 5, true⟩, [57, 43, 163, 27, 173, 177, 33], ⟨areaIndex (3, 5, 9), true, ((mkRat (24693) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [190, 153, 32, 181, 7, 140], ⟨areaIndex (0, 3, 6), true, ((mkRat (13947) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [190, 153, 32, 181, 176, 177], ⟨areaIndex (3, 6, 7), true, ((mkRat (160643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [191, 186, 193, 32, 7, 12, 169], ⟨areaIndex (0, 4, 6), true, ((mkRat (393393) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [200, 199, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (95359) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [49, 195, 19], ⟨areaIndex (3, 8, 9), false, ((mkRat (7841) 31250))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [178, 12, 152], ⟨areaIndex (0, 4, 7), true, ((mkRat (393601) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [179, 12, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (408163) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [180, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (387233) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [40, 187, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (316547) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [181, 32, 153], ⟨areaIndex (3, 4, 5), true, ((mkRat (109047) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 200, 192], ⟨areaIndex (3, 5, 7), true, ((mkRat (204863) 500000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 184, 197], ⟨areaIndex (4, 6, 7), true, ((mkRat (47113) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 17, 195, 12, 120], ⟨areaIndex (0, 3, 5), true, ((mkRat (28983) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 8, 9⟩), [49, 120, 7, 19, 195], ⟨areaIndex (0, 4, 8), false, ((mkRat (624581) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [12, 196, 201, 17, 120], ⟨areaIndex (0, 5, 6), true, ((mkRat (115429) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [147, 199, 21, 7, 44], ⟨areaIndex (3, 4, 6), true, ((mkRat (88939) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [214, 211, 32, 7, 190], ⟨areaIndex (0, 3, 6), true, ((mkRat (230059) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 5, 7⟩), [176, 173, 209, 147, 190], ⟨areaIndex (1, 3, 7), true, ((mkRat (82767) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 5, 8⟩), [175, 173, 33, 147, 190], ⟨areaIndex (1, 3, 8), true, ((mkRat (135049) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [176, 1, 207, 7, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (21169) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [173, 12, 23, 211, 190], ⟨areaIndex (0, 1, 5), true, ((mkRat (94707) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 1, 3, 4, 7⟩), [209, 23, 178, 173, 190], ⟨areaIndex (1, 5, 7), true, ((mkRat (317973) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [214, 192, 32, 210, 194], ⟨areaIndex (3, 6, 7), true, ((mkRat (193613) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 4, 5, 9⟩), [40, 220, 178, 27, 56], ⟨areaIndex (5, 7, 9), true, ((mkRat (185149) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 4, 6, 9⟩), [40, 161, 210, 27, 56], ⟨areaIndex (6, 7, 9), true, ((mkRat (19333) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [40, 165, 27, 206, 172], ⟨areaIndex (1, 4, 9), true, ((mkRat (35191) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [40, 165, 27, 206, 64], ⟨areaIndex (0, 7, 9), true, ((mkRat (80923) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 3, 4, 5, 7⟩), [31, 222, 198, 40, 136], ⟨areaIndex (3, 7, 9), true, ((mkRat (178717) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [207, 17, 40, 219, 27, 12, 64], ⟨areaIndex (0, 5, 7), true, ((mkRat (219157) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [173, 196, 32, 165, 21, 17, 63], ⟨areaIndex (1, 5, 6), true, ((mkRat (71367) 500000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [208, 196, 32, 206, 214, 17, 63], ⟨areaIndex (4, 5, 6), true, ((mkRat (47577) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 4 5 8), [12, 217, 16, 218, 205, 173, 44], ⟨areaIndex (4, 5, 8), true, ((mkRat (3684) 15625))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [176, 219, 204, 173, 202, 23, 46], ⟨areaIndex (1, 5, 7), true, ((mkRat (10297) 31250))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 9), [31, 219, 206, 173, 195, 23, 46], ⟨areaIndex (1, 5, 9), true, ((mkRat (189247) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 4 5 7), [23, 221, 178, 21, 207, 32, 189], ⟨areaIndex (3, 4, 6), true, ((mkRat (24207) 125000))⟩⟩,
    ⟨.relation (.six 6 7 1 3 4 5), [218, 192, 23, 221, 173, 210, 190], ⟨areaIndex (1, 6, 7), true, ((mkRat (319273) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [173, 211, 219], ⟨areaIndex (0, 1, 3), true, ((mkRat (43749) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [228, 219, 213], ⟨areaIndex (0, 1, 6), true, ((mkRat (35287) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 7)), [231, 219, 227], ⟨areaIndex (0, 1, 7), true, ((mkRat (80421) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 9)), [232, 219, 17], ⟨areaIndex (0, 1, 9), true, ((mkRat (188477) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [7, 49, 212], ⟨areaIndex (3, 4, 8), false, ((mkRat (328599) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [221, 215, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (8073) 15625))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [229, 12, 213], ⟨areaIndex (0, 4, 6), true, ((mkRat (398737) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [230, 12, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (26361) 62500))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 206, 225], ⟨areaIndex (0, 4, 7), true, ((mkRat (32157) 40000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 50, 206], ⟨areaIndex (0, 7, 9), false, ((mkRat (472261) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [32, 21, 228], ⟨areaIndex (1, 3, 5), true, ((mkRat (164367) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [40, 224, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (81691) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [233, 32, 229], ⟨areaIndex (3, 4, 5), true, ((mkRat (119241) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [190, 233, 32], ⟨areaIndex (4, 5, 6), false, ((mkRat (30771) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 8)), [190, 33, 230], ⟨areaIndex (3, 4, 8), true, ((mkRat (33541) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 226, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (364717) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 221, 192], ⟨areaIndex (3, 5, 7), true, ((mkRat (55337) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [44, 245, 211, 219, 243, 246, 250], ⟨areaIndex (4, 5, 7), true, ((mkRat (506491) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [44, 245, 211, 219, 242, 25, 249], ⟨areaIndex (4, 5, 8), true, ((mkRat (119889) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [44, 245, 211, 219, 206, 224, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (216849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [44, 21, 215, 236, 243, 246, 250], ⟨areaIndex (4, 6, 7), true, ((mkRat (391471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [44, 21, 215, 236, 206, 224, 31], ⟨areaIndex (4, 6, 9), true, ((mkRat (135959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 247, 12, 211, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (83837) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [46, 233, 241, 215, 195, 31], ⟨areaIndex (3, 6, 9), true, ((mkRat (140013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 5, 8, true⟩, [63, 258, 196, 215, 16, 33, 42], ⟨areaIndex (5, 6, 8), true, ((mkRat (260259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 4, true⟩, [50, 40, 225, 206, 1, 246], ⟨areaIndex (1, 4, 9), true, ((mkRat (5677) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 7, false⟩, [120, 254, 17, 12, 45, 246, 27], ⟨areaIndex (1, 5, 7), false, ((mkRat (236219) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 8, true⟩, [120, 254, 17, 12, 49, 239, 203], ⟨areaIndex (3, 5, 8), false, ((mkRat (380037) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [120, 254, 17, 12, 18, 255, 223], ⟨areaIndex (5, 6, 7), true, ((mkRat (4041) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [56, 40, 27, 260, 235, 7, 240], ⟨areaIndex (0, 3, 9), true, ((mkRat (130427) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [56, 40, 27, 260, 236, 241, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (224509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 7, false⟩, [56, 40, 27, 260, 237, 243], ⟨areaIndex (0, 7, 9), true, ((mkRat (336511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 3, 7, false⟩, [56, 40, 27, 260, 216, 250], ⟨areaIndex (3, 7, 9), true, ((mkRat (181021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 6, 7, false⟩, [56, 40, 27, 260, 234, 255], ⟨areaIndex (6, 7, 9), true, ((mkRat (33051) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [190, 229, 32, 233, 250, 251], ⟨areaIndex (3, 6, 7), true, ((mkRat (40261) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [190, 229, 32, 233, 249, 33], ⟨areaIndex (3, 6, 8), true, ((mkRat (1393) 5000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 0, 4, true⟩, [262, 259, 270, 32, 7, 12, 242], ⟨areaIndex (0, 4, 6), true, ((mkRat (415023) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 5, false⟩, [262, 259, 270, 32, 247, 253], ⟨areaIndex (4, 5, 6), true, ((mkRat (12041) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [245, 211, 219], ⟨areaIndex (0, 1, 3), true, ((mkRat (713271) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [252, 12, 227], ⟨areaIndex (0, 4, 7), true, ((mkRat (102331) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [253, 12, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (212889) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [254, 12, 17], ⟨areaIndex (0, 4, 9), true, ((mkRat (402849) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 9), [266, 19, 43], ⟨areaIndex (0, 7, 8), true, ((mkRat (522511) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 7) 9), [40, 260, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (13117) 40000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [233, 32, 272], ⟨areaIndex (3, 4, 5), true, ((mkRat (29957) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [31, 267, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (367021) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 7) 6), [32, 269, 263], ⟨areaIndex (3, 5, 7), true, ((mkRat (91189) 200000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 256, 268], ⟨areaIndex (4, 6, 7), true, ((mkRat (197107) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 17, 264, 12, 120], ⟨areaIndex (0, 3, 5), true, ((mkRat (74719) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 8, 9⟩), [49, 120, 7, 19, 264], ⟨areaIndex (0, 4, 8), false, ((mkRat (289563) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [264, 16, 283, 19, 49], ⟨areaIndex (0, 5, 9), true, ((mkRat (93237) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [12, 265, 271, 285, 120], ⟨areaIndex (0, 5, 6), true, ((mkRat (61047) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [233, 283, 32, 7, 190], ⟨areaIndex (0, 3, 6), true, ((mkRat (2407) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 5, 7⟩), [280, 245, 281, 218, 190], ⟨areaIndex (1, 3, 7), true, ((mkRat (14463) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 4, 5, 8⟩), [249, 245, 33, 218, 190], ⟨areaIndex (1, 3, 8), true, ((mkRat (58099) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [280, 1, 278, 7, 50], ⟨areaIndex (1, 3, 4), true, ((mkRat (175593) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 1, 3, 4⟩), [245, 12, 23, 283, 190], ⟨areaIndex (0, 1, 5), true, ((mkRat (98201) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [279, 16, 33, 12, 257], ⟨areaIndex (4, 5, 8), true, ((mkRat (260309) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [233, 263, 32, 282, 248], ⟨areaIndex (3, 6, 7), true, ((mkRat (220871) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [40, 237, 27, 274, 56], ⟨areaIndex (0, 7, 9), true, ((mkRat (169967) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 9⟩), [280, 27, 40, 288, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (96473) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 4, 6, 9⟩), [40, 234, 282, 27, 56], ⟨areaIndex (6, 7, 9), true, ((mkRat (165893) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [40, 238, 27, 276, 244], ⟨areaIndex (1, 4, 9), true, ((mkRat (76781) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 3 5 8), [245, 275, 33, 1, 289, 12, 46], ⟨areaIndex (1, 5, 8), true, ((mkRat (130689) 500000))⟩⟩,
    ⟨.relation (.six 0 5 1 4 7 9), [278, 285, 40, 291, 27, 12, 64], ⟨areaIndex (0, 5, 7), true, ((mkRat (3531) 15625))⟩⟩,
    ⟨.relation (.six 0 7 3 4 5 6), [279, 18, 32, 274, 233, 299, 248], ⟨areaIndex (0, 3, 7), true, ((mkRat (534507) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 4 5), [290, 285, 23, 264, 245, 276, 190], ⟨areaIndex (0, 1, 9), true, ((mkRat (189969) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 3 5 6), [245, 265, 32, 301, 21, 285, 63], ⟨areaIndex (1, 5, 6), true, ((mkRat (77243) 500000))⟩⟩,
    ⟨.relation (.six 0 9 3 4 5 6), [279, 265, 32, 276, 233, 285, 63], ⟨areaIndex (4, 5, 6), true, ((mkRat (213917) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [280, 291, 274, 245, 300, 23, 46], ⟨areaIndex (1, 5, 7), true, ((mkRat (358761) 1000000))⟩⟩,
    ⟨.relation (.six 3 5 0 1 4 7), [1, 281, 278, 283, 274, 245, 190], ⟨areaIndex (0, 1, 7), true, ((mkRat (344509) 500000))⟩⟩,
    ⟨.relation (.six 3 6 1 4 5 7), [23, 293, 252, 21, 278, 32, 261], ⟨areaIndex (3, 4, 6), true, ((mkRat (103867) 500000))⟩⟩,
    ⟨.relation (.six 6 7 1 3 4 5), [290, 263, 23, 293, 245, 282, 190], ⟨areaIndex (1, 6, 7), true, ((mkRat (348099) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 4), [273, 40, 7, 27, 1, 295, 244], ⟨areaIndex (1, 3, 4), true, ((mkRat (179417) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 3 4 5), [308, 42, 23, 37, 245, 41, 190], ⟨areaIndex (1, 8, 9), true, ((mkRat (61067) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 5)), [245, 283, 291], ⟨areaIndex (0, 1, 3), true, ((mkRat (725811) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 6)), [302, 291, 286], ⟨areaIndex (0, 1, 6), true, ((mkRat (374781) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 5, 8)), [298, 291, 16], ⟨areaIndex (0, 1, 8), true, ((mkRat (452579) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [7, 49, 284], ⟨areaIndex (3, 4, 8), false, ((mkRat (611743) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 7)), [293, 287, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (554571) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 8)), [314, 49, 277], ⟨areaIndex (3, 7, 8), true, ((mkRat (25699) 200000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [303, 12, 286], ⟨areaIndex (0, 4, 6), true, ((mkRat (429011) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [292, 12, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (446309) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 9)), [254, 12, 285], ⟨areaIndex (0, 4, 9), true, ((mkRat (201543) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 9)), [40, 318, 294], ⟨areaIndex (0, 4, 7), true, ((mkRat (41801) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 5)), [190, 308, 245], ⟨areaIndex (1, 4, 5), true, ((mkRat (46601) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 5, 6)), [32, 21, 302], ⟨areaIndex (1, 3, 5), true, ((mkRat (170243) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [40, 297, 27], ⟨areaIndex (1, 4, 7), true, ((mkRat (169781) 500000))⟩⟩,
    ⟨.relation (.affine (1, 4, 7, 9)), [56, 297, 27], ⟨areaIndex (4, 7, 9), false, ((mkRat (153419) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 7, 8, 9)), [27, 309, 43], ⟨areaIndex (1, 7, 8), true, ((mkRat (154067) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [306, 32, 303], ⟨areaIndex (3, 4, 5), true, ((mkRat (514651) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 8)), [190, 33, 292], ⟨areaIndex (3, 4, 8), true, ((mkRat (359943) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [31, 295, 40], ⟨areaIndex (3, 4, 7), true, ((mkRat (189473) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 6, 7)), [32, 293, 263], ⟨areaIndex (3, 5, 7), true, ((mkRat (475511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 7, true⟩, [44, 321, 283, 291, 319, 322, 327], ⟨areaIndex (4, 5, 7), true, ((mkRat (133309) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [44, 321, 283, 291, 318, 297, 31], ⟨areaIndex (4, 5, 9), true, ((mkRat (231537) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [44, 21, 287, 311, 319, 322, 327], ⟨areaIndex (4, 6, 7), true, ((mkRat (101953) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 9, true⟩, [44, 21, 287, 311, 318, 297, 31], ⟨areaIndex (4, 6, 9), true, ((mkRat (14163) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [46, 325, 12, 283, 46], ⟨areaIndex (0, 3, 5), false, ((mkRat (190749) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 4, 8, true⟩, [46, 325, 12, 283, 317, 326], ⟨areaIndex (4, 5, 8), true, ((mkRat (53211) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 3, 9, false⟩, [46, 306, 316, 287, 264, 31], ⟨areaIndex (3, 6, 9), true, ((mkRat (159587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 5, 8, true⟩, [63, 335, 265, 287, 16, 33, 42], ⟨areaIndex (5, 6, 8), true, ((mkRat (269937) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 5, 3, 8, true⟩, [284, 334, 16, 12, 49, 313], ⟨areaIndex (3, 5, 8), false, ((mkRat (185541) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 3, false⟩, [120, 330, 285, 12, 7, 264], ⟨areaIndex (0, 3, 5), true, ((mkRat (299321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 0, 6, false⟩, [120, 330, 285, 12, 316, 265], ⟨areaIndex (0, 5, 6), true, ((mkRat (124767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 1, 7, false⟩, [120, 330, 285, 12, 45, 322, 27], ⟨areaIndex (1, 5, 7), false, ((mkRat (2347) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 3, 4, true⟩, [120, 330, 285, 12, 46, 31], ⟨areaIndex (3, 4, 5), false, ((mkRat (118777) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 4, 7, false⟩, [120, 330, 285, 12, 50, 323], ⟨areaIndex (4, 5, 7), false, ((mkRat (618187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 5, 6, 7, false⟩, [120, 330, 285, 12, 18, 331, 296], ⟨areaIndex (5, 6, 7), true, ((mkRat (20881) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 3, false⟩, [56, 40, 27, 297, 310, 7, 314], ⟨areaIndex (0, 3, 9), true, ((mkRat (135683) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 6, false⟩, [56, 40, 27, 297, 311, 316, 18], ⟨areaIndex (0, 6, 9), true, ((mkRat (236643) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 0, 7, false⟩, [56, 40, 27, 297, 305, 319], ⟨areaIndex (0, 7, 9), true, ((mkRat (88647) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 5, 7, false⟩, [56, 40, 27, 297, 304, 329], ⟨areaIndex (5, 7, 9), true, ((mkRat (207399) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 6, 7, false⟩, [56, 40, 27, 297, 307, 331], ⟨areaIndex (6, 7, 9), true, ((mkRat (175757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 4), 9, 7, 8, false⟩, [56, 40, 27, 297, 324, 39], ⟨areaIndex (7, 8, 9), true, ((mkRat (23317) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 8), 9, 3, 5, true⟩, [57, 349, 309, 27, 321, 328, 33], ⟨areaIndex (3, 5, 9), true, ((mkRat (218133) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 3, false⟩, [341, 303, 32, 306, 7, 338], ⟨areaIndex (0, 3, 6), true, ((mkRat (31017) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 5, false⟩, [341, 303, 32, 306, 333, 12], ⟨areaIndex (0, 5, 6), false, ((mkRat (173751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 8, false⟩, [341, 303, 32, 306, 49, 317, 16], ⟨areaIndex (0, 6, 8), false, ((mkRat (365817) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 7, false⟩, [341, 303, 32, 306, 327, 328], ⟨areaIndex (3, 6, 7), true, ((mkRat (225669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 3, 8, false⟩, [341, 303, 32, 306, 326, 33], ⟨areaIndex (3, 6, 8), true, ((mkRat (149559) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 4, 5, true⟩, [341, 303, 32, 306, 341], ⟨areaIndex (4, 5, 6), false, ((mkRat (293151) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 1, 5, false⟩, [337, 336, 355, 32, 321, 298], ⟨areaIndex (1, 5, 6), true, ((mkRat (156593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 3, 4, true⟩, [337, 336, 355, 32, 341, 326], ⟨areaIndex (3, 4, 6), false, ((mkRat (258357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 6, 4, 5, false⟩, [337, 336, 355, 32, 325, 334], ⟨areaIndex (4, 5, 6), true, ((mkRat (110263) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 4, true⟩, [337, 42, 37, 350, 7, 12, 317], ⟨areaIndex (0, 4, 9), true, ((mkRat (403811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [337, 42, 37, 350, 351, 352, 353], ⟨areaIndex (0, 6, 9), false, ((mkRat (16551) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 5), [321, 338, 291], ⟨areaIndex (0, 1, 3), true, ((mkRat (92251) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 6) 5), [357, 291, 339], ⟨areaIndex (0, 1, 6), true, ((mkRat (379561) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 6), [354, 351, 18], ⟨areaIndex (0, 3, 7), true, ((mkRat (113361) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 6) 5), [359, 12, 339], ⟨areaIndex (0, 4, 6), true, ((mkRat (438293) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 5), [329, 12, 299], ⟨areaIndex (0, 4, 7), true, ((mkRat (42611) 50000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 9), [50, 40, 360], ⟨areaIndex (0, 7, 9), false, ((mkRat (455683) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [330, 12, 285], ⟨areaIndex (0, 4, 9), true, ((mkRat (208887) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 9), [346, 19, 349], ⟨areaIndex (0, 7, 8), true, ((mkRat (67607) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 5) 6), [32, 21, 357], ⟨areaIndex (1, 3, 5), true, ((mkRat (342593) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [306, 32, 359], ⟨areaIndex (3, 4, 5), true, ((mkRat (26063) 50000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [40, 332, 348], ⟨areaIndex (4, 6, 7), true, ((mkRat (410387) 1000000))⟩⟩,
    ⟨.relation (.fan (5, 7, 8) 9), [349, 347, 42], ⟨areaIndex (5, 7, 8), true, ((mkRat (393667) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 7, 8⟩), [364, 312, 362, 369, 49], ⟨areaIndex (0, 1, 7), true, ((mkRat (345609) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 8, 9⟩), [344, 312, 362, 19, 49], ⟨areaIndex (0, 1, 9), true, ((mkRat (6188) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 285, 344, 12, 120], ⟨areaIndex (0, 3, 5), true, ((mkRat (30433) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [344, 16, 376, 19, 49], ⟨areaIndex (0, 5, 9), true, ((mkRat (24087) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 5, 6, 9⟩), [12, 345, 365, 377, 120], ⟨areaIndex (0, 5, 6), true, ((mkRat (2057) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [306, 376, 32, 7, 341], ⟨areaIndex (0, 3, 6), true, ((mkRat (7809) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 3, 4, 8⟩), [371, 16, 33, 12, 333], ⟨areaIndex (4, 5, 8), true, ((mkRat (296251) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 5, 7⟩), [306, 343, 32, 372, 356], ⟨areaIndex (3, 6, 7), true, ((mkRat (124283) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 4, 9⟩), [40, 374, 27, 366, 56], ⟨areaIndex (0, 7, 9), true, ((mkRat (179433) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 4, 7⟩), [40, 375, 27, 368, 367], ⟨areaIndex (1, 4, 9), true, ((mkRat (166089) 1000000))⟩⟩,
    ⟨.relation (.six 0 6 1 4 7 9), [40, 363, 27, 365, 383, 18, 361], ⟨areaIndex (1, 4, 7), true, ((mkRat (86387) 250000))⟩⟩,
    ⟨.relation (.six 0 6 3 5 7 8), [373, 379, 315, 378, 33, 18, 353], ⟨areaIndex (3, 5, 7), true, ((mkRat (245793) 500000))⟩⟩,
    ⟨.relation (.six 3 5 0 1 4 7), [1, 385, 384, 376, 366, 370, 341], ⟨areaIndex (0, 1, 7), true, ((mkRat (74567) 100000))⟩⟩,
    ⟨.relation (.six 3 6 1 4 5 7), [340, 358, 329, 21, 384, 32, 381], ⟨areaIndex (1, 4, 5), false, ((mkRat (159097) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 1 4 5 7), [320, 381, 329, 21, 384, 32, 358], ⟨areaIndex (1, 5, 7), true, ((mkRat (406003) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 5)), [371, 376, 12], ⟨areaIndex (0, 3, 4), true, ((mkRat (91859) 100000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 8)), [380, 12, 16], ⟨areaIndex (0, 4, 8), true, ((mkRat (482251) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 4, 5, 7)), [342, 387, 388], ⟨areaIndex (1, 4, 7), false, ((mkRat (371281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 4, true⟩, [49, 37, 19, 344, 389, 390], ⟨areaIndex (0, 4, 9), true, ((mkRat (434957) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 9, 1, 7, true⟩, [50, 40, 382, 392, 386, 391], ⟨areaIndex (1, 7, 9), false, ((mkRat (46339) 500000))⟩⟩]⟩, .interval 27 393⟩

def bittt_node_rmmppppmmmmpppmmpEndInput : Box := [((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (259819) 500000)), ((mkRat (18249) 50000), (mkRat (792861) 1000000)), ((mkRat (237893) 1000000), (mkRat (55157) 100000)), ((mkRat (11586) 15625), 1), ((mkRat (57007) 125000), (mkRat (880161) 1000000)), ((mkRat (493559) 1000000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (422373) 1000000), (mkRat (105931) 125000)), ((mkRat (93699) 200000), (mkRat (853621) 1000000))]

def bittt_node_rmmppppmmmmpppmmpEndFacts0 : List SFact := (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))))))

def bittt_node_rmmppppmmmmpppmmpEndSignData1 : List SignStep := (bittt_node_rmmppppmmmmpppmmpEnd.signs.drop 0).take 8
def bittt_node_rmmppppmmmmpppmmpEndFacts1 : List SFact := bittt_node_rmmppppmmmmpppmmpEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmpEndFacts0
theorem bittt_node_rmmppppmmmmpppmmpEndSigns1_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts0 bittt_node_rmmppppmmmmpppmmpEndSignData1 = some bittt_node_rmmppppmmmmpppmmpEndFacts1 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmpEndSignData2 : List SignStep := (bittt_node_rmmppppmmmmpppmmpEnd.signs.drop 8).take 8
def bittt_node_rmmppppmmmmpppmmpEndFacts2 : List SFact := bittt_node_rmmppppmmmmpppmmpEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmpEndFacts1
theorem bittt_node_rmmppppmmmmpppmmpEndSigns2_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts1 bittt_node_rmmppppmmmmpppmmpEndSignData2 = some bittt_node_rmmppppmmmmpppmmpEndFacts2 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmpEndSignData3 : List SignStep := (bittt_node_rmmppppmmmmpppmmpEnd.signs.drop 16).take 8
def bittt_node_rmmppppmmmmpppmmpEndFacts3 : List SFact := bittt_node_rmmppppmmmmpppmmpEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmpEndFacts2
theorem bittt_node_rmmppppmmmmpppmmpEndSigns3_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts2 bittt_node_rmmppppmmmmpppmmpEndSignData3 = some bittt_node_rmmppppmmmmpppmmpEndFacts3 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmpEndSignData4 : List SignStep := (bittt_node_rmmppppmmmmpppmmpEnd.signs.drop 24).take 8
def bittt_node_rmmppppmmmmpppmmpEndFacts4 : List SFact := bittt_node_rmmppppmmmmpppmmpEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmpEndFacts3
theorem bittt_node_rmmppppmmmmpppmmpEndSigns4_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts3 bittt_node_rmmppppmmmmpppmmpEndSignData4 = some bittt_node_rmmppppmmmmpppmmpEndFacts4 := by
  decide +kernel

def bittt_node_rmmppppmmmmpppmmpEndSignData5 : List SignStep := (bittt_node_rmmppppmmmmpppmmpEnd.signs.drop 32).take 4
def bittt_node_rmmppppmmmmpppmmpEndFacts5 : List SFact := bittt_node_rmmppppmmmmpppmmpEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmmppppmmmmpppmmpEndFacts4
theorem bittt_node_rmmppppmmmmpppmmpEndSigns5_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts4 bittt_node_rmmppppmmmmpppmmpEndSignData5 = some bittt_node_rmmppppmmmmpppmmpEndFacts5 := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndSigns_checked :
    replaySigns .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts0 bittt_node_rmmppppmmmmpppmmpEnd.signs = some bittt_node_rmmppppmmmmpppmmpEndFacts5 := by
  let chunks := bittt_node_rmmppppmmmmpppmmpEndSignData1 ++ (bittt_node_rmmppppmmmmpppmmpEndSignData2 ++ (bittt_node_rmmppppmmmmpppmmpEndSignData3 ++ (bittt_node_rmmppppmmmmpppmmpEndSignData4 ++ (bittt_node_rmmppppmmmmpppmmpEndSignData5))))
  have hSteps : chunks = bittt_node_rmmppppmmmmpppmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts0 steps = some bittt_node_rmmppppmmmmpppmmpEndFacts5)
    hSteps (replaySigns_compose bittt_node_rmmppppmmmmpppmmpEndSigns1_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmpEndSigns2_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmpEndSigns3_checked (replaySigns_compose bittt_node_rmmppppmmmmpppmmpEndSigns4_checked (bittt_node_rmmppppmmmmpppmmpEndSigns5_checked)))))

theorem bittt_node_rmmppppmmmmpppmmpEndSeeds0_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndSeeds1_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndSeeds2_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndSeeds3_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndSeeds4_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndSeeds5_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndSeeds6_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndSeeds7_checked :
    (listSlice bittt_node_rmmppppmmmmpppmmpEnd.area.seeds (56,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndSeeds_checked : bittt_node_rmmppppmmmmpppmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmpEndSeeds0_checked, bittt_node_rmmppppmmmmpppmmpEndSeeds1_checked, bittt_node_rmmppppmmmmpppmmpEndSeeds2_checked, bittt_node_rmmppppmmmmpppmmpEndSeeds3_checked, bittt_node_rmmppppmmmmpppmmpEndSeeds4_checked, bittt_node_rmmppppmmmmpppmmpEndSeeds5_checked, bittt_node_rmmppppmmmmpppmmpEndSeeds6_checked, bittt_node_rmmppppmmmmpppmmpEndSeeds7_checked]

def bittt_node_rmmppppmmmmpppmmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (279) 1000))⟩,
    ⟨17, true, ((mkRat (2010171) 3906250))⟩,
    ⟨18, true, ((mkRat (171264973) 500000000))⟩,
    ⟨19, true, ((mkRat (146563431) 500000000))⟩,
    ⟨34, true, ((mkRat (915969524779) 1000000000000))⟩,
    ⟨35, true, ((mkRat (181114914193) 1000000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (718891292591) 1000000000000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨46, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (93) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨147, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (168180624447) 500000000000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨358, true, ((mkRat (347) 500))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (446379) 500000))⟩,
    ⟨17, false, ((mkRat (446379) 500000))⟩,
    ⟨34, false, ((mkRat (989148819439) 1000000000000))⟩,
    ⟨35, false, ((mkRat (101500566469) 200000000000))⟩,
    ⟨37, false, ((mkRat (12545613591) 15625000000))⟩,
    ⟨38, false, ((mkRat (948586452529) 1000000000000))⟩,
    ⟨47, false, ((mkRat (119061637817) 125000000000))⟩,
    ⟨48, false, ((mkRat (392883338663) 500000000000))⟩,
    ⟨78, false, ((mkRat (96863682087) 125000000000))⟩,
    ⟨134, false, ((mkRat (538966139901) 1000000000000))⟩,
    ⟨135, false, ((mkRat (117589716907) 200000000000))⟩,
    ⟨138, false, ((mkRat (825145063129) 1000000000000))⟩,
    ⟨147, false, ((mkRat (49997622453) 125000000000))⟩,
    ⟨178, false, ((mkRat (64428569137) 125000000000))⟩,
    ⟨347, false, ((mkRat (86894711169) 125000000000))⟩,
    ⟨348, false, ((mkRat (69515589769) 100000000000))⟩,
    ⟨358, false, ((mkRat (97114964239) 125000000000))⟩,
    ⟨578, false, ((mkRat (74661707793) 125000000000))⟩,
    ⟨345, false, ((mkRat (357517) 500000))⟩,
    ⟨39, false, ((mkRat (762587) 1000000))⟩,
    ⟨149, false, ((mkRat (213981) 1000000))⟩,
    ⟨35, true, ((mkRat (38699) 200000))⟩,
    ⟨48, true, ((mkRat (74897) 250000))⟩,
    ⟨134, true, ((mkRat (226573) 1000000))⟩,
    ⟨346, true, ((mkRat (5951) 50000))⟩,
    ⟨137, true, ((mkRat (259657) 1000000))⟩,
    ⟨138, true, ((mkRat (180209) 500000))⟩,
    ⟨36, true, ((mkRat (75671) 500000))⟩,
    ⟨368, true, ((mkRat (2606) 15625))⟩,
    ⟨134, true, ((mkRat (147771) 500000))⟩,
    ⟨458, true, ((mkRat (188813) 1000000))⟩,
    ⟨379, true, ((mkRat (125243) 1000000))⟩,
    ⟨158, true, ((mkRat (91819) 500000))⟩,
    ⟨57, true, ((mkRat (202097) 1000000))⟩,
    ⟨69, true, ((mkRat (37841) 250000))⟩,
    ⟨156, true, ((mkRat (115329) 1000000))⟩,
    ⟨456, true, ((mkRat (149301) 1000000))⟩,
    ⟨149, true, ((mkRat (110547) 1000000))⟩,
    ⟨157, true, ((mkRat (248213) 1000000))⟩,
    ⟨139, true, ((mkRat (51919) 250000))⟩,
    ⟨567, true, ((mkRat (112691) 1000000))⟩,
    ⟨459, true, ((mkRat (145119) 1000000))⟩,
    ⟨167, true, ((mkRat (5807) 25000))⟩,
    ⟨79, true, ((mkRat (59883) 200000))⟩,
    ⟨189, true, ((mkRat (5089) 50000))⟩,
    ⟨16, true, ((mkRat (301329) 1000000))⟩,
    ⟨18, true, ((mkRat (184819) 500000))⟩,
    ⟨37, true, ((mkRat (168671) 500000))⟩,
    ⟨46, true, ((mkRat (335301) 1000000))⟩,
    ⟨457, false, ((mkRat (657397) 1000000))⟩,
    ⟨48, true, ((mkRat (374813) 1000000))⟩,
    ⟨49, true, ((mkRat (331119) 1000000))⟩,
    ⟨47, true, ((mkRat (361767) 500000))⟩,
    ⟨49, false, ((mkRat (560079) 1000000))⟩,
    ⟨135, true, ((mkRat (301329) 1000000))⟩,
    ⟨138, true, ((mkRat (50307) 125000))⟩,
    ⟨147, true, ((mkRat (296547) 1000000))⟩,
    ⟨347, true, ((mkRat (311243) 1000000))⟩,
    ⟨357, true, ((mkRat (298691) 1000000))⟩,
    ⟨457, true, ((mkRat (442197) 1000000))⟩,
    ⟨458, true, ((mkRat (41499) 200000))⟩,
    ⟨459, true, ((mkRat (88587) 500000))⟩,
    ⟨579, true, ((mkRat (166029) 1000000))⟩,
    ⟨346, true, ((mkRat (72759) 500000))⟩,
    ⟨467, true, ((mkRat (345987) 1000000))⟩,
    ⟨469, true, ((mkRat (120779) 1000000))⟩,
    ⟨679, true, ((mkRat (25077) 200000))⟩,
    ⟨568, true, ((mkRat (21229) 100000))⟩,
    ⟨35, true, ((mkRat (45457) 200000))⟩,
    ⟨135, false, ((mkRat (512719) 1000000))⟩,
    ⟨345, false, ((mkRat (322607) 500000))⟩,
    ⟨567, true, ((mkRat (28077) 200000))⟩,
    ⟨149, true, ((mkRat (29357) 250000))⟩,
    ⟨368, true, ((mkRat (198881) 1000000))⟩,
    ⟨456, false, ((mkRat (9857) 25000))⟩,
    ⟨39, true, ((mkRat (277403) 500000))⟩,
    ⟨49, false, ((mkRat (24397) 50000))⟩,
    ⟨69, true, ((mkRat (12361) 62500))⟩,
    ⟨379, true, ((mkRat (6637) 50000))⟩,
    ⟨679, true, ((mkRat (134453) 1000000))⟩,
    ⟨359, true, ((mkRat (370493) 1000000))⟩,
    ⟨36, true, ((mkRat (91643) 500000))⟩,
    ⟨367, true, ((mkRat (112227) 1000000))⟩,
    ⟨159, true, ((mkRat (28327) 200000))⟩,
    ⟨46, true, ((mkRat (175803) 500000))⟩,
    ⟨149, true, ((mkRat (31173) 250000))⟩,
    ⟨19, true, ((mkRat (65527) 200000))⟩,
    ⟨37, true, ((mkRat (388513) 1000000))⟩,
    ⟨389, false, ((mkRat (300781) 1000000))⟩,
    ⟨47, true, ((mkRat (368647) 500000))⟩,
    ⟨48, true, ((mkRat (78699) 200000))⟩,
    ⟨49, true, ((mkRat (181587) 500000))⟩,
    ⟨459, false, ((mkRat (15097) 50000))⟩,
    ⟨147, true, ((mkRat (77673) 250000))⟩,
    ⟨347, true, ((mkRat (15937) 50000))⟩,
    ⟨467, true, ((mkRat (43529) 125000))⟩,
    ⟨35, true, ((mkRat (11213) 40000))⟩,
    ⟨56, true, ((mkRat (10471) 100000))⟩,
    ⟨345, true, ((mkRat (401963) 1000000))⟩,
    ⟨346, true, ((mkRat (156093) 1000000))⟩,
    ⟨137, true, ((mkRat (339713) 1000000))⟩,
    ⟨36, true, ((mkRat (199843) 1000000))⟩,
    ⟨138, true, ((mkRat (448187) 1000000))⟩,
    ⟨134, true, ((mkRat (329899) 1000000))⟩,
    ⟨367, true, ((mkRat (34429) 250000))⟩,
    ⟨379, true, ((mkRat (165253) 1000000))⟩,
    ⟨158, true, ((mkRat (11363) 50000))⟩,
    ⟨139, true, ((mkRat (235097) 1000000))⟩,
    ⟨57, true, ((mkRat (215871) 1000000))⟩,
    ⟨456, true, ((mkRat (173923) 1000000))⟩,
    ⟨149, true, ((mkRat (64437) 500000))⟩,
    ⟨156, true, ((mkRat (129447) 1000000))⟩,
    ⟨458, true, ((mkRat (213869) 1000000))⟩,
    ⟨459, true, ((mkRat (181437) 1000000))⟩,
    ⟨159, true, ((mkRat (85771) 500000))⟩,
    ⟨139, true, ((mkRat (251639) 1000000))⟩,
    ⟨138, true, ((mkRat (240403) 500000))⟩,
    ⟨167, true, ((mkRat (288289) 1000000))⟩,
    ⟨79, true, ((mkRat (306319) 1000000))⟩,
    ⟨189, true, ((mkRat (105011) 1000000))⟩,
    ⟨16, true, ((mkRat (327157) 1000000))⟩,
    ⟨19, true, ((mkRat (178771) 500000))⟩,
    ⟨345, false, ((mkRat (38489) 62500))⟩,
    ⟨37, true, ((mkRat (430559) 1000000))⟩,
    ⟨46, true, ((mkRat (371633) 1000000))⟩,
    ⟨48, true, ((mkRat (399869) 1000000))⟩,
    ⟨49, true, ((mkRat (367437) 1000000))⟩,
    ⟨47, true, ((mkRat (191689) 250000))⟩,
    ⟨79, false, ((mkRat (492057) 1000000))⟩,
    ⟨135, true, ((mkRat (315447) 1000000))⟩,
    ⟨147, true, ((mkRat (157437) 500000))⟩,
    ⟨348, true, ((mkRat (58409) 200000))⟩,
    ⟨347, true, ((mkRat (351253) 1000000))⟩,
    ⟨357, true, ((mkRat (371101) 1000000))⟩,
    ⟨457, true, ((mkRat (478331) 1000000))⟩,
    ⟨458, true, ((mkRat (222163) 1000000))⟩,
    ⟨459, true, ((mkRat (201233) 1000000))⟩,
    ⟨346, true, ((mkRat (33853) 200000))⟩,
    ⟨369, true, ((mkRat (28531) 250000))⟩,
    ⟨467, true, ((mkRat (187639) 500000))⟩,
    ⟨469, true, ((mkRat (64809) 500000))⟩,
    ⟨679, true, ((mkRat (141699) 1000000))⟩,
    ⟨568, true, ((mkRat (62217) 250000))⟩,
    ⟨149, true, ((mkRat (130547) 1000000))⟩,
    ⟨135, false, ((mkRat (88321) 200000))⟩,
    ⟨157, false, ((mkRat (29669) 62500))⟩,
    ⟨345, false, ((mkRat (297183) 500000))⟩,
    ⟨358, false, ((mkRat (388407) 500000))⟩,
    ⟨567, true, ((mkRat (156083) 1000000))⟩,
    ⟨368, true, ((mkRat (15463) 62500))⟩,
    ⟨456, false, ((mkRat (8111) 25000))⟩,
    ⟨39, true, ((mkRat (24187) 40000))⟩,
    ⟨69, true, ((mkRat (212229) 1000000))⟩,
    ⟨679, true, ((mkRat (77143) 500000))⟩,
    ⟨359, true, ((mkRat (24693) 62500))⟩,
    ⟨36, true, ((mkRat (13947) 62500))⟩,
    ⟨367, true, ((mkRat (160643) 1000000))⟩,
    ⟨46, true, ((mkRat (393393) 1000000))⟩,
    ⟨37, true, ((mkRat (95359) 200000))⟩,
    ⟨389, false, ((mkRat (7841) 31250))⟩,
    ⟨47, true, ((mkRat (393601) 500000))⟩,
    ⟨48, true, ((mkRat (408163) 1000000))⟩,
    ⟨49, true, ((mkRat (387233) 1000000))⟩,
    ⟨147, true, ((mkRat (316547) 1000000))⟩,
    ⟨345, true, ((mkRat (109047) 250000))⟩,
    ⟨357, true, ((mkRat (204863) 500000))⟩,
    ⟨467, true, ((mkRat (47113) 125000))⟩,
    ⟨35, true, ((mkRat (28983) 100000))⟩,
    ⟨48, false, ((mkRat (624581) 1000000))⟩,
    ⟨56, true, ((mkRat (115429) 1000000))⟩,
    ⟨346, true, ((mkRat (88939) 500000))⟩,
    ⟨36, true, ((mkRat (230059) 1000000))⟩,
    ⟨137, true, ((mkRat (82767) 200000))⟩,
    ⟨138, true, ((mkRat (135049) 250000))⟩,
    ⟨134, true, ((mkRat (21169) 62500))⟩,
    ⟨15, true, ((mkRat (94707) 1000000))⟩,
    ⟨157, true, ((mkRat (317973) 1000000))⟩,
    ⟨367, true, ((mkRat (193613) 1000000))⟩,
    ⟨579, true, ((mkRat (185149) 1000000))⟩,
    ⟨679, true, ((mkRat (19333) 125000))⟩,
    ⟨149, true, ((mkRat (35191) 250000))⟩,
    ⟨79, true, ((mkRat (80923) 250000))⟩,
    ⟨379, true, ((mkRat (178717) 1000000))⟩,
    ⟨57, true, ((mkRat (219157) 1000000))⟩,
    ⟨156, true, ((mkRat (71367) 500000))⟩,
    ⟨456, true, ((mkRat (47577) 250000))⟩,
    ⟨458, true, ((mkRat (3684) 15625))⟩,
    ⟨157, true, ((mkRat (10297) 31250))⟩,
    ⟨159, true, ((mkRat (189247) 1000000))⟩,
    ⟨346, true, ((mkRat (24207) 125000))⟩,
    ⟨167, true, ((mkRat (319273) 1000000))⟩,
    ⟨13, true, ((mkRat (43749) 62500))⟩,
    ⟨16, true, ((mkRat (35287) 100000))⟩,
    ⟨17, true, ((mkRat (80421) 125000))⟩,
    ⟨19, true, ((mkRat (188477) 500000))⟩,
    ⟨348, false, ((mkRat (328599) 500000))⟩,
    ⟨37, true, ((mkRat (8073) 15625))⟩,
    ⟨46, true, ((mkRat (398737) 1000000))⟩,
    ⟨48, true, ((mkRat (26361) 62500))⟩,
    ⟨47, true, ((mkRat (32157) 40000))⟩,
    ⟨79, false, ((mkRat (472261) 1000000))⟩,
    ⟨135, true, ((mkRat (164367) 500000))⟩,
    ⟨147, true, ((mkRat (81691) 250000))⟩,
    ⟨345, true, ((mkRat (119241) 250000))⟩,
    ⟨456, false, ((mkRat (30771) 100000))⟩,
    ⟨348, true, ((mkRat (33541) 100000))⟩,
    ⟨347, true, ((mkRat (364717) 1000000))⟩,
    ⟨357, true, ((mkRat (55337) 125000))⟩,
    ⟨457, true, ((mkRat (506491) 1000000))⟩,
    ⟨458, true, ((mkRat (119889) 500000))⟩,
    ⟨459, true, ((mkRat (216849) 1000000))⟩,
    ⟨467, true, ((mkRat (391471) 1000000))⟩,
    ⟨469, true, ((mkRat (135959) 1000000))⟩,
    ⟨35, false, ((mkRat (83837) 200000))⟩,
    ⟨369, true, ((mkRat (140013) 1000000))⟩,
    ⟨568, true, ((mkRat (260259) 1000000))⟩,
    ⟨149, true, ((mkRat (5677) 40000))⟩,
    ⟨157, false, ((mkRat (236219) 500000))⟩,
    ⟨358, false, ((mkRat (380037) 500000))⟩,
    ⟨567, true, ((mkRat (4041) 25000))⟩,
    ⟨39, true, ((mkRat (130427) 200000))⟩,
    ⟨69, true, ((mkRat (224509) 1000000))⟩,
    ⟨79, true, ((mkRat (336511) 1000000))⟩,
    ⟨379, true, ((mkRat (181021) 1000000))⟩,
    ⟨679, true, ((mkRat (33051) 200000))⟩,
    ⟨367, true, ((mkRat (40261) 200000))⟩,
    ⟨368, true, ((mkRat (1393) 5000))⟩,
    ⟨46, true, ((mkRat (415023) 1000000))⟩,
    ⟨456, true, ((mkRat (12041) 62500))⟩,
    ⟨13, true, ((mkRat (713271) 1000000))⟩,
    ⟨47, true, ((mkRat (102331) 125000))⟩,
    ⟨48, true, ((mkRat (212889) 500000))⟩,
    ⟨49, true, ((mkRat (402849) 1000000))⟩,
    ⟨78, true, ((mkRat (522511) 1000000))⟩,
    ⟨147, true, ((mkRat (13117) 40000))⟩,
    ⟨345, true, ((mkRat (29957) 62500))⟩,
    ⟨347, true, ((mkRat (367021) 1000000))⟩,
    ⟨357, true, ((mkRat (91189) 200000))⟩,
    ⟨467, true, ((mkRat (197107) 500000))⟩,
    ⟨35, true, ((mkRat (74719) 250000))⟩,
    ⟨48, false, ((mkRat (289563) 500000))⟩,
    ⟨59, true, ((mkRat (93237) 1000000))⟩,
    ⟨56, true, ((mkRat (61047) 500000))⟩,
    ⟨36, true, ((mkRat (2407) 10000))⟩,
    ⟨137, true, ((mkRat (14463) 31250))⟩,
    ⟨138, true, ((mkRat (58099) 100000))⟩,
    ⟨134, true, ((mkRat (175593) 500000))⟩,
    ⟨15, true, ((mkRat (98201) 1000000))⟩,
    ⟨458, true, ((mkRat (260309) 1000000))⟩,
    ⟨367, true, ((mkRat (220871) 1000000))⟩,
    ⟨79, true, ((mkRat (169967) 500000))⟩,
    ⟨379, true, ((mkRat (96473) 500000))⟩,
    ⟨679, true, ((mkRat (165893) 1000000))⟩,
    ⟨149, true, ((mkRat (76781) 500000))⟩,
    ⟨158, true, ((mkRat (130689) 500000))⟩,
    ⟨57, true, ((mkRat (3531) 15625))⟩,
    ⟨37, true, ((mkRat (534507) 1000000))⟩,
    ⟨19, true, ((mkRat (189969) 500000))⟩,
    ⟨156, true, ((mkRat (77243) 500000))⟩,
    ⟨456, true, ((mkRat (213917) 1000000))⟩,
    ⟨157, true, ((mkRat (358761) 1000000))⟩,
    ⟨17, true, ((mkRat (344509) 500000))⟩,
    ⟨346, true, ((mkRat (103867) 500000))⟩,
    ⟨167, true, ((mkRat (348099) 1000000))⟩,
    ⟨134, true, ((mkRat (179417) 500000))⟩,
    ⟨189, true, ((mkRat (61067) 500000))⟩,
    ⟨13, true, ((mkRat (725811) 1000000))⟩,
    ⟨16, true, ((mkRat (374781) 1000000))⟩,
    ⟨18, true, ((mkRat (452579) 1000000))⟩,
    ⟨348, false, ((mkRat (611743) 1000000))⟩,
    ⟨37, true, ((mkRat (554571) 1000000))⟩,
    ⟨378, true, ((mkRat (25699) 200000))⟩,
    ⟨46, true, ((mkRat (429011) 1000000))⟩,
    ⟨48, true, ((mkRat (446309) 1000000))⟩,
    ⟨49, true, ((mkRat (201543) 500000))⟩,
    ⟨47, true, ((mkRat (41801) 50000))⟩,
    ⟨145, true, ((mkRat (46601) 500000))⟩,
    ⟨135, true, ((mkRat (170243) 500000))⟩,
    ⟨147, true, ((mkRat (169781) 500000))⟩,
    ⟨479, false, ((mkRat (153419) 1000000))⟩,
    ⟨178, true, ((mkRat (154067) 500000))⟩,
    ⟨345, true, ((mkRat (514651) 1000000))⟩,
    ⟨348, true, ((mkRat (359943) 1000000))⟩,
    ⟨347, true, ((mkRat (189473) 500000))⟩,
    ⟨357, true, ((mkRat (475511) 1000000))⟩,
    ⟨457, true, ((mkRat (133309) 250000))⟩,
    ⟨459, true, ((mkRat (231537) 1000000))⟩,
    ⟨467, true, ((mkRat (101953) 250000))⟩,
    ⟨469, true, ((mkRat (14163) 100000))⟩,
    ⟨35, false, ((mkRat (190749) 500000))⟩,
    ⟨458, true, ((mkRat (53211) 200000))⟩,
    ⟨369, true, ((mkRat (159587) 1000000))⟩,
    ⟨568, true, ((mkRat (269937) 1000000))⟩,
    ⟨358, false, ((mkRat (185541) 250000))⟩,
    ⟨35, true, ((mkRat (299321) 1000000))⟩,
    ⟨56, true, ((mkRat (124767) 1000000))⟩,
    ⟨157, false, ((mkRat (2347) 5000))⟩,
    ⟨345, false, ((mkRat (118777) 200000))⟩,
    ⟨457, false, ((mkRat (618187) 1000000))⟩,
    ⟨567, true, ((mkRat (20881) 125000))⟩,
    ⟨39, true, ((mkRat (135683) 200000))⟩,
    ⟨69, true, ((mkRat (236643) 1000000))⟩,
    ⟨79, true, ((mkRat (88647) 250000))⟩,
    ⟨579, true, ((mkRat (207399) 1000000))⟩,
    ⟨679, true, ((mkRat (175757) 1000000))⟩,
    ⟨789, true, ((mkRat (23317) 250000))⟩,
    ⟨359, true, ((mkRat (218133) 500000))⟩,
    ⟨36, true, ((mkRat (31017) 125000))⟩,
    ⟨56, false, ((mkRat (173751) 1000000))⟩,
    ⟨68, false, ((mkRat (365817) 1000000))⟩,
    ⟨367, true, ((mkRat (225669) 1000000))⟩,
    ⟨368, true, ((mkRat (149559) 500000))⟩,
    ⟨456, false, ((mkRat (293151) 1000000))⟩,
    ⟨156, true, ((mkRat (156593) 1000000))⟩,
    ⟨346, false, ((mkRat (258357) 1000000))⟩,
    ⟨456, true, ((mkRat (110263) 500000))⟩,
    ⟨49, true, ((mkRat (403811) 1000000))⟩,
    ⟨69, false, ((mkRat (16551) 62500))⟩,
    ⟨13, true, ((mkRat (92251) 125000))⟩,
    ⟨16, true, ((mkRat (379561) 1000000))⟩,
    ⟨37, true, ((mkRat (113361) 200000))⟩,
    ⟨46, true, ((mkRat (438293) 1000000))⟩,
    ⟨47, true, ((mkRat (42611) 50000))⟩,
    ⟨79, false, ((mkRat (455683) 1000000))⟩,
    ⟨49, true, ((mkRat (208887) 500000))⟩,
    ⟨78, true, ((mkRat (67607) 125000))⟩,
    ⟨135, true, ((mkRat (342593) 1000000))⟩,
    ⟨345, true, ((mkRat (26063) 50000))⟩,
    ⟨467, true, ((mkRat (410387) 1000000))⟩,
    ⟨578, true, ((mkRat (393667) 1000000))⟩,
    ⟨17, true, ((mkRat (345609) 500000))⟩,
    ⟨19, true, ((mkRat (6188) 15625))⟩,
    ⟨35, true, ((mkRat (30433) 100000))⟩,
    ⟨59, true, ((mkRat (24087) 250000))⟩,
    ⟨56, true, ((mkRat (2057) 15625))⟩,
    ⟨36, true, ((mkRat (7809) 31250))⟩,
    ⟨458, true, ((mkRat (296251) 1000000))⟩,
    ⟨367, true, ((mkRat (124283) 500000))⟩,
    ⟨79, true, ((mkRat (179433) 500000))⟩,
    ⟨149, true, ((mkRat (166089) 1000000))⟩,
    ⟨147, true, ((mkRat (86387) 250000))⟩,
    ⟨357, true, ((mkRat (245793) 500000))⟩,
    ⟨17, true, ((mkRat (74567) 100000))⟩,
    ⟨145, false, ((mkRat (159097) 1000000))⟩,
    ⟨157, true, ((mkRat (406003) 1000000))⟩,
    ⟨34, true, ((mkRat (91859) 100000))⟩,
    ⟨48, true, ((mkRat (482251) 1000000))⟩,
    ⟨147, false, ((mkRat (371281) 1000000))⟩,
    ⟨49, true, ((mkRat (434957) 1000000))⟩,
    ⟨179, false, ((mkRat (46339) 500000))⟩]
theorem bittt_node_rmmppppmmmmpppmmpEndRecords_eq : bittt_node_rmmppppmmmmpppmmpEndRecords = bittt_node_rmmppppmmmmpppmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmmppppmmmmpppmmpEndArea0_checked :
    bittt_node_rmmppppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 bittt_node_rmmppppmmmmpppmmpEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndArea1_checked :
    bittt_node_rmmppppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 bittt_node_rmmppppmmmmpppmmpEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndArea2_checked :
    bittt_node_rmmppppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 bittt_node_rmmppppmmmmpppmmpEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndArea3_checked :
    bittt_node_rmmppppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 bittt_node_rmmppppmmmmpppmmpEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndArea4_checked :
    bittt_node_rmmppppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 bittt_node_rmmppppmmmmpppmmpEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndArea5_checked :
    bittt_node_rmmppppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 bittt_node_rmmppppmmmmpppmmpEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndArea6_checked :
    bittt_node_rmmppppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 bittt_node_rmmppppmmmmpppmmpEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndArea7_checked :
    bittt_node_rmmppppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 bittt_node_rmmppppmmmmpppmmpEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndArea8_checked :
    bittt_node_rmmppppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 bittt_node_rmmppppmmmmpppmmpEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndArea9_checked :
    bittt_node_rmmppppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 bittt_node_rmmppppmmmmpppmmpEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndArea10_checked :
    bittt_node_rmmppppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 bittt_node_rmmppppmmmmpppmmpEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndArea11_checked :
    bittt_node_rmmppppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 bittt_node_rmmppppmmmmpppmmpEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndArea12_checked :
    bittt_node_rmmppppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 bittt_node_rmmppppmmmmpppmmpEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndArea13_checked :
    bittt_node_rmmppppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 bittt_node_rmmppppmmmmpppmmpEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndArea14_checked :
    bittt_node_rmmppppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 bittt_node_rmmppppmmmmpppmmpEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndArea15_checked :
    bittt_node_rmmppppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 bittt_node_rmmppppmmmmpppmmpEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndArea16_checked :
    bittt_node_rmmppppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 bittt_node_rmmppppmmmmpppmmpEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndArea17_checked :
    bittt_node_rmmppppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 bittt_node_rmmppppmmmmpppmmpEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndArea18_checked :
    bittt_node_rmmppppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 bittt_node_rmmppppmmmmpppmmpEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndArea19_checked :
    bittt_node_rmmppppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 bittt_node_rmmppppmmmmpppmmpEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndArea20_checked :
    bittt_node_rmmppppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 bittt_node_rmmppppmmmmpppmmpEndRecords (240,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndArea21_checked :
    bittt_node_rmmppppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 bittt_node_rmmppppmmmmpppmmpEndRecords (252,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndArea22_checked :
    bittt_node_rmmppppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 bittt_node_rmmppppmmmmpppmmpEndRecords (264,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndArea23_checked :
    bittt_node_rmmppppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 bittt_node_rmmppppmmmmpppmmpEndRecords (276,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndArea24_checked :
    bittt_node_rmmppppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 bittt_node_rmmppppmmmmpppmmpEndRecords (288,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndArea25_checked :
    bittt_node_rmmppppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 bittt_node_rmmppppmmmmpppmmpEndRecords (300,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndArea26_checked :
    bittt_node_rmmppppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 bittt_node_rmmppppmmmmpppmmpEndRecords (312,12) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndArea27_checked :
    bittt_node_rmmppppmmmmpppmmpEnd.area.checkSlice .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 bittt_node_rmmppppmmmmpppmmpEndRecords (324,8) = true := by
  decide +kernel

theorem bittt_node_rmmppppmmmmpppmmpEndArea_checked :
    bittt_node_rmmppppmmmmpppmmpEnd.area.check .bittt bittt_node_rmmppppmmmmpppmmpEndInput bittt_node_rmmppppmmmmpppmmpEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmmppppmmmmpppmmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 8)] bittt_node_rmmppppmmmmpppmmpEndRecords_eq (by decide +kernel) bittt_node_rmmppppmmmmpppmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmmppppmmmmpppmmpEndArea0_checked, bittt_node_rmmppppmmmmpppmmpEndArea1_checked, bittt_node_rmmppppmmmmpppmmpEndArea2_checked, bittt_node_rmmppppmmmmpppmmpEndArea3_checked, bittt_node_rmmppppmmmmpppmmpEndArea4_checked, bittt_node_rmmppppmmmmpppmmpEndArea5_checked, bittt_node_rmmppppmmmmpppmmpEndArea6_checked, bittt_node_rmmppppmmmmpppmmpEndArea7_checked, bittt_node_rmmppppmmmmpppmmpEndArea8_checked, bittt_node_rmmppppmmmmpppmmpEndArea9_checked, bittt_node_rmmppppmmmmpppmmpEndArea10_checked, bittt_node_rmmppppmmmmpppmmpEndArea11_checked, bittt_node_rmmppppmmmmpppmmpEndArea12_checked, bittt_node_rmmppppmmmmpppmmpEndArea13_checked, bittt_node_rmmppppmmmmpppmmpEndArea14_checked, bittt_node_rmmppppmmmmpppmmpEndArea15_checked, bittt_node_rmmppppmmmmpppmmpEndArea16_checked, bittt_node_rmmppppmmmmpppmmpEndArea17_checked, bittt_node_rmmppppmmmmpppmmpEndArea18_checked, bittt_node_rmmppppmmmmpppmmpEndArea19_checked, bittt_node_rmmppppmmmmpppmmpEndArea20_checked, bittt_node_rmmppppmmmmpppmmpEndArea21_checked, bittt_node_rmmppppmmmmpppmmpEndArea22_checked, bittt_node_rmmppppmmmmpppmmpEndArea23_checked, bittt_node_rmmppppmmmmpppmmpEndArea24_checked, bittt_node_rmmppppmmmmpppmmpEndArea25_checked, bittt_node_rmmppppmmmmpppmmpEndArea26_checked, bittt_node_rmmppppmmmmpppmmpEndArea27_checked]

theorem bittt_node_rmmppppmmmmpppmmpEnd_checked : bittt_node_rmmppppmmmmpppmmpEnd.check .bittt bittt_node_rmmppppmmmmpppmmpEndInput (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))) = true := by
  apply AreaLeaf.check_of_parts bittt_node_rmmppppmmmmpppmmpEndSigns_checked bittt_node_rmmppppmmmmpppmmpEndArea_checked
  rw [← bittt_node_rmmppppmmmmpppmmpEndRecords_eq]
  decide +kernel

def bittt_node_rmmppppmmmmpppmmp : Branch :=
  .area bittt_node_rmmppppmmmmpppmmpEnd

theorem bittt_node_rmmppppmmmmpppmmp_checked : bittt_node_rmmppppmmmmpppmmp.check .bittt [((mkRat (347) 500), (mkRat (446379) 500000)), ((mkRat (43713) 100000), (mkRat (446379) 500000)), ((mkRat (104169) 1000000), (mkRat (212751) 1000000)), ((mkRat (104169) 1000000), (mkRat (394971) 1000000)), ((mkRat (23299) 200000), (mkRat (209057) 1000000)), ((mkRat (28199) 125000), (mkRat (259819) 500000)), ((mkRat (18249) 50000), (mkRat (792861) 1000000)), ((mkRat (237893) 1000000), (mkRat (55157) 100000)), ((mkRat (11586) 15625), 1), ((mkRat (57007) 125000), (mkRat (880161) 1000000)), ((mkRat (493559) 1000000), (mkRat (880159) 1000000)), ((mkRat (453073) 500000), 1), ((mkRat (422373) 1000000), (mkRat (105931) 125000)), ((mkRat (93699) 200000), (mkRat (853621) 1000000))] (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))) = true := by
  change bittt_node_rmmppppmmmmpppmmpEnd.check .bittt bittt_node_rmmppppmmmmpppmmpEndInput (Bracket.fact (1, 7, 9) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (9, 5, 6) true :: (Bracket.fact (7, 5, 6) true :: (Bracket.fact (8, 5, 6) true :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))))) = true
  rw [bittt_node_rmmppppmmmmpppmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
