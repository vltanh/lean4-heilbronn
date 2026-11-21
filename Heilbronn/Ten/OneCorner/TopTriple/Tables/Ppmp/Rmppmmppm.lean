module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmppmmppm of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmppmmppmEnd : AreaLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (2390540007) 62500000000)),
    .box (0, 3, 9) true ((mkRat (-16672397493) 62500000000)),
    .box (0, 4, 6) false ((mkRat (-7564721351) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-24998053957) 125000000000)),
    .box (1, 2, 9) true ((mkRat (715081273) 25000000000)),
    .box (2, 7, 9) true ((mkRat (1007794711) 20000000000)),
    .support ⟨(0, 1, 6), [], 8, ((1, 6, 8), true)⟩ 7 8 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 4, 9), [], 7, ((0, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 4, 9), [], 7, ((1, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 2, ((2, 6, 8), false)⟩ 0 2 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩],
    ⟨[(.floor (0, 1, 2) false, ((mkRat (10687996881) 62500000000))),
    (.floor (0, 1, 3) false, ((mkRat (52317) 125000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 8) false, ((mkRat (26085936321) 125000000000))),
    (.floor (0, 1, 9) false, ((mkRat (1028081367) 6250000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (118681406527) 125000000000))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 8) false, ((mkRat (276491) 1000000))),
    (.floor (0, 4, 9) false, ((mkRat (24998053957) 125000000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (3409307021) 15625000000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (6, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (902509) 1000000))),
    (.cap (0, 1, 4) false .box, ((mkRat (100233552049) 500000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (4838692757) 25000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (85049) 100000))),
    (.cap (0, 2, 7) true .box, ((mkRat (12909502661) 25000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (85049) 100000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15449041447) 15625000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (16101639281) 31250000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (236374402549) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (15150568041) 15625000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (11353263959) 15625000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (213261695547) 250000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (143431487) 244140625))),
    (.cap (1, 2, 8) true .box, ((mkRat (104361866263) 125000000000))),
    (.cap (1, 3, 8) true .box, ((mkRat (208234294303) 250000000000))),
    (.cap (1, 4, 8) false .box, ((mkRat (53670316687) 125000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (170537877237) 250000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (82618919433) 125000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (142041) 200000))),
    (.cap (3, 4, 8) false .box, ((mkRat (31628695593) 50000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (25044527079) 50000000000))),
    (.cap (6, 7, 8) true .box, ((mkRat (162648804609) 250000000000)))], #[⟨.relation (.fan (0, 2, 8) 9), [48, 31, 15], ⟨areaIndex (0, 2, 9), false, ((mkRat (66449) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [51, 37, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (379749) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [55, 29, 18], ⟨areaIndex (1, 4, 6), false, ((mkRat (50187) 125000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [56, 18, 24], ⟨areaIndex (2, 6, 8), false, ((mkRat (129779) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [56, 30, 18], ⟨areaIndex (1, 6, 8), false, ((mkRat (92579) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [56, 31, 25], ⟨areaIndex (1, 2, 9), false, ((mkRat (129779) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [7, 8, 45, 53, 51], ⟨areaIndex (0, 2, 4), true, ((mkRat (548161) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 6, 9⟩), [71, 13, 6, 11, 65], ⟨areaIndex (0, 4, 6), true, ((mkRat (26177) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 8, 9⟩), [7, 13, 6, 15, 65], ⟨areaIndex (0, 6, 8), true, ((mkRat (55073) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [8, 12, 9, 72, 52], ⟨areaIndex (0, 3, 6), true, ((mkRat (50553) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [8, 13, 74, 11, 66], ⟨areaIndex (0, 4, 6), true, ((mkRat (142881) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [8, 14, 9, 10, 52], ⟨areaIndex (0, 3, 8), true, ((mkRat (706071) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [8, 14, 9, 10, 51], ⟨areaIndex (0, 4, 7), true, ((mkRat (724097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 6, 8⟩), [30, 0, 18, 7, 56], ⟨areaIndex (0, 2, 6), true, ((mkRat (134451) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [27, 8, 32, 5, 60], ⟨areaIndex (0, 3, 7), true, ((mkRat (146679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [27, 76, 35, 5, 50], ⟨areaIndex (2, 3, 8), true, ((mkRat (144227) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [33, 79, 35, 8, 51], ⟨areaIndex (3, 4, 7), true, ((mkRat (136671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 7⟩), [26, 77, 81, 71, 49], ⟨areaIndex (2, 4, 7), true, ((mkRat (47113) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [81, 10, 38, 8, 52], ⟨areaIndex (3, 4, 8), true, ((mkRat (312163) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [82, 21, 38, 17, 61], ⟨areaIndex (1, 4, 7), true, ((mkRat (2809) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 8⟩), [30, 20, 34, 18, 69], ⟨areaIndex (2, 3, 6), true, ((mkRat (112107) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 7, 8⟩), [30, 23, 18, 41, 69], ⟨areaIndex (2, 6, 7), true, ((mkRat (112107) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 2, 6⟩), [30, 3, 19, 73, 48], ⟨areaIndex (1, 6, 8), true, ((mkRat (79169) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [80, 14, 35, 7, 51], ⟨areaIndex (2, 7, 8), true, ((mkRat (1393) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 6, 9⟩), [31, 73, 7, 42, 68], ⟨areaIndex (0, 8, 9), true, ((mkRat (461) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 7, 9⟩), [88, 89, 31, 14, 48], ⟨areaIndex (7, 8, 9), true, ((mkRat (99483) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 6, 7, 9⟩), [14, 42, 73, 90, 64], ⟨areaIndex (0, 8, 9), true, ((mkRat (116047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 6, 9⟩), [31, 87, 19, 42, 68], ⟨areaIndex (1, 8, 9), true, ((mkRat (122157) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 8), [18, 76, 30, 1, 69, 45, 56], ⟨areaIndex (0, 3, 6), true, ((mkRat (27801) 250000))⟩⟩,
    ⟨.relation (.six 0 3 4 7 8 9), [90, 8, 40, 79, 39, 76, 63], ⟨areaIndex (0, 3, 9), true, ((mkRat (173451) 500000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 6), [26, 73, 29, 76, 85, 10, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (141911) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 7), [26, 14, 81, 7, 27, 10, 51], ⟨areaIndex (2, 4, 7), true, ((mkRat (287669) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 4 6 7), [29, 14, 86, 10, 96, 73, 48], ⟨areaIndex (4, 6, 7), true, ((mkRat (149589) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [81, 91, 39, 76, 36, 10, 54], ⟨areaIndex (3, 4, 9), true, ((mkRat (7857) 62500))⟩⟩,
    ⟨.relation (.six 0 9 1 2 6 8), [18, 91, 30, 4, 19, 13, 65], ⟨areaIndex (1, 6, 8), true, ((mkRat (182437) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 7 8), [79, 19, 35, 0, 14, 16, 51], ⟨areaIndex (1, 2, 7), true, ((mkRat (329271) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [42, 0, 91, 18, 13, 19, 70], ⟨areaIndex (0, 6, 8), true, ((mkRat (28121) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [8, 18, 71, 20, 45, 67, 60], ⟨areaIndex (0, 1, 6), true, ((mkRat (2911) 31250))⟩⟩,
    ⟨.relation (.six 1 6 0 3 7 8), [79, 99, 35, 102, 14, 20, 51], ⟨areaIndex (1, 6, 7), true, ((mkRat (105727) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 7 8), [79, 30, 35, 78, 14, 85, 51], ⟨areaIndex (2, 6, 7), true, ((mkRat (69397) 500000))⟩⟩,
    ⟨.relation (.six 2 8 1 4 7 9), [84, 31, 39, 19, 22, 88, 61], ⟨areaIndex (1, 7, 9), true, ((mkRat (13207) 100000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [17, 37, 21, 28, 19, 98, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (42889) 250000))⟩⟩,
    ⟨.relation (.six 4 7 2 6 8 9), [30, 39, 42, 96, 31, 97, 63], ⟨areaIndex (2, 6, 9), true, ((mkRat (132987) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 3 6 8 9), [34, 39, 42, 81, 37, 97, 63], ⟨areaIndex (3, 6, 9), true, ((mkRat (104951) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 7 8), [100, 40, 88, 22, 19, 39, 59], ⟨areaIndex (2, 4, 9), true, ((mkRat (32649) 200000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 3 8), [16, 90, 80, 105, 19, 36, 57], ⟨areaIndex (2, 7, 9), true, ((mkRat (66839) 500000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [17, 90, 21, 110, 19, 39, 61], ⟨areaIndex (1, 7, 9), true, ((mkRat (18433) 125000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 4)), [45, 71, 49], ⟨areaIndex (2, 3, 4), false, ((mkRat (317063) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 8)), [45, 7, 51], ⟨areaIndex (2, 3, 8), false, ((mkRat (222523) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [107, 78, 13], ⟨areaIndex (0, 2, 9), true, ((mkRat (180219) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [31, 48, 91], ⟨areaIndex (0, 2, 9), false, ((mkRat (641443) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [83, 8, 51], ⟨areaIndex (0, 4, 8), true, ((mkRat (79029) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [85, 18, 20], ⟨areaIndex (1, 2, 3), true, ((mkRat (298107) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [104, 18, 103], ⟨areaIndex (1, 2, 7), true, ((mkRat (337521) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [31, 56, 92], ⟨areaIndex (1, 2, 9), false, ((mkRat (309869) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [109, 31, 40], ⟨areaIndex (2, 4, 8), true, ((mkRat (69849) 200000))⟩⟩,
    ⟨.relation (.affine (2, 6, 8, 9)), [31, 107, 42], ⟨areaIndex (2, 6, 8), true, ((mkRat (318987) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [37, 108, 42], ⟨areaIndex (3, 6, 8), true, ((mkRat (290951) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 9, 1) true)) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [117, 119], ⟨areaIndex (2, 3, 9), true, ((mkRat (14689) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [43, 20, 93, 102, 77, 84, 81], ⟨areaIndex (4, 6, 7), true, ((mkRat (49417) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 9, false⟩, [46, 29, 75, 78, 94, 123, 98], ⟨areaIndex (3, 6, 9), true, ((mkRat (143891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 0, 3, true⟩, [48, 121, 101, 78, 5, 51], ⟨areaIndex (0, 3, 6), false, ((mkRat (41919) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [48, 121, 101, 78, 79, 27, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (28283) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 4, true⟩, [48, 31, 91, 114, 2, 17, 21], ⟨areaIndex (1, 4, 9), true, ((mkRat (118379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 2, 3, true⟩, [48, 31, 91, 114, 45, 113], ⟨areaIndex (2, 3, 9), false, ((mkRat (17841) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [48, 31, 91, 114, 79, 27, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (98869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [48, 31, 91, 114, 76, 80], ⟨areaIndex (3, 8, 9), true, ((mkRat (96887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 7, 8, false⟩, [48, 31, 91, 114, 14, 88], ⟨areaIndex (7, 8, 9), true, ((mkRat (49823) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 1, 4, true⟩, [115, 107, 13, 78, 2, 17, 128], ⟨areaIndex (1, 4, 6), true, ((mkRat (62643) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 1, 8, true⟩, [115, 107, 13, 78, 3, 19, 92], ⟨areaIndex (1, 6, 8), true, ((mkRat (44601) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 2, 3, true⟩, [115, 107, 13, 78, 45, 129], ⟨areaIndex (2, 3, 6), false, ((mkRat (67809) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 4, 8, true⟩, [115, 107, 13, 78, 116, 120, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (176409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [51, 122, 101, 93, 8, 116], ⟨areaIndex (0, 4, 6), true, ((mkRat (44593) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 0, 2, false⟩, [56, 121, 134, 18, 0, 7], ⟨areaIndex (0, 2, 6), true, ((mkRat (71321) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 0, 3, false⟩, [56, 121, 134, 18, 1, 45, 76], ⟨areaIndex (0, 3, 6), true, ((mkRat (140519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 1, 4, false⟩, [56, 121, 134, 18, 55, 58], ⟨areaIndex (1, 4, 6), false, ((mkRat (172709) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 1, 8, false⟩, [56, 121, 134, 18, 56], ⟨areaIndex (1, 6, 8), false, ((mkRat (105727) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 2, 3, false⟩, [56, 121, 134, 18, 117, 80], ⟨areaIndex (2, 3, 6), true, ((mkRat (64981) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 2, 7, false⟩, [56, 121, 134, 18, 118, 88], ⟨areaIndex (2, 6, 7), true, ((mkRat (2318) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 2, 8, true⟩, [56, 121, 134, 18, 56], ⟨areaIndex (2, 6, 8), false, ((mkRat (51889) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 3, 8, true⟩, [56, 121, 134, 18, 57, 113], ⟨areaIndex (3, 6, 8), false, ((mkRat (159137) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 8), 9, 2, 3, false⟩, [59, 132, 92, 111, 117, 27, 80], ⟨areaIndex (2, 3, 9), true, ((mkRat (26807) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 0, 3, true⟩, [144, 42, 31, 107, 5, 126, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (8313) 12500))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 0, 8, true⟩, [144, 42, 31, 107, 7, 101], ⟨areaIndex (0, 8, 9), true, ((mkRat (29917) 200000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 1, 4, true⟩, [144, 42, 31, 107, 17, 133, 21], ⟨areaIndex (1, 4, 9), true, ((mkRat (132123) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 1, 8, true⟩, [144, 42, 31, 107, 19, 134], ⟨areaIndex (1, 8, 9), true, ((mkRat (164353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 2, 3, true⟩, [144, 42, 31, 107, 135, 113], ⟨areaIndex (2, 3, 9), false, ((mkRat (33413) 100000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 2, 4, false⟩, [144, 42, 31, 107, 29, 61], ⟨areaIndex (2, 4, 9), false, ((mkRat (438959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 4, 8, true⟩, [144, 42, 31, 107, 120, 136], ⟨areaIndex (4, 8, 9), true, ((mkRat (23553) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 6), 9, 0, 4, true⟩, [145, 42, 131, 125, 8, 137, 116], ⟨areaIndex (0, 4, 9), true, ((mkRat (322163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 2, 6, true⟩, [63, 132, 153, 39, 29, 143, 121], ⟨areaIndex (2, 6, 9), true, ((mkRat (145369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [63, 132, 153, 39, 95, 127, 122], ⟨areaIndex (3, 6, 9), true, ((mkRat (2373) 15625))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [48, 31, 148], ⟨areaIndex (0, 2, 9), false, ((mkRat (121581) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [155, 138, 13], ⟨areaIndex (0, 2, 9), true, ((mkRat (381011) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [142, 18, 20], ⟨areaIndex (1, 2, 3), true, ((mkRat (157981) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [29, 18, 133], ⟨areaIndex (1, 2, 4), true, ((mkRat (155643) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [143, 18, 103], ⟨areaIndex (1, 2, 7), true, ((mkRat (347079) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [56, 31, 150], ⟨areaIndex (1, 2, 9), false, ((mkRat (288771) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [131, 106, 150], ⟨areaIndex (1, 3, 8), true, ((mkRat (108199) 250000))⟩⟩,
    ⟨.relation (.fan (1, 7, 8) 9), [111, 150, 132], ⟨areaIndex (1, 7, 8), true, ((mkRat (411463) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 4, 8) 9), [109, 31, 153], ⟨areaIndex (2, 4, 8), true, ((mkRat (350457) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 6, 8) 9), [31, 155, 42], ⟨areaIndex (2, 6, 8), true, ((mkRat (331369) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [131, 156, 42], ⟨areaIndex (3, 6, 8), true, ((mkRat (341759) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 2, 3, 4⟩), [71, 1, 45, 44, 49], ⟨areaIndex (0, 1, 2), true, ((mkRat (48199) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 8, 9⟩), [7, 13, 138, 148, 157], ⟨areaIndex (0, 6, 8), true, ((mkRat (14127) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [8, 13, 139, 154, 147], ⟨areaIndex (0, 4, 6), true, ((mkRat (200843) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [8, 14, 79, 116, 52], ⟨areaIndex (0, 3, 8), true, ((mkRat (181843) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 2, 4, 7, 8⟩), [160, 164, 161, 21, 56], ⟨areaIndex (1, 4, 7), true, ((mkRat (192073) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 6, 8⟩), [166, 168, 18, 7, 56], ⟨areaIndex (0, 2, 6), true, ((mkRat (76913) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 3, 7, 8⟩), [27, 7, 88, 5, 47], ⟨areaIndex (2, 3, 8), true, ((mkRat (156349) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [27, 171, 35, 5, 113], ⟨areaIndex (0, 3, 7), true, ((mkRat (17143) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [98, 175, 130, 8, 147], ⟨areaIndex (3, 4, 7), true, ((mkRat (43389) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [27, 163, 35, 159, 113], ⟨areaIndex (1, 3, 7), true, ((mkRat (31293) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 7⟩), [176, 2, 172, 8, 52], ⟨areaIndex (1, 3, 4), true, ((mkRat (2559) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [176, 154, 39, 8, 52], ⟨areaIndex (3, 4, 9), true, ((mkRat (18591) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 8⟩), [166, 20, 167, 18, 141], ⟨areaIndex (2, 3, 6), true, ((mkRat (18503) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 8⟩), [166, 20, 167, 18, 135], ⟨areaIndex (1, 6, 8), true, ((mkRat (115399) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [174, 14, 35, 7, 51], ⟨areaIndex (2, 7, 8), true, ((mkRat (183023) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 9⟩), [174, 148, 31, 171, 48], ⟨areaIndex (3, 8, 9), true, ((mkRat (26759) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 4, 9⟩), [165, 148, 31, 116, 48], ⟨areaIndex (4, 8, 9), true, ((mkRat (19241) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 6, 9⟩), [31, 169, 7, 42, 144], ⟨areaIndex (0, 8, 9), true, ((mkRat (18713) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 7, 9⟩), [182, 185, 31, 14, 48], ⟨areaIndex (7, 8, 9), true, ((mkRat (108103) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 6, 9⟩), [31, 181, 19, 42, 144], ⟨areaIndex (1, 8, 9), true, ((mkRat (663) 4000))⟩⟩,
    ⟨.relation (.six 0 3 1 2 6 8), [18, 171, 166, 1, 141, 45, 56], ⟨areaIndex (0, 3, 6), true, ((mkRat (149099) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 7), [26, 14, 176, 7, 27, 116, 51], ⟨areaIndex (2, 4, 7), true, ((mkRat (318641) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [42, 168, 185, 18, 13, 19, 162], ⟨areaIndex (0, 6, 8), true, ((mkRat (20863) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 4), [8, 18, 71, 20, 45, 140, 112], ⟨areaIndex (0, 1, 6), true, ((mkRat (114209) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 7 8), [175, 181, 35, 191, 14, 20, 51], ⟨areaIndex (1, 6, 7), true, ((mkRat (60671) 500000))⟩⟩,
    ⟨.relation (.six 1 8 2 4 7 9), [189, 187, 39, 19, 110, 21, 59], ⟨areaIndex (2, 4, 9), true, ((mkRat (190263) 1000000))⟩⟩,
    ⟨.relation (.six 2 6 0 3 7 8), [175, 166, 35, 173, 14, 180, 51], ⟨areaIndex (2, 6, 7), true, ((mkRat (183861) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 4 9), [8, 31, 179, 7, 154, 174, 147], ⟨areaIndex (2, 4, 8), true, ((mkRat (90929) 250000))⟩⟩,
    ⟨.relation (.six 2 9 0 3 7 8), [175, 31, 35, 158, 14, 146, 51], ⟨areaIndex (2, 7, 9), true, ((mkRat (1909) 12500))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [7, 179, 31, 8, 185, 26, 157], ⟨areaIndex (3, 4, 8), true, ((mkRat (46097) 125000))⟩⟩,
    ⟨.relation (.six 3 6 1 2 4 8), [160, 167, 195, 20, 21, 180, 56], ⟨areaIndex (3, 4, 6), true, ((mkRat (92213) 500000))⟩⟩,
    ⟨.relation (.six 3 9 1 2 4 8), [160, 183, 21, 146, 19, 179, 61], ⟨areaIndex (1, 3, 9), true, ((mkRat (1049) 5000))⟩⟩,
    ⟨.relation (.six 4 7 2 6 8 9), [166, 39, 42, 189, 31, 124, 63], ⟨areaIndex (2, 6, 9), true, ((mkRat (157387) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [8, 186, 116, 130, 171, 39, 62], ⟨areaIndex (0, 7, 9), true, ((mkRat (1593) 5000))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [160, 186, 21, 196, 19, 39, 61], ⟨areaIndex (1, 7, 9), true, ((mkRat (79129) 500000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 3 6), [159, 42, 20, 31, 18, 183, 135], ⟨areaIndex (1, 8, 9), true, ((mkRat (88461) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [200, 173, 13], ⟨areaIndex (0, 2, 9), true, ((mkRat (404213) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [31, 48, 185], ⟨areaIndex (0, 2, 9), false, ((mkRat (303893) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [197, 8, 51], ⟨areaIndex (0, 4, 8), true, ((mkRat (372729) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [179, 8, 147], ⟨areaIndex (0, 4, 9), true, ((mkRat (433139) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [180, 18, 20], ⟨areaIndex (1, 2, 3), true, ((mkRat (41753) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [194, 18, 192], ⟨areaIndex (1, 2, 7), true, ((mkRat (398203) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [31, 56, 203], ⟨areaIndex (1, 2, 9), false, ((mkRat (564973) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [183, 199, 203], ⟨areaIndex (1, 3, 8), true, ((mkRat (246879) 500000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [193, 31, 184], ⟨areaIndex (2, 4, 8), true, ((mkRat (94867) 250000))⟩⟩,
    ⟨.relation (.affine (2, 6, 8, 9)), [31, 200, 42], ⟨areaIndex (2, 6, 8), true, ((mkRat (343387) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [183, 156, 42], ⟨areaIndex (3, 6, 8), true, ((mkRat (87977) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 9, 1) true)) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [208, 210], ⟨areaIndex (2, 3, 9), true, ((mkRat (9347) 62500))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 9, 4) true)) ⟨areaIndex (2, 3, 4), areaIndex (2, 4, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [151, 152], ⟨areaIndex (2, 3, 4), false, ((mkRat (585259) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 0, 2, true⟩, [48, 213, 190, 173, 48], ⟨areaIndex (0, 2, 6), false, ((mkRat (340199) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 0, 3, true⟩, [48, 213, 190, 173, 5, 51], ⟨areaIndex (0, 3, 6), false, ((mkRat (22497) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 7, false⟩, [48, 213, 190, 173, 175, 27, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (62333) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 4, 8, true⟩, [48, 213, 190, 173, 206, 212], ⟨areaIndex (4, 6, 8), true, ((mkRat (112479) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [48, 31, 185, 204, 175, 27, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (12697) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [48, 31, 185, 204, 171, 174], ⟨areaIndex (3, 8, 9), true, ((mkRat (107057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [48, 31, 185, 204, 206, 212], ⟨areaIndex (4, 8, 9), true, ((mkRat (107551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 1, 4, true⟩, [205, 200, 13, 173, 2, 160, 149], ⟨areaIndex (1, 4, 6), true, ((mkRat (68151) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 1, 8, true⟩, [205, 200, 13, 173, 3, 19, 203], ⟨areaIndex (1, 6, 8), true, ((mkRat (66067) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 2, 3, true⟩, [205, 200, 13, 173, 45, 151], ⟨areaIndex (2, 3, 6), false, ((mkRat (1233) 5000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [49, 198, 170, 188, 201, 221, 39], ⟨areaIndex (6, 7, 9), true, ((mkRat (68411) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 0, 2, false⟩, [56, 213, 225, 18, 168, 7], ⟨areaIndex (0, 2, 6), true, ((mkRat (156601) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 1, 2, true⟩, [56, 213, 225, 18, 56], ⟨areaIndex (1, 2, 6), false, ((mkRat (5681) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 1, 8, false⟩, [56, 213, 225, 18, 56], ⟨areaIndex (1, 6, 8), false, ((mkRat (99627) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 2, 3, false⟩, [56, 213, 225, 18, 208, 174], ⟨areaIndex (2, 3, 6), true, ((mkRat (154797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 2, 7, false⟩, [56, 213, 225, 18, 209, 182], ⟨areaIndex (2, 6, 7), true, ((mkRat (36833) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 2, 8, true⟩, [56, 213, 225, 18, 56], ⟨areaIndex (2, 6, 8), false, ((mkRat (477627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 3, 8, true⟩, [56, 213, 225, 18, 57, 113], ⟨areaIndex (3, 6, 8), false, ((mkRat (617377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [61, 223, 31, 193, 27, 176, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (25887) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 0, 2, true⟩, [233, 42, 31, 200, 217, 48], ⟨areaIndex (0, 2, 9), false, ((mkRat (585529) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 0, 3, true⟩, [233, 42, 31, 200, 5, 218, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (157319) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 1, 2, true⟩, [233, 42, 31, 200, 229, 56], ⟨areaIndex (1, 2, 9), false, ((mkRat (554013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 1, 3, true⟩, [233, 42, 31, 200, 208, 20, 57], ⟨areaIndex (1, 3, 9), false, ((mkRat (26589) 62500))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 1, 6, true⟩, [233, 42, 31, 200, 18, 230], ⟨areaIndex (1, 6, 9), false, ((mkRat (225211) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 1, 8, true⟩, [233, 42, 31, 200, 19, 225], ⟨areaIndex (1, 8, 9), true, ((mkRat (93293) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 2, 3, true⟩, [233, 42, 31, 200, 226, 113], ⟨areaIndex (2, 3, 9), false, ((mkRat (1279) 4000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 2, 4, false⟩, [233, 42, 31, 200, 29, 61], ⟨areaIndex (2, 4, 9), false, ((mkRat (16621) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 4, 8, true⟩, [233, 42, 31, 200, 212, 220], ⟨areaIndex (4, 8, 9), true, ((mkRat (117689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 6, true⟩, [62, 244, 222, 179, 231, 29, 213], ⟨areaIndex (2, 6, 9), true, ((mkRat (163367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [63, 186, 244, 39, 8, 175, 171], ⟨areaIndex (0, 3, 9), true, ((mkRat (88513) 200000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 3, false⟩, [63, 186, 244, 39, 178, 177, 211], ⟨areaIndex (1, 3, 9), true, ((mkRat (3586) 15625))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [63, 186, 244, 39, 224, 192, 225], ⟨areaIndex (1, 6, 9), true, ((mkRat (151107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [63, 186, 244, 39, 198, 219, 214], ⟨areaIndex (3, 6, 9), true, ((mkRat (35951) 200000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [245, 228, 13], ⟨areaIndex (0, 2, 9), true, ((mkRat (51621) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [236, 245, 13], ⟨areaIndex (0, 2, 6), false, ((mkRat (164581) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [12, 13, 227], ⟨areaIndex (0, 7, 9), true, ((mkRat (161411) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [231, 18, 20], ⟨areaIndex (1, 2, 3), true, ((mkRat (340797) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 4) 6), [29, 18, 224], ⟨areaIndex (1, 2, 4), true, ((mkRat (161151) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 7) 6), [232, 18, 192], ⟨areaIndex (1, 2, 7), true, ((mkRat (398507) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 6), [213, 18, 225], ⟨areaIndex (1, 2, 8), true, ((mkRat (140131) 200000))⟩⟩,
    ⟨.relation (.fan (1, 2, 9) 6), [245, 18, 248], ⟨areaIndex (1, 2, 9), true, ((mkRat (203737) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 8) 9), [222, 247, 241], ⟨areaIndex (1, 3, 8), true, ((mkRat (523147) 1000000))⟩⟩,
    ⟨.relation (.fan (2, 6, 8) 9), [31, 245, 42], ⟨areaIndex (2, 6, 8), true, ((mkRat (349367) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [222, 249, 42], ⟨areaIndex (3, 6, 8), true, ((mkRat (94953) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [171, 2, 206, 1, 49], ⟨areaIndex (0, 1, 8), true, ((mkRat (226193) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [246, 2, 207, 1, 49], ⟨areaIndex (0, 1, 9), true, ((mkRat (14061) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [8, 14, 175, 206, 52], ⟨areaIndex (0, 3, 8), true, ((mkRat (14909) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 6, 8⟩), [259, 168, 18, 7, 56], ⟨areaIndex (0, 2, 6), true, ((mkRat (78991) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 6, 7, 8⟩), [182, 18, 259, 255, 56], ⟨areaIndex (2, 6, 7), true, ((mkRat (23393) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [27, 8, 176, 5, 216], ⟨areaIndex (0, 3, 7), true, ((mkRat (3569) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [215, 8, 179, 5, 237], ⟨areaIndex (2, 3, 4), true, ((mkRat (30953) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [179, 266, 235, 8, 237], ⟨areaIndex (3, 4, 7), true, ((mkRat (198409) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [27, 258, 35, 253, 113], ⟨areaIndex (1, 3, 7), true, ((mkRat (36107) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [268, 207, 39, 8, 52], ⟨areaIndex (3, 4, 9), true, ((mkRat (179693) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 2, 8⟩), [230, 251, 18, 190, 259], ⟨areaIndex (0, 1, 6), false, ((mkRat (41379) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 8⟩), [259, 20, 260, 18, 230], ⟨areaIndex (2, 3, 6), true, ((mkRat (21271) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 8⟩), [259, 20, 260, 18, 226], ⟨areaIndex (1, 6, 8), true, ((mkRat (137497) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 8⟩), [226, 230, 259, 20, 260], ⟨areaIndex (1, 2, 6), false, ((mkRat (86597) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 6, 9⟩), [31, 273, 256, 42, 233], ⟨areaIndex (1, 8, 9), true, ((mkRat (189971) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 6, 8⟩), [275, 13, 262, 42, 240], ⟨areaIndex (0, 8, 9), true, ((mkRat (3427) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 4⟩), [215, 207, 270, 250, 237], ⟨areaIndex (2, 4, 9), true, ((mkRat (220863) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 8⟩), [215, 276, 31, 246, 236], ⟨areaIndex (3, 8, 9), true, ((mkRat (57029) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 8⟩), [277, 276, 31, 207, 236], ⟨areaIndex (4, 8, 9), true, ((mkRat (133429) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 7), [267, 14, 268, 7, 27, 206, 51], ⟨areaIndex (2, 4, 7), true, ((mkRat (91013) 250000))⟩⟩,
    ⟨.relation (.six 0 8 2 3 4 9), [267, 276, 270, 7, 215, 206, 51], ⟨areaIndex (2, 4, 9), true, ((mkRat (235727) 1000000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 6), [254, 13, 29, 262, 18, 207, 236], ⟨areaIndex (1, 4, 6), true, ((mkRat (3893) 25000))⟩⟩,
    ⟨.relation (.six 0 9 2 4 6 7), [29, 252, 265, 207, 280, 13, 236], ⟨areaIndex (4, 6, 7), true, ((mkRat (123767) 500000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [42, 168, 276, 18, 13, 256, 238], ⟨areaIndex (0, 6, 8), true, ((mkRat (178743) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 8), [263, 18, 7, 20, 45, 230, 271], ⟨areaIndex (2, 3, 8), true, ((mkRat (85699) 500000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 4 9), [270, 18, 281, 20, 215, 282, 240], ⟨areaIndex (2, 3, 4), true, ((mkRat (34369) 125000))⟩⟩,
    ⟨.relation (.six 1 9 2 3 7 8), [27, 275, 35, 257, 285, 202, 239], ⟨areaIndex (2, 7, 8), true, ((mkRat (48591) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [7, 270, 31, 8, 276, 286, 236], ⟨areaIndex (3, 4, 8), true, ((mkRat (222123) 500000))⟩⟩,
    ⟨.relation (.six 4 7 2 6 8 9), [259, 39, 42, 280, 31, 283, 63], ⟨areaIndex (2, 6, 9), true, ((mkRat (178419) 1000000))⟩⟩,
    ⟨.relation (.six 6 8 0 1 2 3), [253, 284, 1, 259, 45, 230, 234], ⟨areaIndex (0, 1, 2), true, ((mkRat (10529) 50000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 3 6), [253, 42, 20, 31, 18, 278, 226], ⟨areaIndex (1, 8, 9), true, ((mkRat (206611) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [289, 264, 13], ⟨areaIndex (0, 2, 9), true, ((mkRat (429401) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [288, 8, 51], ⟨areaIndex (0, 4, 8), true, ((mkRat (448199) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [270, 8, 237], ⟨areaIndex (0, 4, 9), true, ((mkRat (124967) 250000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [272, 18, 20], ⟨areaIndex (1, 2, 3), true, ((mkRat (44521) 125000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [29, 18, 282], ⟨areaIndex (1, 2, 4), true, ((mkRat (8543) 25000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [289, 18, 248], ⟨areaIndex (1, 2, 9), true, ((mkRat (211263) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [31, 297, 291], ⟨areaIndex (1, 2, 8), true, ((mkRat (722137) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 8, 9)), [31, 56, 291], ⟨areaIndex (1, 2, 9), false, ((mkRat (133821) 250000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [281, 31, 279], ⟨areaIndex (2, 4, 8), true, ((mkRat (115539) 250000))⟩⟩,
    ⟨.relation (.affine (2, 6, 8, 9)), [31, 289, 42], ⟨areaIndex (2, 6, 8), true, ((mkRat (364419) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [278, 249, 42], ⟨areaIndex (3, 6, 8), true, ((mkRat (386813) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 9, 1) true)) ⟨areaIndex (1, 2, 3), areaIndex (1, 2, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [295, 299], ⟨areaIndex (2, 3, 9), true, ((mkRat (169803) 1000000))⟩⟩,
    ⟨.support (.relation (.supportPent (2, 3, 7, 9, 4) true)) ⟨areaIndex (2, 3, 4), areaIndex (2, 4, 9), areaIndex (2, 3, 9), (mkRat (1023) 1000)⟩, [242, 243], ⟨areaIndex (2, 3, 4), false, ((mkRat (269233) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 0, 2, true⟩, [48, 301, 284, 264, 48], ⟨areaIndex (0, 2, 6), false, ((mkRat (4802) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 0, 3, true⟩, [48, 301, 284, 264, 5, 51], ⟨areaIndex (0, 3, 6), false, ((mkRat (64423) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 3, 4, false⟩, [48, 301, 284, 264, 8, 286, 62], ⟨areaIndex (3, 4, 6), true, ((mkRat (29503) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 4, 8, true⟩, [48, 301, 284, 264, 293, 300], ⟨areaIndex (4, 6, 8), true, ((mkRat (289173) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 8, false⟩, [48, 31, 276, 292, 263, 285], ⟨areaIndex (3, 8, 9), true, ((mkRat (23209) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 4, 8, true⟩, [48, 31, 276, 292, 293, 300], ⟨areaIndex (4, 8, 9), true, ((mkRat (142121) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 7, 8, false⟩, [48, 31, 276, 292, 14, 287], ⟨areaIndex (7, 8, 9), true, ((mkRat (57523) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 1, 8, true⟩, [236, 289, 13, 264, 261, 298, 291], ⟨areaIndex (1, 6, 8), true, ((mkRat (294459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 2, 3, true⟩, [236, 289, 13, 264, 45, 242], ⟨areaIndex (2, 3, 6), false, ((mkRat (230509) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 0, 2, false⟩, [56, 301, 312, 18, 290, 7], ⟨areaIndex (0, 2, 6), true, ((mkRat (8461) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 0, 3, false⟩, [56, 301, 312, 18, 1, 45, 263], ⟨areaIndex (0, 3, 6), true, ((mkRat (178213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 1, 8, false⟩, [56, 301, 312, 18, 56], ⟨areaIndex (1, 6, 8), false, ((mkRat (94369) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 2, 3, false⟩, [56, 301, 312, 18, 295, 285], ⟨areaIndex (2, 3, 6), true, ((mkRat (87277) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 2, 8, true⟩, [56, 301, 312, 18, 56], ⟨areaIndex (2, 6, 8), false, ((mkRat (111859) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 8), 6, 3, 7, false⟩, [56, 301, 312, 18, 269, 27, 35], ⟨areaIndex (3, 6, 7), true, ((mkRat (131207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 4), 9, 3, 7, false⟩, [61, 310, 31, 281, 27, 268, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (106803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 0, 2, true⟩, [318, 42, 31, 289, 305, 48], ⟨areaIndex (0, 2, 9), false, ((mkRat (560819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 0, 3, true⟩, [318, 42, 31, 289, 5, 306, 51], ⟨areaIndex (0, 3, 9), false, ((mkRat (24003) 40000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 0, 8, true⟩, [318, 42, 31, 289, 7, 284], ⟨areaIndex (0, 8, 9), true, ((mkRat (907) 5000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 1, 2, true⟩, [318, 42, 31, 289, 274, 56], ⟨areaIndex (1, 2, 9), false, ((mkRat (523827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 1, 3, true⟩, [318, 42, 31, 289, 295, 20, 57], ⟨areaIndex (1, 3, 9), false, ((mkRat (98331) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 1, 4, true⟩, [318, 42, 31, 289, 296, 282, 21], ⟨areaIndex (1, 4, 9), true, ((mkRat (157733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 1, 6, true⟩, [318, 42, 31, 289, 18, 316], ⟨areaIndex (1, 6, 9), false, ((mkRat (201229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 1, 8, true⟩, [318, 42, 31, 289, 298, 312], ⟨areaIndex (1, 8, 9), true, ((mkRat (2113) 10000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 2, 4, false⟩, [318, 42, 31, 289, 29, 61], ⟨areaIndex (2, 4, 9), false, ((mkRat (197821) 500000))⟩⟩,
    ⟨.barycentric ⟨(2, 8, 6), 9, 4, 8, true⟩, [318, 42, 31, 289, 300, 308], ⟨areaIndex (4, 8, 9), true, ((mkRat (39041) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 2, false⟩, [62, 330, 309, 270, 295, 296, 298], ⟨areaIndex (1, 2, 9), true, ((mkRat (9067) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 6, true⟩, [62, 330, 309, 270, 317, 29, 301], ⟨areaIndex (2, 6, 9), true, ((mkRat (95117) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [63, 311, 330, 39, 8, 266, 263], ⟨areaIndex (0, 3, 9), true, ((mkRat (46081) 100000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [63, 311, 330, 39, 307, 319, 302], ⟨areaIndex (3, 6, 9), true, ((mkRat (202739) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [301, 314, 284], ⟨areaIndex (0, 2, 8), true, ((mkRat (356191) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [332, 314, 13], ⟨areaIndex (0, 2, 9), true, ((mkRat (226227) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 6), [321, 332, 13], ⟨areaIndex (0, 2, 6), false, ((mkRat (55517) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [309, 333, 323], ⟨areaIndex (0, 3, 8), true, ((mkRat (151651) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [334, 315, 13], ⟨areaIndex (0, 3, 9), true, ((mkRat (14811) 31250))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [317, 18, 20], ⟨areaIndex (1, 2, 3), true, ((mkRat (180277) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [31, 331, 328], ⟨areaIndex (1, 2, 8), true, ((mkRat (15153) 20000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [56, 31, 331], ⟨areaIndex (1, 8, 9), false, ((mkRat (57709) 200000))⟩⟩,
    ⟨.relation (.fan (2, 6, 8) 9), [31, 332, 42], ⟨areaIndex (2, 6, 8), true, ((mkRat (188117) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [309, 334, 42], ⟨areaIndex (3, 6, 8), true, ((mkRat (51473) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [338, 2, 293, 1, 49], ⟨areaIndex (0, 1, 8), true, ((mkRat (65261) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 9⟩), [339, 2, 294, 1, 49], ⟨areaIndex (0, 1, 9), true, ((mkRat (10247) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 1, 3, 8⟩), [340, 335, 56, 45, 113], ⟨areaIndex (0, 1, 2), true, ((mkRat (42809) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [27, 8, 268, 5, 304], ⟨areaIndex (0, 3, 7), true, ((mkRat (793) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [270, 348, 320, 8, 322], ⟨areaIndex (3, 4, 7), true, ((mkRat (3568) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [349, 294, 39, 8, 52], ⟨areaIndex (3, 4, 9), true, ((mkRat (13049) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 2, 8⟩), [316, 337, 18, 284, 343], ⟨areaIndex (0, 1, 6), false, ((mkRat (234319) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 8⟩), [343, 20, 344, 18, 313], ⟨areaIndex (1, 6, 8), true, ((mkRat (317929) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 1, 2, 3, 9⟩), [313, 327, 332, 20, 18], ⟨areaIndex (3, 6, 9), false, ((mkRat (308531) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 1, 2, 6, 9⟩), [31, 352, 341, 42, 318], ⟨areaIndex (1, 8, 9), true, ((mkRat (5589) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 1, 6, 8⟩), [354, 13, 346, 42, 327], ⟨areaIndex (0, 8, 9), true, ((mkRat (110857) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 4⟩), [303, 294, 350, 336, 322], ⟨areaIndex (2, 4, 9), true, ((mkRat (298869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 3, 4⟩), [329, 322, 350, 336, 294], ⟨areaIndex (2, 3, 9), false, ((mkRat (11439) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 2, 4, 8⟩), [356, 355, 31, 294, 321], ⟨areaIndex (4, 8, 9), true, ((mkRat (201047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 2, 3, 4⟩), [303, 326, 350, 331, 325], ⟨areaIndex (2, 4, 9), true, ((mkRat (154371) 500000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 4 6), [296, 13, 29, 346, 18, 294, 321], ⟨areaIndex (1, 4, 6), true, ((mkRat (4551) 25000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 6 8), [18, 355, 343, 346, 341, 13, 321], ⟨areaIndex (1, 6, 8), true, ((mkRat (66853) 200000))⟩⟩,
    ⟨.relation (.six 0 9 1 2 6 8), [18, 355, 343, 346, 341, 13, 316], ⟨areaIndex (0, 2, 9), true, ((mkRat (496621) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 6 8 9), [42, 347, 355, 18, 13, 341, 324], ⟨areaIndex (0, 6, 8), true, ((mkRat (211877) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 9), [339, 18, 362, 20, 45, 327, 351], ⟨areaIndex (2, 3, 9), true, ((mkRat (219) 1000))⟩⟩,
    ⟨.relation (.six 1 6 0 2 3 9), [339, 18, 362, 20, 45, 327, 357], ⟨areaIndex (0, 1, 6), true, ((mkRat (179441) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 2 3 4 9), [350, 18, 359, 20, 364, 360, 327], ⟨areaIndex (2, 3, 4), true, ((mkRat (27331) 62500))⟩⟩,
    ⟨.relation (.six 1 6 3 4 8 9), [62, 327, 358, 20, 350, 361, 360], ⟨areaIndex (3, 8, 9), false, ((mkRat (53293) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 6 8), [343, 8, 363, 366, 337, 62, 48], ⟨areaIndex (3, 4, 6), true, ((mkRat (322491) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [321, 62, 31, 8, 355, 366, 350], ⟨areaIndex (0, 2, 8), false, ((mkRat (25371) 31250))⟩⟩,
    ⟨.relation (.six 3 4 2 6 8 9), [343, 350, 42, 366, 31, 368, 62], ⟨areaIndex (2, 6, 9), true, ((mkRat (5897) 25000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 2 3), [340, 13, 1, 370, 45, 327, 353], ⟨areaIndex (0, 1, 2), true, ((mkRat (302427) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 2 8), [369, 327, 341, 13, 345, 370, 42], ⟨areaIndex (0, 1, 2), false, ((mkRat (336943) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 2 8), [369, 327, 371, 42, 345, 370, 341], ⟨areaIndex (0, 6, 9), false, ((mkRat (97237) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 2 8), [371, 42, 341, 13, 345, 370, 369], ⟨areaIndex (1, 6, 9), true, ((mkRat (7891) 40000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 2 8), [369, 327, 371, 42, 341, 13, 370], ⟨areaIndex (0, 1, 8), false, ((mkRat (274653) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 2 3), [340, 355, 1, 31, 45, 342, 372], ⟨areaIndex (3, 8, 9), true, ((mkRat (11689) 62500))⟩⟩,
    ⟨.relation (.six 8 9 0 1 2 3), [372, 367, 45, 342, 1, 31, 340], ⟨areaIndex (0, 8, 9), false, ((mkRat (4923) 20000))⟩⟩,
    ⟨.relation (.six 8 9 1 2 3 6), [340, 42, 20, 31, 18, 376, 313], ⟨areaIndex (1, 8, 9), true, ((mkRat (64611) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [374, 365, 373], ⟨areaIndex (0, 1, 9), true, ((mkRat (279479) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 8, 9)), [378, 379, 377], ⟨areaIndex (0, 1, 8), true, ((mkRat (291773) 1000000))⟩⟩]⟩, .interval 380 375⟩

def ppmp_node_rmppmmppmEndInput : Box := [((mkRat (52317) 125000), (mkRat (902509) 1000000)), ((mkRat (204293) 500000), (mkRat (85049) 100000)), ((mkRat (27327) 250000), (mkRat (56893) 250000)), ((mkRat (6439) 62500), (mkRat (111061) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (182683) 1000000), (mkRat (203299) 250000)), ((mkRat (36703) 250000), (mkRat (343109) 500000)), ((mkRat (105097) 125000), 1), ((mkRat (73681) 250000), (mkRat (151789) 250000)), ((mkRat (498613) 1000000), (mkRat (813229) 1000000)), ((mkRat (105097) 125000), 1), ((mkRat (19651) 50000), (mkRat (203299) 250000)), ((mkRat (451819) 1000000), (mkRat (217263) 250000))]

def ppmp_node_rmppmmppmEndFacts0 : List SFact := (Bracket.fact (6, 8, 9) false :: (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmppmmppmEndSignData1 : List SignStep := (ppmp_node_rmppmmppmEnd.signs.drop 0).take 8
def ppmp_node_rmppmmppmEndFacts1 : List SFact := ppmp_node_rmppmmppmEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmppmEndFacts0
theorem ppmp_node_rmppmmppmEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts0 ppmp_node_rmppmmppmEndSignData1 = some ppmp_node_rmppmmppmEndFacts1 := by
  decide +kernel

def ppmp_node_rmppmmppmEndSignData2 : List SignStep := (ppmp_node_rmppmmppmEnd.signs.drop 8).take 8
def ppmp_node_rmppmmppmEndFacts2 : List SFact := ppmp_node_rmppmmppmEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmppmEndFacts1
theorem ppmp_node_rmppmmppmEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts1 ppmp_node_rmppmmppmEndSignData2 = some ppmp_node_rmppmmppmEndFacts2 := by
  decide +kernel

def ppmp_node_rmppmmppmEndSignData3 : List SignStep := (ppmp_node_rmppmmppmEnd.signs.drop 16).take 6
def ppmp_node_rmppmmppmEndFacts3 : List SFact := ppmp_node_rmppmmppmEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmppmEndFacts2
theorem ppmp_node_rmppmmppmEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts2 ppmp_node_rmppmmppmEndSignData3 = some ppmp_node_rmppmmppmEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts0 ppmp_node_rmppmmppmEnd.signs = some ppmp_node_rmppmmppmEndFacts3 := by
  let chunks := ppmp_node_rmppmmppmEndSignData1 ++ (ppmp_node_rmppmmppmEndSignData2 ++ (ppmp_node_rmppmmppmEndSignData3))
  have hSteps : chunks = ppmp_node_rmppmmppmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts0 steps = some ppmp_node_rmppmmppmEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmppmmppmEndSigns1_checked (replaySigns_compose ppmp_node_rmppmmppmEndSigns2_checked (ppmp_node_rmppmmppmEndSigns3_checked)))

theorem ppmp_node_rmppmmppmEndSeeds0_checked :
    (listSlice ppmp_node_rmppmmppmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndSeeds1_checked :
    (listSlice ppmp_node_rmppmmppmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndSeeds2_checked :
    (listSlice ppmp_node_rmppmmppmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndSeeds3_checked :
    (listSlice ppmp_node_rmppmmppmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndSeeds4_checked :
    (listSlice ppmp_node_rmppmmppmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndSeeds5_checked :
    (listSlice ppmp_node_rmppmmppmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndSeeds6_checked :
    (listSlice ppmp_node_rmppmmppmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndSeeds7_checked :
    (listSlice ppmp_node_rmppmmppmEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndSeeds8_checked :
    (listSlice ppmp_node_rmppmmppmEnd.area.seeds (64,1)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndSeeds_checked : ppmp_node_rmppmmppmEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmmppmEndSeeds0_checked, ppmp_node_rmppmmppmEndSeeds1_checked, ppmp_node_rmppmmppmEndSeeds2_checked, ppmp_node_rmppmmppmEndSeeds3_checked, ppmp_node_rmppmmppmEndSeeds4_checked, ppmp_node_rmppmmppmEndSeeds5_checked, ppmp_node_rmppmmppmEndSeeds6_checked, ppmp_node_rmppmmppmEndSeeds7_checked, ppmp_node_rmppmmppmEndSeeds8_checked]

def ppmp_node_rmppmmppmEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (10687996881) 62500000000))⟩,
    ⟨13, true, ((mkRat (52317) 125000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨18, true, ((mkRat (26085936321) 125000000000))⟩,
    ⟨19, true, ((mkRat (1028081367) 6250000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨28, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (118681406527) 125000000000))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (276491) 1000000))⟩,
    ⟨49, true, ((mkRat (24998053957) 125000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (347) 500))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨128, true, ((mkRat (347) 500))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (93) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨234, true, ((mkRat (3409307021) 15625000000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (279) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (902509) 1000000))⟩,
    ⟨14, false, ((mkRat (100233552049) 500000000000))⟩,
    ⟨23, false, ((mkRat (4838692757) 25000000000))⟩,
    ⟨24, false, ((mkRat (85049) 100000))⟩,
    ⟨27, false, ((mkRat (12909502661) 25000000000))⟩,
    ⟨28, false, ((mkRat (85049) 100000))⟩,
    ⟨34, false, ((mkRat (15449041447) 15625000000))⟩,
    ⟨37, false, ((mkRat (16101639281) 31250000000))⟩,
    ⟨38, false, ((mkRat (236374402549) 250000000000))⟩,
    ⟨47, false, ((mkRat (15150568041) 15625000000))⟩,
    ⟨48, false, ((mkRat (11353263959) 15625000000))⟩,
    ⟨78, false, ((mkRat (213261695547) 250000000000))⟩,
    ⟨124, false, ((mkRat (143431487) 244140625))⟩,
    ⟨128, false, ((mkRat (104361866263) 125000000000))⟩,
    ⟨138, false, ((mkRat (208234294303) 250000000000))⟩,
    ⟨148, false, ((mkRat (53670316687) 125000000000))⟩,
    ⟨178, false, ((mkRat (170537877237) 250000000000))⟩,
    ⟨234, false, ((mkRat (82618919433) 125000000000))⟩,
    ⟨248, false, ((mkRat (142041) 200000))⟩,
    ⟨348, false, ((mkRat (31628695593) 50000000000))⟩,
    ⟨478, false, ((mkRat (25044527079) 50000000000))⟩,
    ⟨678, false, ((mkRat (162648804609) 250000000000))⟩,
    ⟨29, false, ((mkRat (66449) 100000))⟩,
    ⟨39, false, ((mkRat (379749) 500000))⟩,
    ⟨146, false, ((mkRat (50187) 125000))⟩,
    ⟨268, false, ((mkRat (129779) 200000))⟩,
    ⟨168, false, ((mkRat (92579) 200000))⟩,
    ⟨129, false, ((mkRat (129779) 200000))⟩,
    ⟨24, true, ((mkRat (548161) 1000000))⟩,
    ⟨46, true, ((mkRat (26177) 250000))⟩,
    ⟨68, true, ((mkRat (55073) 500000))⟩,
    ⟨36, true, ((mkRat (50553) 500000))⟩,
    ⟨46, true, ((mkRat (142881) 1000000))⟩,
    ⟨38, true, ((mkRat (706071) 1000000))⟩,
    ⟨47, true, ((mkRat (724097) 1000000))⟩,
    ⟨26, true, ((mkRat (134451) 1000000))⟩,
    ⟨37, true, ((mkRat (146679) 1000000))⟩,
    ⟨238, true, ((mkRat (144227) 1000000))⟩,
    ⟨347, true, ((mkRat (136671) 1000000))⟩,
    ⟨247, true, ((mkRat (47113) 200000))⟩,
    ⟨348, true, ((mkRat (312163) 1000000))⟩,
    ⟨147, true, ((mkRat (2809) 20000))⟩,
    ⟨236, true, ((mkRat (112107) 1000000))⟩,
    ⟨267, true, ((mkRat (112107) 1000000))⟩,
    ⟨168, true, ((mkRat (79169) 500000))⟩,
    ⟨278, true, ((mkRat (1393) 8000))⟩,
    ⟨89, true, ((mkRat (461) 4000))⟩,
    ⟨789, true, ((mkRat (99483) 1000000))⟩,
    ⟨89, true, ((mkRat (116047) 1000000))⟩,
    ⟨189, true, ((mkRat (122157) 1000000))⟩,
    ⟨36, true, ((mkRat (27801) 250000))⟩,
    ⟨39, true, ((mkRat (173451) 500000))⟩,
    ⟨346, true, ((mkRat (141911) 1000000))⟩,
    ⟨247, true, ((mkRat (287669) 1000000))⟩,
    ⟨467, true, ((mkRat (149589) 1000000))⟩,
    ⟨349, true, ((mkRat (7857) 62500))⟩,
    ⟨168, true, ((mkRat (182437) 1000000))⟩,
    ⟨127, true, ((mkRat (329271) 1000000))⟩,
    ⟨68, true, ((mkRat (28121) 200000))⟩,
    ⟨16, true, ((mkRat (2911) 31250))⟩,
    ⟨167, true, ((mkRat (105727) 1000000))⟩,
    ⟨267, true, ((mkRat (69397) 500000))⟩,
    ⟨179, true, ((mkRat (13207) 100000))⟩,
    ⟨139, true, ((mkRat (42889) 250000))⟩,
    ⟨269, true, ((mkRat (132987) 1000000))⟩,
    ⟨369, true, ((mkRat (104951) 1000000))⟩,
    ⟨249, true, ((mkRat (32649) 200000))⟩,
    ⟨279, true, ((mkRat (66839) 500000))⟩,
    ⟨179, true, ((mkRat (18433) 125000))⟩,
    ⟨234, false, ((mkRat (317063) 500000))⟩,
    ⟨238, false, ((mkRat (222523) 500000))⟩,
    ⟨29, true, ((mkRat (180219) 500000))⟩,
    ⟨29, false, ((mkRat (641443) 1000000))⟩,
    ⟨48, true, ((mkRat (79029) 250000))⟩,
    ⟨123, true, ((mkRat (298107) 1000000))⟩,
    ⟨127, true, ((mkRat (337521) 1000000))⟩,
    ⟨129, false, ((mkRat (309869) 500000))⟩,
    ⟨248, true, ((mkRat (69849) 200000))⟩,
    ⟨268, true, ((mkRat (318987) 1000000))⟩,
    ⟨368, true, ((mkRat (290951) 1000000))⟩,
    ⟨239, true, ((mkRat (14689) 125000))⟩,
    ⟨467, true, ((mkRat (49417) 250000))⟩,
    ⟨369, true, ((mkRat (143891) 1000000))⟩,
    ⟨36, false, ((mkRat (41919) 100000))⟩,
    ⟨367, true, ((mkRat (28283) 250000))⟩,
    ⟨149, true, ((mkRat (118379) 1000000))⟩,
    ⟨239, false, ((mkRat (17841) 50000))⟩,
    ⟨379, true, ((mkRat (98869) 1000000))⟩,
    ⟨389, true, ((mkRat (96887) 1000000))⟩,
    ⟨789, true, ((mkRat (49823) 500000))⟩,
    ⟨146, true, ((mkRat (62643) 500000))⟩,
    ⟨168, true, ((mkRat (44601) 200000))⟩,
    ⟨236, false, ((mkRat (67809) 250000))⟩,
    ⟨468, true, ((mkRat (176409) 1000000))⟩,
    ⟨46, true, ((mkRat (44593) 250000))⟩,
    ⟨26, true, ((mkRat (71321) 500000))⟩,
    ⟨36, true, ((mkRat (140519) 1000000))⟩,
    ⟨146, false, ((mkRat (172709) 500000))⟩,
    ⟨168, false, ((mkRat (105727) 250000))⟩,
    ⟨236, true, ((mkRat (64981) 500000))⟩,
    ⟨267, true, ((mkRat (2318) 15625))⟩,
    ⟨268, false, ((mkRat (51889) 100000))⟩,
    ⟨368, false, ((mkRat (159137) 250000))⟩,
    ⟨239, true, ((mkRat (26807) 200000))⟩,
    ⟨39, false, ((mkRat (8313) 12500))⟩,
    ⟨89, true, ((mkRat (29917) 200000))⟩,
    ⟨149, true, ((mkRat (132123) 1000000))⟩,
    ⟨189, true, ((mkRat (164353) 1000000))⟩,
    ⟨239, false, ((mkRat (33413) 100000))⟩,
    ⟨249, false, ((mkRat (438959) 1000000))⟩,
    ⟨489, true, ((mkRat (23553) 250000))⟩,
    ⟨49, true, ((mkRat (322163) 1000000))⟩,
    ⟨269, true, ((mkRat (145369) 1000000))⟩,
    ⟨369, true, ((mkRat (2373) 15625))⟩,
    ⟨29, false, ((mkRat (121581) 200000))⟩,
    ⟨29, true, ((mkRat (381011) 1000000))⟩,
    ⟨123, true, ((mkRat (157981) 500000))⟩,
    ⟨124, true, ((mkRat (155643) 500000))⟩,
    ⟨127, true, ((mkRat (347079) 1000000))⟩,
    ⟨129, false, ((mkRat (288771) 500000))⟩,
    ⟨138, true, ((mkRat (108199) 250000))⟩,
    ⟨178, true, ((mkRat (411463) 1000000))⟩,
    ⟨248, true, ((mkRat (350457) 1000000))⟩,
    ⟨268, true, ((mkRat (331369) 1000000))⟩,
    ⟨368, true, ((mkRat (341759) 1000000))⟩,
    ⟨12, true, ((mkRat (48199) 250000))⟩,
    ⟨68, true, ((mkRat (14127) 100000))⟩,
    ⟨46, true, ((mkRat (200843) 1000000))⟩,
    ⟨38, true, ((mkRat (181843) 250000))⟩,
    ⟨147, true, ((mkRat (192073) 1000000))⟩,
    ⟨26, true, ((mkRat (76913) 500000))⟩,
    ⟨238, true, ((mkRat (156349) 1000000))⟩,
    ⟨37, true, ((mkRat (17143) 100000))⟩,
    ⟨347, true, ((mkRat (43389) 250000))⟩,
    ⟨137, true, ((mkRat (31293) 200000))⟩,
    ⟨134, true, ((mkRat (2559) 12500))⟩,
    ⟨349, true, ((mkRat (18591) 125000))⟩,
    ⟨236, true, ((mkRat (18503) 125000))⟩,
    ⟨168, true, ((mkRat (115399) 500000))⟩,
    ⟨278, true, ((mkRat (183023) 1000000))⟩,
    ⟨389, true, ((mkRat (26759) 250000))⟩,
    ⟨489, true, ((mkRat (19241) 200000))⟩,
    ⟨89, true, ((mkRat (18713) 125000))⟩,
    ⟨789, true, ((mkRat (108103) 1000000))⟩,
    ⟨189, true, ((mkRat (663) 4000))⟩,
    ⟨36, true, ((mkRat (149099) 1000000))⟩,
    ⟨247, true, ((mkRat (318641) 1000000))⟩,
    ⟨68, true, ((mkRat (20863) 125000))⟩,
    ⟨16, true, ((mkRat (114209) 1000000))⟩,
    ⟨167, true, ((mkRat (60671) 500000))⟩,
    ⟨249, true, ((mkRat (190263) 1000000))⟩,
    ⟨267, true, ((mkRat (183861) 1000000))⟩,
    ⟨248, true, ((mkRat (90929) 250000))⟩,
    ⟨279, true, ((mkRat (1909) 12500))⟩,
    ⟨348, true, ((mkRat (46097) 125000))⟩,
    ⟨346, true, ((mkRat (92213) 500000))⟩,
    ⟨139, true, ((mkRat (1049) 5000))⟩,
    ⟨269, true, ((mkRat (157387) 1000000))⟩,
    ⟨79, true, ((mkRat (1593) 5000))⟩,
    ⟨179, true, ((mkRat (79129) 500000))⟩,
    ⟨189, true, ((mkRat (88461) 500000))⟩,
    ⟨29, true, ((mkRat (404213) 1000000))⟩,
    ⟨29, false, ((mkRat (303893) 500000))⟩,
    ⟨48, true, ((mkRat (372729) 1000000))⟩,
    ⟨49, true, ((mkRat (433139) 1000000))⟩,
    ⟨123, true, ((mkRat (41753) 125000))⟩,
    ⟨127, true, ((mkRat (398203) 1000000))⟩,
    ⟨129, false, ((mkRat (564973) 1000000))⟩,
    ⟨138, true, ((mkRat (246879) 500000))⟩,
    ⟨248, true, ((mkRat (94867) 250000))⟩,
    ⟨268, true, ((mkRat (343387) 1000000))⟩,
    ⟨368, true, ((mkRat (87977) 250000))⟩,
    ⟨239, true, ((mkRat (9347) 62500))⟩,
    ⟨234, false, ((mkRat (585259) 1000000))⟩,
    ⟨26, false, ((mkRat (340199) 1000000))⟩,
    ⟨36, false, ((mkRat (22497) 62500))⟩,
    ⟨367, true, ((mkRat (62333) 500000))⟩,
    ⟨468, true, ((mkRat (112479) 500000))⟩,
    ⟨379, true, ((mkRat (12697) 125000))⟩,
    ⟨389, true, ((mkRat (107057) 1000000))⟩,
    ⟨489, true, ((mkRat (107551) 1000000))⟩,
    ⟨146, true, ((mkRat (68151) 500000))⟩,
    ⟨168, true, ((mkRat (66067) 250000))⟩,
    ⟨236, false, ((mkRat (1233) 5000))⟩,
    ⟨679, true, ((mkRat (68411) 500000))⟩,
    ⟨26, true, ((mkRat (156601) 1000000))⟩,
    ⟨126, false, ((mkRat (5681) 25000))⟩,
    ⟨168, false, ((mkRat (99627) 250000))⟩,
    ⟨236, true, ((mkRat (154797) 1000000))⟩,
    ⟨267, true, ((mkRat (36833) 200000))⟩,
    ⟨268, false, ((mkRat (477627) 1000000))⟩,
    ⟨368, false, ((mkRat (617377) 1000000))⟩,
    ⟨379, true, ((mkRat (25887) 250000))⟩,
    ⟨29, false, ((mkRat (585529) 1000000))⟩,
    ⟨39, false, ((mkRat (157319) 250000))⟩,
    ⟨129, false, ((mkRat (554013) 1000000))⟩,
    ⟨139, false, ((mkRat (26589) 62500))⟩,
    ⟨169, false, ((mkRat (225211) 1000000))⟩,
    ⟨189, true, ((mkRat (93293) 500000))⟩,
    ⟨239, false, ((mkRat (1279) 4000))⟩,
    ⟨249, false, ((mkRat (16621) 40000))⟩,
    ⟨489, true, ((mkRat (117689) 1000000))⟩,
    ⟨269, true, ((mkRat (163367) 1000000))⟩,
    ⟨39, true, ((mkRat (88513) 200000))⟩,
    ⟨139, true, ((mkRat (3586) 15625))⟩,
    ⟨169, true, ((mkRat (151107) 1000000))⟩,
    ⟨369, true, ((mkRat (35951) 200000))⟩,
    ⟨29, true, ((mkRat (51621) 125000))⟩,
    ⟨26, false, ((mkRat (164581) 500000))⟩,
    ⟨79, true, ((mkRat (161411) 500000))⟩,
    ⟨123, true, ((mkRat (340797) 1000000))⟩,
    ⟨124, true, ((mkRat (161151) 500000))⟩,
    ⟨127, true, ((mkRat (398507) 1000000))⟩,
    ⟨128, true, ((mkRat (140131) 200000))⟩,
    ⟨129, true, ((mkRat (203737) 500000))⟩,
    ⟨138, true, ((mkRat (523147) 1000000))⟩,
    ⟨268, true, ((mkRat (349367) 1000000))⟩,
    ⟨368, true, ((mkRat (94953) 250000))⟩,
    ⟨18, true, ((mkRat (226193) 1000000))⟩,
    ⟨19, true, ((mkRat (14061) 62500))⟩,
    ⟨38, true, ((mkRat (14909) 20000))⟩,
    ⟨26, true, ((mkRat (78991) 500000))⟩,
    ⟨267, true, ((mkRat (23393) 125000))⟩,
    ⟨37, true, ((mkRat (3569) 20000))⟩,
    ⟨234, true, ((mkRat (30953) 125000))⟩,
    ⟨347, true, ((mkRat (198409) 1000000))⟩,
    ⟨137, true, ((mkRat (36107) 200000))⟩,
    ⟨349, true, ((mkRat (179693) 1000000))⟩,
    ⟨16, false, ((mkRat (41379) 125000))⟩,
    ⟨236, true, ((mkRat (21271) 125000))⟩,
    ⟨168, true, ((mkRat (137497) 500000))⟩,
    ⟨126, false, ((mkRat (86597) 500000))⟩,
    ⟨189, true, ((mkRat (189971) 1000000))⟩,
    ⟨89, true, ((mkRat (3427) 20000))⟩,
    ⟨249, true, ((mkRat (220863) 1000000))⟩,
    ⟨389, true, ((mkRat (57029) 500000))⟩,
    ⟨489, true, ((mkRat (133429) 1000000))⟩,
    ⟨247, true, ((mkRat (91013) 250000))⟩,
    ⟨249, true, ((mkRat (235727) 1000000))⟩,
    ⟨146, true, ((mkRat (3893) 25000))⟩,
    ⟨467, true, ((mkRat (123767) 500000))⟩,
    ⟨68, true, ((mkRat (178743) 1000000))⟩,
    ⟨238, true, ((mkRat (85699) 500000))⟩,
    ⟨234, true, ((mkRat (34369) 125000))⟩,
    ⟨278, true, ((mkRat (48591) 250000))⟩,
    ⟨348, true, ((mkRat (222123) 500000))⟩,
    ⟨269, true, ((mkRat (178419) 1000000))⟩,
    ⟨12, true, ((mkRat (10529) 50000))⟩,
    ⟨189, true, ((mkRat (206611) 1000000))⟩,
    ⟨29, true, ((mkRat (429401) 1000000))⟩,
    ⟨48, true, ((mkRat (448199) 1000000))⟩,
    ⟨49, true, ((mkRat (124967) 250000))⟩,
    ⟨123, true, ((mkRat (44521) 125000))⟩,
    ⟨124, true, ((mkRat (8543) 25000))⟩,
    ⟨129, true, ((mkRat (211263) 500000))⟩,
    ⟨128, true, ((mkRat (722137) 1000000))⟩,
    ⟨129, false, ((mkRat (133821) 250000))⟩,
    ⟨248, true, ((mkRat (115539) 250000))⟩,
    ⟨268, true, ((mkRat (364419) 1000000))⟩,
    ⟨368, true, ((mkRat (386813) 1000000))⟩,
    ⟨239, true, ((mkRat (169803) 1000000))⟩,
    ⟨234, false, ((mkRat (269233) 500000))⟩,
    ⟨26, false, ((mkRat (4802) 15625))⟩,
    ⟨36, false, ((mkRat (64423) 200000))⟩,
    ⟨346, true, ((mkRat (29503) 125000))⟩,
    ⟨468, true, ((mkRat (289173) 1000000))⟩,
    ⟨389, true, ((mkRat (23209) 200000))⟩,
    ⟨489, true, ((mkRat (142121) 1000000))⟩,
    ⟨789, true, ((mkRat (57523) 500000))⟩,
    ⟨168, true, ((mkRat (294459) 1000000))⟩,
    ⟨236, false, ((mkRat (230509) 1000000))⟩,
    ⟨26, true, ((mkRat (8461) 50000))⟩,
    ⟨36, true, ((mkRat (178213) 1000000))⟩,
    ⟨168, false, ((mkRat (94369) 250000))⟩,
    ⟨236, true, ((mkRat (87277) 500000))⟩,
    ⟨268, false, ((mkRat (111859) 250000))⟩,
    ⟨367, true, ((mkRat (131207) 1000000))⟩,
    ⟨379, true, ((mkRat (106803) 1000000))⟩,
    ⟨29, false, ((mkRat (560819) 1000000))⟩,
    ⟨39, false, ((mkRat (24003) 40000))⟩,
    ⟨89, true, ((mkRat (907) 5000))⟩,
    ⟨129, false, ((mkRat (523827) 1000000))⟩,
    ⟨139, false, ((mkRat (98331) 250000))⟩,
    ⟨149, true, ((mkRat (157733) 1000000))⟩,
    ⟨169, false, ((mkRat (201229) 1000000))⟩,
    ⟨189, true, ((mkRat (2113) 10000))⟩,
    ⟨249, false, ((mkRat (197821) 500000))⟩,
    ⟨489, true, ((mkRat (39041) 250000))⟩,
    ⟨129, true, ((mkRat (9067) 20000))⟩,
    ⟨269, true, ((mkRat (95117) 500000))⟩,
    ⟨39, true, ((mkRat (46081) 100000))⟩,
    ⟨369, true, ((mkRat (202739) 1000000))⟩,
    ⟨28, true, ((mkRat (356191) 500000))⟩,
    ⟨29, true, ((mkRat (226227) 500000))⟩,
    ⟨26, false, ((mkRat (55517) 200000))⟩,
    ⟨38, true, ((mkRat (151651) 200000))⟩,
    ⟨39, true, ((mkRat (14811) 31250))⟩,
    ⟨123, true, ((mkRat (180277) 500000))⟩,
    ⟨128, true, ((mkRat (15153) 20000))⟩,
    ⟨189, false, ((mkRat (57709) 200000))⟩,
    ⟨268, true, ((mkRat (188117) 500000))⟩,
    ⟨368, true, ((mkRat (51473) 125000))⟩,
    ⟨18, true, ((mkRat (65261) 250000))⟩,
    ⟨19, true, ((mkRat (10247) 40000))⟩,
    ⟨12, true, ((mkRat (42809) 200000))⟩,
    ⟨37, true, ((mkRat (793) 4000))⟩,
    ⟨347, true, ((mkRat (3568) 15625))⟩,
    ⟨349, true, ((mkRat (13049) 62500))⟩,
    ⟨16, false, ((mkRat (234319) 1000000))⟩,
    ⟨168, true, ((mkRat (317929) 1000000))⟩,
    ⟨369, false, ((mkRat (308531) 1000000))⟩,
    ⟨189, true, ((mkRat (5589) 25000))⟩,
    ⟨89, true, ((mkRat (110857) 500000))⟩,
    ⟨249, true, ((mkRat (298869) 1000000))⟩,
    ⟨239, false, ((mkRat (11439) 40000))⟩,
    ⟨489, true, ((mkRat (201047) 1000000))⟩,
    ⟨249, true, ((mkRat (154371) 500000))⟩,
    ⟨146, true, ((mkRat (4551) 25000))⟩,
    ⟨168, true, ((mkRat (66853) 200000))⟩,
    ⟨29, true, ((mkRat (496621) 1000000))⟩,
    ⟨68, true, ((mkRat (211877) 1000000))⟩,
    ⟨239, true, ((mkRat (219) 1000))⟩,
    ⟨16, true, ((mkRat (179441) 1000000))⟩,
    ⟨234, true, ((mkRat (27331) 62500))⟩,
    ⟨389, false, ((mkRat (53293) 250000))⟩,
    ⟨346, true, ((mkRat (322491) 1000000))⟩,
    ⟨28, false, ((mkRat (25371) 31250))⟩,
    ⟨269, true, ((mkRat (5897) 25000))⟩,
    ⟨12, true, ((mkRat (302427) 1000000))⟩,
    ⟨12, false, ((mkRat (336943) 1000000))⟩,
    ⟨69, false, ((mkRat (97237) 1000000))⟩,
    ⟨169, true, ((mkRat (7891) 40000))⟩,
    ⟨18, false, ((mkRat (274653) 1000000))⟩,
    ⟨389, true, ((mkRat (11689) 62500))⟩,
    ⟨89, false, ((mkRat (4923) 20000))⟩,
    ⟨189, true, ((mkRat (64611) 250000))⟩,
    ⟨19, true, ((mkRat (279479) 1000000))⟩,
    ⟨18, true, ((mkRat (291773) 1000000))⟩]
theorem ppmp_node_rmppmmppmEndRecords_eq : ppmp_node_rmppmmppmEndRecords = ppmp_node_rmppmmppmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmppmmppmEndArea0_checked :
    ppmp_node_rmppmmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 ppmp_node_rmppmmppmEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndArea1_checked :
    ppmp_node_rmppmmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 ppmp_node_rmppmmppmEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndArea2_checked :
    ppmp_node_rmppmmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 ppmp_node_rmppmmppmEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndArea3_checked :
    ppmp_node_rmppmmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 ppmp_node_rmppmmppmEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndArea4_checked :
    ppmp_node_rmppmmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 ppmp_node_rmppmmppmEndRecords (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndArea5_checked :
    ppmp_node_rmppmmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 ppmp_node_rmppmmppmEndRecords (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndArea6_checked :
    ppmp_node_rmppmmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 ppmp_node_rmppmmppmEndRecords (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndArea7_checked :
    ppmp_node_rmppmmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 ppmp_node_rmppmmppmEndRecords (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndArea8_checked :
    ppmp_node_rmppmmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 ppmp_node_rmppmmppmEndRecords (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndArea9_checked :
    ppmp_node_rmppmmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 ppmp_node_rmppmmppmEndRecords (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndArea10_checked :
    ppmp_node_rmppmmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 ppmp_node_rmppmmppmEndRecords (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndArea11_checked :
    ppmp_node_rmppmmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 ppmp_node_rmppmmppmEndRecords (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndArea12_checked :
    ppmp_node_rmppmmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 ppmp_node_rmppmmppmEndRecords (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndArea13_checked :
    ppmp_node_rmppmmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 ppmp_node_rmppmmppmEndRecords (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndArea14_checked :
    ppmp_node_rmppmmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 ppmp_node_rmppmmppmEndRecords (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndArea15_checked :
    ppmp_node_rmppmmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 ppmp_node_rmppmmppmEndRecords (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndArea16_checked :
    ppmp_node_rmppmmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 ppmp_node_rmppmmppmEndRecords (192,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndArea17_checked :
    ppmp_node_rmppmmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 ppmp_node_rmppmmppmEndRecords (204,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndArea18_checked :
    ppmp_node_rmppmmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 ppmp_node_rmppmmppmEndRecords (216,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndArea19_checked :
    ppmp_node_rmppmmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 ppmp_node_rmppmmppmEndRecords (228,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndArea20_checked :
    ppmp_node_rmppmmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 ppmp_node_rmppmmppmEndRecords (240,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndArea21_checked :
    ppmp_node_rmppmmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 ppmp_node_rmppmmppmEndRecords (252,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndArea22_checked :
    ppmp_node_rmppmmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 ppmp_node_rmppmmppmEndRecords (264,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndArea23_checked :
    ppmp_node_rmppmmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 ppmp_node_rmppmmppmEndRecords (276,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndArea24_checked :
    ppmp_node_rmppmmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 ppmp_node_rmppmmppmEndRecords (288,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndArea25_checked :
    ppmp_node_rmppmmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 ppmp_node_rmppmmppmEndRecords (300,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndArea26_checked :
    ppmp_node_rmppmmppmEnd.area.checkSlice .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 ppmp_node_rmppmmppmEndRecords (312,4) = true := by
  decide +kernel

theorem ppmp_node_rmppmmppmEndArea_checked :
    ppmp_node_rmppmmppmEnd.area.check .ppmp ppmp_node_rmppmmppmEndInput ppmp_node_rmppmmppmEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmppmmppmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 4)] ppmp_node_rmppmmppmEndRecords_eq (by decide +kernel) ppmp_node_rmppmmppmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmmppmEndArea0_checked, ppmp_node_rmppmmppmEndArea1_checked, ppmp_node_rmppmmppmEndArea2_checked, ppmp_node_rmppmmppmEndArea3_checked, ppmp_node_rmppmmppmEndArea4_checked, ppmp_node_rmppmmppmEndArea5_checked, ppmp_node_rmppmmppmEndArea6_checked, ppmp_node_rmppmmppmEndArea7_checked, ppmp_node_rmppmmppmEndArea8_checked, ppmp_node_rmppmmppmEndArea9_checked, ppmp_node_rmppmmppmEndArea10_checked, ppmp_node_rmppmmppmEndArea11_checked, ppmp_node_rmppmmppmEndArea12_checked, ppmp_node_rmppmmppmEndArea13_checked, ppmp_node_rmppmmppmEndArea14_checked, ppmp_node_rmppmmppmEndArea15_checked, ppmp_node_rmppmmppmEndArea16_checked, ppmp_node_rmppmmppmEndArea17_checked, ppmp_node_rmppmmppmEndArea18_checked, ppmp_node_rmppmmppmEndArea19_checked, ppmp_node_rmppmmppmEndArea20_checked, ppmp_node_rmppmmppmEndArea21_checked, ppmp_node_rmppmmppmEndArea22_checked, ppmp_node_rmppmmppmEndArea23_checked, ppmp_node_rmppmmppmEndArea24_checked, ppmp_node_rmppmmppmEndArea25_checked, ppmp_node_rmppmmppmEndArea26_checked]

theorem ppmp_node_rmppmmppmEnd_checked : ppmp_node_rmppmmppmEnd.check .ppmp ppmp_node_rmppmmppmEndInput (Bracket.fact (6, 8, 9) false :: (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rmppmmppmEndSigns_checked ppmp_node_rmppmmppmEndArea_checked
  rw [← ppmp_node_rmppmmppmEndRecords_eq]
  decide +kernel

def ppmp_node_rmppmmppm : Branch :=
  .area ppmp_node_rmppmmppmEnd

theorem ppmp_node_rmppmmppm_checked : ppmp_node_rmppmmppm.check .ppmp [((mkRat (52317) 125000), (mkRat (902509) 1000000)), ((mkRat (204293) 500000), (mkRat (85049) 100000)), ((mkRat (27327) 250000), (mkRat (56893) 250000)), ((mkRat (6439) 62500), (mkRat (111061) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (182683) 1000000), (mkRat (203299) 250000)), ((mkRat (36703) 250000), (mkRat (343109) 500000)), ((mkRat (105097) 125000), 1), ((mkRat (73681) 250000), (mkRat (151789) 250000)), ((mkRat (498613) 1000000), (mkRat (813229) 1000000)), ((mkRat (105097) 125000), 1), ((mkRat (19651) 50000), (mkRat (203299) 250000)), ((mkRat (451819) 1000000), (mkRat (217263) 250000))] (Bracket.fact (6, 8, 9) false :: (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  change ppmp_node_rmppmmppmEnd.check .ppmp ppmp_node_rmppmmppmEndInput (Bracket.fact (6, 8, 9) false :: (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true
  rw [ppmp_node_rmppmmppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
