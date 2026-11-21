module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmppmmppp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmppmmpppEnd : AreaLeaf :=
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
    (.floor (0, 1, 7) false, ((mkRat (5498359749) 15625000000))),
    (.floor (0, 1, 8) false, ((mkRat (26085936321) 125000000000))),
    (.floor (0, 1, 9) false, ((mkRat (1028081367) 6250000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 4) true, ((mkRat (118681406527) 125000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 8) false, ((mkRat (276491) 1000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [9], ((mkRat (279) 1000))),
    (.floor (2, 3, 4) true, ((mkRat (3409307021) 15625000000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (2, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 7) false .box, ((mkRat (902509) 1000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (4838692757) 25000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (85049) 100000))),
    (.cap (0, 2, 8) true .box, ((mkRat (85049) 100000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15449041447) 15625000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (16101639281) 31250000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (236374402549) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (15150568041) 15625000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (11353263959) 15625000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (213261695547) 250000000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (313369595459) 500000000000))),
    (.cap (1, 2, 4) true .box, ((mkRat (143431487) 244140625))),
    (.cap (1, 2, 8) true .box, ((mkRat (104361866263) 125000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (170537877237) 250000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (82618919433) 125000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (142041) 200000))),
    (.cap (3, 4, 8) false .box, ((mkRat (31628695593) 50000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (25044527079) 50000000000)))], #[⟨.relation (.fan (0, 2, 4) 6), [44, 27, 7], ⟨areaIndex (0, 4, 6), false, ((mkRat (66449) 100000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [45, 30, 16], ⟨areaIndex (0, 2, 9), false, ((mkRat (66449) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [48, 36, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (379749) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [59, 39, 40], ⟨areaIndex (7, 8, 9), false, ((mkRat (314891) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 8⟩), [10, 4, 1, 14, 48], ⟨areaIndex (0, 1, 6), true, ((mkRat (144029) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 8⟩), [8, 9, 43, 50, 48], ⟨areaIndex (0, 2, 4), true, ((mkRat (548161) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 6, 8⟩), [6, 14, 8, 10, 48], ⟨areaIndex (0, 2, 6), true, ((mkRat (19141) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 7, 8⟩), [6, 15, 8, 11, 48], ⟨areaIndex (0, 2, 7), true, ((mkRat (34131) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 6, 8⟩), [65, 14, 66, 12, 45], ⟨areaIndex (0, 4, 6), true, ((mkRat (42187) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [67, 14, 8, 13, 51], ⟨areaIndex (0, 2, 6), true, ((mkRat (15039) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [9, 13, 11, 68, 49], ⟨areaIndex (0, 3, 6), true, ((mkRat (22259) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 14, 70, 12, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (39089) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [48, 60, 70, 12, 9], ⟨areaIndex (0, 6, 8), false, ((mkRat (629313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [9, 15, 11, 12, 49], ⟨areaIndex (0, 3, 8), true, ((mkRat (706071) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [9, 15, 11, 12, 48], ⟨areaIndex (0, 4, 7), true, ((mkRat (724097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 1, 4, 6, 8⟩), [28, 19, 27, 20, 53], ⟨areaIndex (2, 6, 8), true, ((mkRat (6161) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 9, 31, 6, 56], ⟨areaIndex (0, 3, 7), true, ((mkRat (146679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [26, 73, 34, 6, 47], ⟨areaIndex (2, 3, 8), true, ((mkRat (144227) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [32, 76, 34, 9, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (136671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [25, 71, 27, 9, 44], ⟨areaIndex (3, 4, 6), true, ((mkRat (11503) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 7⟩), [25, 74, 78, 65, 46], ⟨areaIndex (2, 4, 7), true, ((mkRat (47113) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 2, 7, 8⟩), [80, 22, 38, 18, 57], ⟨areaIndex (1, 4, 7), true, ((mkRat (2809) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 1, 2, 9⟩), [30, 4, 20, 16, 45], ⟨areaIndex (1, 8, 9), true, ((mkRat (98707) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 7⟩), [77, 15, 34, 8, 48], ⟨areaIndex (2, 7, 8), true, ((mkRat (1393) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 6, 9⟩), [75, 16, 8, 41, 72], ⟨areaIndex (2, 8, 9), true, ((mkRat (125321) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 2 4 6), [18, 14, 27, 4, 19, 12, 45], ⟨areaIndex (1, 4, 6), true, ((mkRat (72289) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [78, 16, 39, 73, 35, 12, 51], ⟨areaIndex (3, 4, 9), true, ((mkRat (122019) 1000000))⟩⟩,
    ⟨.relation (.six 1 2 0 3 7 8), [76, 20, 34, 0, 15, 17, 48], ⟨areaIndex (1, 2, 7), true, ((mkRat (329271) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 7 8), [76, 24, 34, 64, 15, 21, 48], ⟨areaIndex (1, 6, 7), true, ((mkRat (125711) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 2 8 9), [8, 86, 84, 9, 16, 25, 61], ⟨areaIndex (3, 4, 8), true, ((mkRat (337039) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 7 8), [76, 37, 34, 71, 15, 79, 48], ⟨areaIndex (4, 6, 7), true, ((mkRat (209133) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 6 8 9), [14, 39, 41, 74, 16, 90, 59], ⟨areaIndex (0, 6, 9), true, ((mkRat (225073) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 1 6 8 9), [24, 39, 41, 81, 82, 90, 59], ⟨areaIndex (1, 6, 9), true, ((mkRat (119091) 1000000))⟩⟩,
    ⟨.relation (.six 4 9 1 2 7 8), [87, 40, 83, 23, 20, 39, 55], ⟨areaIndex (2, 4, 9), true, ((mkRat (32649) 200000))⟩⟩,
    ⟨.relation (.six 6 9 0 2 3 8), [6, 41, 77, 91, 73, 29, 45], ⟨areaIndex (3, 6, 9), true, ((mkRat (25109) 200000))⟩⟩,
    ⟨.relation (.six 8 9 0 1 6 7), [88, 16, 13, 82, 3, 41, 63], ⟨areaIndex (0, 1, 6), true, ((mkRat (5319) 31250))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [9, 41, 79, 16, 70, 40, 60], ⟨areaIndex (3, 8, 9), true, ((mkRat (174217) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 6 7), [33, 16, 13, 96, 76, 41, 63], ⟨areaIndex (0, 3, 6), true, ((mkRat (382) 3125))⟩⟩,
    ⟨.relation (.six 8 9 0 4 6 7), [90, 16, 13, 40, 74, 41, 60], ⟨areaIndex (7, 8, 9), true, ((mkRat (35907) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 3, 8)), [43, 8, 48], ⟨areaIndex (2, 3, 8), false, ((mkRat (222523) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 6, 9)), [29, 69, 91], ⟨areaIndex (0, 2, 9), true, ((mkRat (87677) 200000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [84, 45, 16], ⟨areaIndex (0, 2, 9), false, ((mkRat (632169) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [89, 9, 48], ⟨areaIndex (0, 4, 8), true, ((mkRat (5328) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [86, 9, 62], ⟨areaIndex (0, 4, 9), true, ((mkRat (77993) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [94, 97, 91], ⟨areaIndex (0, 3, 9), true, ((mkRat (236429) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [96, 104, 16], ⟨areaIndex (0, 3, 8), true, ((mkRat (29603) 40000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [16, 91, 41], ⟨areaIndex (0, 6, 8), true, ((mkRat (411073) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [51, 16, 98], ⟨areaIndex (0, 7, 9), false, ((mkRat (616419) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 4, 6)), [27, 19, 85], ⟨areaIndex (1, 2, 4), true, ((mkRat (165289) 500000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 9)), [29, 19, 92], ⟨areaIndex (1, 2, 9), true, ((mkRat (305091) 1000000))⟩⟩,
    ⟨.relation (.affine (2, 4, 8, 9)), [93, 84, 40], ⟨areaIndex (2, 4, 8), true, ((mkRat (190783) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [86, 96, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (97309) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [39, 40, 98], ⟨areaIndex (4, 7, 8), true, ((mkRat (82407) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (0, 2, 3, 7, 9) true)) ⟨areaIndex (0, 2, 9), areaIndex (0, 7, 9), areaIndex (0, 2, 7), (mkRat (1023) 1000)⟩, [100, 107], ⟨areaIndex (0, 2, 7), true, ((mkRat (174231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 2, 3, false⟩, [42, 88, 13, 95, 6, 17, 26], ⟨areaIndex (2, 3, 6), true, ((mkRat (56083) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 7, false⟩, [44, 27, 71, 69, 76, 26, 78], ⟨areaIndex (3, 6, 7), true, ((mkRat (105047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 3, 8, false⟩, [44, 27, 71, 69, 105, 77, 111], ⟨areaIndex (3, 6, 8), true, ((mkRat (244041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 6, 7, 8, false⟩, [44, 27, 71, 69, 15, 83, 112], ⟨areaIndex (6, 7, 8), true, ((mkRat (25297) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 0, 3, true⟩, [45, 75, 106, 69, 6, 48], ⟨areaIndex (0, 3, 6), false, ((mkRat (272323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 1, 4, true⟩, [45, 75, 106, 69, 2, 108, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (20783) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 6, 2, 3, true⟩, [45, 75, 106, 69, 43, 99], ⟨areaIndex (2, 3, 6), false, ((mkRat (184393) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 4, true⟩, [45, 84, 16, 100, 2, 108, 22], ⟨areaIndex (1, 4, 9), true, ((mkRat (59489) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 1, 8, true⟩, [45, 84, 16, 100, 4, 20], ⟨areaIndex (1, 8, 9), true, ((mkRat (53319) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 9), 6, 1, 9, true⟩, [101, 29, 91, 69, 5, 109], ⟨areaIndex (1, 6, 9), true, ((mkRat (132821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [48, 116, 106, 97, 9, 102], ⟨areaIndex (0, 4, 6), true, ((mkRat (456877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [49, 90, 13, 124, 9, 76], ⟨areaIndex (0, 3, 6), true, ((mkRat (10011) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 8, false⟩, [49, 90, 13, 124, 102, 51], ⟨areaIndex (0, 6, 8), false, ((mkRat (277269) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 4, 8, true⟩, [126, 41, 16, 91, 102, 37], ⟨areaIndex (4, 8, 9), true, ((mkRat (103977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 7, 8, false⟩, [126, 41, 16, 91, 15, 117], ⟨areaIndex (7, 8, 9), true, ((mkRat (158813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 6, 0, 2, false⟩, [51, 117, 106, 13, 113, 8], ⟨areaIndex (0, 2, 6), true, ((mkRat (7981) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 6, 3, 4, true⟩, [51, 117, 106, 13, 46, 78, 111], ⟨areaIndex (3, 4, 6), false, ((mkRat (29619) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 6, 3, 8, true⟩, [51, 117, 106, 13, 48, 34], ⟨areaIndex (3, 6, 8), false, ((mkRat (17099) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 6, 4, 7, false⟩, [51, 117, 106, 13, 49, 112], ⟨areaIndex (4, 6, 7), false, ((mkRat (180367) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 6, 7, 8, true⟩, [51, 117, 106, 13, 51], ⟨areaIndex (6, 7, 8), false, ((mkRat (174487) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 4, 9, true⟩, [52, 114, 21, 19, 121, 93, 86], ⟨areaIndex (4, 6, 9), true, ((mkRat (125997) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 4, false⟩, [53, 27, 119, 19, 2, 44], ⟨areaIndex (0, 4, 6), false, ((mkRat (113301) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 0, 8, false⟩, [53, 27, 119, 19, 4, 45, 102], ⟨areaIndex (0, 6, 8), false, ((mkRat (494213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 1, 8, false⟩, [53, 27, 119, 19, 54, 22], ⟨areaIndex (1, 6, 8), false, ((mkRat (555847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 4), 6, 2, 8, false⟩, [53, 27, 119, 19, 20, 110], ⟨areaIndex (2, 6, 8), true, ((mkRat (170261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 8), 9, 2, 8, false⟩, [137, 41, 122, 123, 20, 138], ⟨areaIndex (2, 8, 9), true, ((mkRat (74389) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 2, 6, true⟩, [58, 127, 96, 86, 114, 27, 138], ⟨areaIndex (2, 6, 9), true, ((mkRat (111053) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(3, 8, 4, 6, 2), true, ((mkRat (66) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (3, 4, 8) false [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (4, 6, 8) true [9]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (2, 4, 6) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (2, 3, 8) true), ((mkRat (32444336287) 250000000000))⟩, ⟨.seed (.cap (3, 6, 8) false .box), ((mkRat (36048652689) 50000000000))⟩, ⟨.seed (.cost (2, 3, 6) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (2, 6, 8) false .box), ((mkRat (165584159517) 250000000000))⟩⟩) ⟨areaIndex (2, 3, 8), areaIndex (2, 3, 6), areaIndex (3, 6, 8), (mkRat (1156) 625)⟩, [131, 120], ⟨areaIndex (2, 3, 8), false, ((mkRat (379849) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [138, 129, 106], ⟨areaIndex (0, 2, 8), true, ((mkRat (370477) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 6), [45, 138, 106], ⟨areaIndex (0, 2, 6), false, ((mkRat (67289) 250000))⟩⟩,
    ⟨.relation (.fan (0, 2, 8) 9), [45, 139, 16], ⟨areaIndex (0, 2, 9), false, ((mkRat (76089) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 6), [116, 125, 106], ⟨areaIndex (0, 3, 8), true, ((mkRat (81529) 100000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 9), [136, 16, 41], ⟨areaIndex (0, 6, 9), false, ((mkRat (308213) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [13, 106, 117], ⟨areaIndex (0, 7, 8), true, ((mkRat (757043) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [86, 96, 127], ⟨areaIndex (3, 4, 8), true, ((mkRat (400213) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [127, 134, 41], ⟨areaIndex (4, 6, 8), true, ((mkRat (161487) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [39, 127, 128], ⟨areaIndex (4, 7, 8), true, ((mkRat (35579) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 7, 8⟩), [6, 147, 142, 76, 48], ⟨areaIndex (0, 2, 7), true, ((mkRat (18941) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 6, 7, 8⟩), [151, 106, 142, 13, 51], ⟨areaIndex (0, 2, 6), true, ((mkRat (172053) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 106, 125, 102, 48], ⟨areaIndex (0, 4, 6), true, ((mkRat (470559) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [9, 147, 76, 102, 48], ⟨areaIndex (0, 4, 7), true, ((mkRat (203277) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [118, 51, 145, 13, 106], ⟨areaIndex (0, 3, 7), false, ((mkRat (95167) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 3, 7, 8⟩), [26, 142, 83, 6, 141], ⟨areaIndex (0, 2, 7), true, ((mkRat (112021) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨2, 0, 6, 8, 9⟩), [139, 152, 140, 142, 144], ⟨areaIndex (2, 6, 8), true, ((mkRat (177231) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 9, 78, 6, 155], ⟨areaIndex (2, 3, 4), true, ((mkRat (265347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [26, 145, 34, 6, 155], ⟨areaIndex (2, 3, 8), true, ((mkRat (221901) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 7, 8⟩), [26, 145, 34, 6, 141], ⟨areaIndex (0, 3, 7), true, ((mkRat (11119) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [148, 160, 34, 9, 48], ⟨areaIndex (3, 4, 7), true, ((mkRat (93759) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [158, 153, 27, 9, 44], ⟨areaIndex (3, 4, 6), true, ((mkRat (31329) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 3, 6⟩), [158, 153, 27, 9, 130], ⟨areaIndex (0, 2, 4), true, ((mkRat (359837) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 2, 6, 7⟩), [132, 44, 27, 154, 153], ⟨areaIndex (2, 4, 7), false, ((mkRat (122823) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [161, 153, 162, 154, 46], ⟨areaIndex (4, 6, 7), true, ((mkRat (59071) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 6, 7, 9⟩), [39, 153, 165, 103, 49], ⟨areaIndex (4, 6, 9), true, ((mkRat (438) 3125))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 3, 4⟩), [114, 153, 27, 125, 143], ⟨areaIndex (3, 4, 6), true, ((mkRat (251441) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 3, 4⟩), [114, 153, 27, 125, 130], ⟨areaIndex (0, 2, 6), true, ((mkRat (57123) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 3, 8⟩), [131, 143, 114, 106, 157], ⟨areaIndex (0, 3, 6), false, ((mkRat (64799) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 4, 8⟩), [27, 106, 149, 168, 135], ⟨areaIndex (2, 6, 8), true, ((mkRat (791) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 2, 7, 8⟩), [143, 133, 170, 13, 106], ⟨areaIndex (2, 6, 7), false, ((mkRat (91879) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [167, 13, 115, 153, 132], ⟨areaIndex (0, 3, 6), true, ((mkRat (201851) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [167, 106, 149, 172, 135], ⟨areaIndex (3, 6, 8), true, ((mkRat (297531) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [167, 106, 149, 172, 131], ⟨areaIndex (0, 4, 6), true, ((mkRat (246437) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 8⟩), [115, 106, 173, 13, 169], ⟨areaIndex (6, 7, 8), true, ((mkRat (136677) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 4, 8, 9⟩), [166, 106, 174, 41, 146], ⟨areaIndex (4, 6, 8), true, ((mkRat (67131) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 4, 8⟩), [114, 176, 27, 173, 130], ⟨areaIndex (2, 6, 8), true, ((mkRat (55133) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 7, 8⟩), [114, 175, 177, 115, 131], ⟨areaIndex (2, 6, 7), true, ((mkRat (78699) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 2, 3, 7, 8⟩), [171, 131, 114, 175, 177], ⟨areaIndex (3, 6, 7), false, ((mkRat (145923) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 3, 4, 7, 8⟩), [167, 175, 115, 176, 131], ⟨areaIndex (4, 6, 7), true, ((mkRat (304087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 2, 3, 4⟩), [26, 154, 161, 156, 164], ⟨areaIndex (0, 3, 7), true, ((mkRat (239431) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [34, 154, 150, 181, 51], ⟨areaIndex (3, 4, 7), true, ((mkRat (47127) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 4, 6⟩), [26, 180, 178, 182, 164], ⟨areaIndex (3, 6, 7), true, ((mkRat (29489) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 2, 3, 6, 8⟩), [26, 175, 178, 34, 179], ⟨areaIndex (2, 7, 8), true, ((mkRat (274527) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 3, 6⟩), [131, 45, 159, 106, 177], ⟨areaIndex (0, 3, 8), false, ((mkRat (452617) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 6, 7⟩), [184, 106, 177, 147, 133], ⟨areaIndex (0, 2, 8), true, ((mkRat (801787) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 6, 7⟩), [184, 106, 177, 147, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (32899) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 6, 7⟩), [45, 133, 177, 147, 106], ⟨areaIndex (2, 7, 8), false, ((mkRat (315873) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 2, 6, 7⟩), [45, 133, 177, 147, 184], ⟨areaIndex (0, 6, 8), false, ((mkRat (59123) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 6, 7, 9⟩), [147, 41, 16, 187, 189], ⟨areaIndex (7, 8, 9), true, ((mkRat (10677) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 3, 6, 7⟩), [188, 131, 159, 187, 177], ⟨areaIndex (3, 7, 8), false, ((mkRat (79397) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 2, 4, 6, 7⟩), [184, 176, 177, 150, 133], ⟨areaIndex (2, 4, 8), true, ((mkRat (61111) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 8⟩), [166, 16, 103, 41, 146], ⟨areaIndex (4, 8, 9), true, ((mkRat (68213) 500000))⟩⟩,
    ⟨.relation (.six 0 2 3 6 7 8), [183, 186, 187, 6, 191, 143, 131], ⟨areaIndex (0, 2, 7), true, ((mkRat (241041) 1000000))⟩⟩,
    ⟨.relation (.six 0 2 4 7 8 9), [190, 163, 193, 194, 39, 186, 144], ⟨areaIndex (4, 7, 8), true, ((mkRat (428987) 1000000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 7 8), [164, 185, 195, 6, 192, 181, 9], ⟨areaIndex (2, 7, 8), false, ((mkRat (151553) 500000))⟩⟩,
    ⟨.relation (.six 0 6 2 3 7 8), [196, 169, 34, 168, 159, 13, 106], ⟨areaIndex (2, 3, 7), false, ((mkRat (11153) 125000))⟩⟩]⟩, .interval 26 197⟩

def ppmp_node_rmppmmpppEndInput : Box := [((mkRat (52317) 125000), (mkRat (902509) 1000000)), ((mkRat (204293) 500000), (mkRat (85049) 100000)), ((mkRat (27327) 250000), (mkRat (56893) 250000)), ((mkRat (6439) 62500), (mkRat (111061) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (182683) 1000000), (mkRat (203299) 250000)), ((mkRat (36703) 250000), (mkRat (343109) 500000)), ((mkRat (105097) 125000), 1), ((mkRat (73681) 250000), (mkRat (151789) 250000)), ((mkRat (498613) 1000000), (mkRat (813229) 1000000)), ((mkRat (105097) 125000), 1), ((mkRat (19651) 50000), (mkRat (203299) 250000)), ((mkRat (451819) 1000000), (mkRat (217263) 250000))]

def ppmp_node_rmppmmpppEndFacts0 : List SFact := (Bracket.fact (6, 8, 9) true :: (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))))

def ppmp_node_rmppmmpppEndSignData1 : List SignStep := (ppmp_node_rmppmmpppEnd.signs.drop 0).take 8
def ppmp_node_rmppmmpppEndFacts1 : List SFact := ppmp_node_rmppmmpppEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmpppEndFacts0
theorem ppmp_node_rmppmmpppEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmppmmpppEndInput ppmp_node_rmppmmpppEndFacts0 ppmp_node_rmppmmpppEndSignData1 = some ppmp_node_rmppmmpppEndFacts1 := by
  decide +kernel

def ppmp_node_rmppmmpppEndSignData2 : List SignStep := (ppmp_node_rmppmmpppEnd.signs.drop 8).take 8
def ppmp_node_rmppmmpppEndFacts2 : List SFact := ppmp_node_rmppmmpppEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmpppEndFacts1
theorem ppmp_node_rmppmmpppEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmppmmpppEndInput ppmp_node_rmppmmpppEndFacts1 ppmp_node_rmppmmpppEndSignData2 = some ppmp_node_rmppmmpppEndFacts2 := by
  decide +kernel

def ppmp_node_rmppmmpppEndSignData3 : List SignStep := (ppmp_node_rmppmmpppEnd.signs.drop 16).take 6
def ppmp_node_rmppmmpppEndFacts3 : List SFact := ppmp_node_rmppmmpppEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmpppEndFacts2
theorem ppmp_node_rmppmmpppEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmppmmpppEndInput ppmp_node_rmppmmpppEndFacts2 ppmp_node_rmppmmpppEndSignData3 = some ppmp_node_rmppmmpppEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmppmmpppEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmppmmpppEndInput ppmp_node_rmppmmpppEndFacts0 ppmp_node_rmppmmpppEnd.signs = some ppmp_node_rmppmmpppEndFacts3 := by
  let chunks := ppmp_node_rmppmmpppEndSignData1 ++ (ppmp_node_rmppmmpppEndSignData2 ++ (ppmp_node_rmppmmpppEndSignData3))
  have hSteps : chunks = ppmp_node_rmppmmpppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmppmmpppEndInput ppmp_node_rmppmmpppEndFacts0 steps = some ppmp_node_rmppmmpppEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmppmmpppEndSigns1_checked (replaySigns_compose ppmp_node_rmppmmpppEndSigns2_checked (ppmp_node_rmppmmpppEndSigns3_checked)))

theorem ppmp_node_rmppmmpppEndSeeds0_checked :
    (listSlice ppmp_node_rmppmmpppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmpppEndInput ppmp_node_rmppmmpppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmpppEndSeeds1_checked :
    (listSlice ppmp_node_rmppmmpppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmpppEndInput ppmp_node_rmppmmpppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmpppEndSeeds2_checked :
    (listSlice ppmp_node_rmppmmpppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmpppEndInput ppmp_node_rmppmmpppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmpppEndSeeds3_checked :
    (listSlice ppmp_node_rmppmmpppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmpppEndInput ppmp_node_rmppmmpppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmpppEndSeeds4_checked :
    (listSlice ppmp_node_rmppmmpppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmpppEndInput ppmp_node_rmppmmpppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmpppEndSeeds5_checked :
    (listSlice ppmp_node_rmppmmpppEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmpppEndInput ppmp_node_rmppmmpppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmpppEndSeeds6_checked :
    (listSlice ppmp_node_rmppmmpppEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmpppEndInput ppmp_node_rmppmmpppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmpppEndSeeds7_checked :
    (listSlice ppmp_node_rmppmmpppEnd.area.seeds (56,4)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmpppEndInput ppmp_node_rmppmmpppEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmpppEndSeeds_checked : ppmp_node_rmppmmpppEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmpppEndInput ppmp_node_rmppmmpppEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmmpppEndSeeds0_checked, ppmp_node_rmppmmpppEndSeeds1_checked, ppmp_node_rmppmmpppEndSeeds2_checked, ppmp_node_rmppmmpppEndSeeds3_checked, ppmp_node_rmppmmpppEndSeeds4_checked, ppmp_node_rmppmmpppEndSeeds5_checked, ppmp_node_rmppmmpppEndSeeds6_checked, ppmp_node_rmppmmpppEndSeeds7_checked]

def ppmp_node_rmppmmpppEndRecords : Array Endpoint := #[⟨12, true, ((mkRat (10687996881) 62500000000))⟩,
    ⟨13, true, ((mkRat (52317) 125000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (5498359749) 15625000000))⟩,
    ⟨18, true, ((mkRat (26085936321) 125000000000))⟩,
    ⟨19, true, ((mkRat (1028081367) 6250000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨28, true, ((mkRat (347) 500))⟩,
    ⟨34, true, ((mkRat (118681406527) 125000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (276491) 1000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (347) 500))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨124, true, ((mkRat (279) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨128, true, ((mkRat (347) 500))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (279) 1000))⟩,
    ⟨234, true, ((mkRat (3409307021) 15625000000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨246, true, ((mkRat (93) 1000))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨17, false, ((mkRat (902509) 1000000))⟩,
    ⟨23, false, ((mkRat (4838692757) 25000000000))⟩,
    ⟨24, false, ((mkRat (85049) 100000))⟩,
    ⟨28, false, ((mkRat (85049) 100000))⟩,
    ⟨34, false, ((mkRat (15449041447) 15625000000))⟩,
    ⟨37, false, ((mkRat (16101639281) 31250000000))⟩,
    ⟨38, false, ((mkRat (236374402549) 250000000000))⟩,
    ⟨47, false, ((mkRat (15150568041) 15625000000))⟩,
    ⟨48, false, ((mkRat (11353263959) 15625000000))⟩,
    ⟨78, false, ((mkRat (213261695547) 250000000000))⟩,
    ⟨123, false, ((mkRat (313369595459) 500000000000))⟩,
    ⟨124, false, ((mkRat (143431487) 244140625))⟩,
    ⟨128, false, ((mkRat (104361866263) 125000000000))⟩,
    ⟨178, false, ((mkRat (170537877237) 250000000000))⟩,
    ⟨234, false, ((mkRat (82618919433) 125000000000))⟩,
    ⟨248, false, ((mkRat (142041) 200000))⟩,
    ⟨348, false, ((mkRat (31628695593) 50000000000))⟩,
    ⟨478, false, ((mkRat (25044527079) 50000000000))⟩,
    ⟨46, false, ((mkRat (66449) 100000))⟩,
    ⟨29, false, ((mkRat (66449) 100000))⟩,
    ⟨39, false, ((mkRat (379749) 500000))⟩,
    ⟨789, false, ((mkRat (314891) 1000000))⟩,
    ⟨16, true, ((mkRat (144029) 1000000))⟩,
    ⟨24, true, ((mkRat (548161) 1000000))⟩,
    ⟨26, true, ((mkRat (19141) 200000))⟩,
    ⟨27, true, ((mkRat (34131) 250000))⟩,
    ⟨46, true, ((mkRat (42187) 200000))⟩,
    ⟨26, true, ((mkRat (15039) 125000))⟩,
    ⟨36, true, ((mkRat (22259) 200000))⟩,
    ⟨46, true, ((mkRat (39089) 125000))⟩,
    ⟨68, false, ((mkRat (629313) 1000000))⟩,
    ⟨38, true, ((mkRat (706071) 1000000))⟩,
    ⟨47, true, ((mkRat (724097) 1000000))⟩,
    ⟨268, true, ((mkRat (6161) 40000))⟩,
    ⟨37, true, ((mkRat (146679) 1000000))⟩,
    ⟨238, true, ((mkRat (144227) 1000000))⟩,
    ⟨347, true, ((mkRat (136671) 1000000))⟩,
    ⟨346, true, ((mkRat (11503) 62500))⟩,
    ⟨247, true, ((mkRat (47113) 200000))⟩,
    ⟨147, true, ((mkRat (2809) 20000))⟩,
    ⟨189, true, ((mkRat (98707) 1000000))⟩,
    ⟨278, true, ((mkRat (1393) 8000))⟩,
    ⟨289, true, ((mkRat (125321) 1000000))⟩,
    ⟨146, true, ((mkRat (72289) 500000))⟩,
    ⟨349, true, ((mkRat (122019) 1000000))⟩,
    ⟨127, true, ((mkRat (329271) 1000000))⟩,
    ⟨167, true, ((mkRat (125711) 1000000))⟩,
    ⟨348, true, ((mkRat (337039) 1000000))⟩,
    ⟨467, true, ((mkRat (209133) 1000000))⟩,
    ⟨69, true, ((mkRat (225073) 1000000))⟩,
    ⟨169, true, ((mkRat (119091) 1000000))⟩,
    ⟨249, true, ((mkRat (32649) 200000))⟩,
    ⟨369, true, ((mkRat (25109) 200000))⟩,
    ⟨16, true, ((mkRat (5319) 31250))⟩,
    ⟨389, true, ((mkRat (174217) 1000000))⟩,
    ⟨36, true, ((mkRat (382) 3125))⟩,
    ⟨789, true, ((mkRat (35907) 250000))⟩,
    ⟨238, false, ((mkRat (222523) 500000))⟩,
    ⟨29, true, ((mkRat (87677) 200000))⟩,
    ⟨29, false, ((mkRat (632169) 1000000))⟩,
    ⟨48, true, ((mkRat (5328) 15625))⟩,
    ⟨49, true, ((mkRat (77993) 250000))⟩,
    ⟨39, true, ((mkRat (236429) 500000))⟩,
    ⟨38, true, ((mkRat (29603) 40000))⟩,
    ⟨68, true, ((mkRat (411073) 1000000))⟩,
    ⟨79, false, ((mkRat (616419) 1000000))⟩,
    ⟨124, true, ((mkRat (165289) 500000))⟩,
    ⟨129, true, ((mkRat (305091) 1000000))⟩,
    ⟨248, true, ((mkRat (190783) 500000))⟩,
    ⟨348, true, ((mkRat (97309) 250000))⟩,
    ⟨478, true, ((mkRat (82407) 250000))⟩,
    ⟨27, true, ((mkRat (174231) 1000000))⟩,
    ⟨236, true, ((mkRat (56083) 500000))⟩,
    ⟨367, true, ((mkRat (105047) 1000000))⟩,
    ⟨368, true, ((mkRat (244041) 1000000))⟩,
    ⟨678, true, ((mkRat (25297) 100000))⟩,
    ⟨36, false, ((mkRat (272323) 1000000))⟩,
    ⟨146, true, ((mkRat (20783) 100000))⟩,
    ⟨236, false, ((mkRat (184393) 1000000))⟩,
    ⟨149, true, ((mkRat (59489) 500000))⟩,
    ⟨189, true, ((mkRat (53319) 500000))⟩,
    ⟨169, true, ((mkRat (132821) 1000000))⟩,
    ⟨46, true, ((mkRat (456877) 1000000))⟩,
    ⟨36, true, ((mkRat (10011) 62500))⟩,
    ⟨68, false, ((mkRat (277269) 500000))⟩,
    ⟨489, true, ((mkRat (103977) 1000000))⟩,
    ⟨789, true, ((mkRat (158813) 1000000))⟩,
    ⟨26, true, ((mkRat (7981) 50000))⟩,
    ⟨346, false, ((mkRat (29619) 100000))⟩,
    ⟨368, false, ((mkRat (17099) 50000))⟩,
    ⟨467, false, ((mkRat (180367) 500000))⟩,
    ⟨678, false, ((mkRat (174487) 500000))⟩,
    ⟨469, true, ((mkRat (125997) 1000000))⟩,
    ⟨46, false, ((mkRat (113301) 200000))⟩,
    ⟨68, false, ((mkRat (494213) 1000000))⟩,
    ⟨168, false, ((mkRat (555847) 1000000))⟩,
    ⟨268, true, ((mkRat (170261) 1000000))⟩,
    ⟨289, true, ((mkRat (74389) 500000))⟩,
    ⟨269, true, ((mkRat (111053) 1000000))⟩,
    ⟨238, false, ((mkRat (379849) 1000000))⟩,
    ⟨28, true, ((mkRat (370477) 500000))⟩,
    ⟨26, false, ((mkRat (67289) 250000))⟩,
    ⟨29, false, ((mkRat (76089) 125000))⟩,
    ⟨38, true, ((mkRat (81529) 100000))⟩,
    ⟨69, false, ((mkRat (308213) 1000000))⟩,
    ⟨78, true, ((mkRat (757043) 1000000))⟩,
    ⟨348, true, ((mkRat (400213) 1000000))⟩,
    ⟨468, true, ((mkRat (161487) 500000))⟩,
    ⟨478, true, ((mkRat (35579) 100000))⟩,
    ⟨27, true, ((mkRat (18941) 100000))⟩,
    ⟨26, true, ((mkRat (172053) 1000000))⟩,
    ⟨46, true, ((mkRat (470559) 1000000))⟩,
    ⟨47, true, ((mkRat (203277) 250000))⟩,
    ⟨37, false, ((mkRat (95167) 250000))⟩,
    ⟨27, true, ((mkRat (112021) 500000))⟩,
    ⟨268, true, ((mkRat (177231) 1000000))⟩,
    ⟨234, true, ((mkRat (265347) 1000000))⟩,
    ⟨238, true, ((mkRat (221901) 1000000))⟩,
    ⟨37, true, ((mkRat (11119) 50000))⟩,
    ⟨347, true, ((mkRat (93759) 500000))⟩,
    ⟨346, true, ((mkRat (31329) 125000))⟩,
    ⟨24, true, ((mkRat (359837) 500000))⟩,
    ⟨247, false, ((mkRat (122823) 250000))⟩,
    ⟨467, true, ((mkRat (59071) 200000))⟩,
    ⟨469, true, ((mkRat (438) 3125))⟩,
    ⟨346, true, ((mkRat (251441) 1000000))⟩,
    ⟨26, true, ((mkRat (57123) 250000))⟩,
    ⟨36, false, ((mkRat (64799) 250000))⟩,
    ⟨268, true, ((mkRat (791) 4000))⟩,
    ⟨267, false, ((mkRat (91879) 500000))⟩,
    ⟨36, true, ((mkRat (201851) 1000000))⟩,
    ⟨368, true, ((mkRat (297531) 1000000))⟩,
    ⟨46, true, ((mkRat (246437) 500000))⟩,
    ⟨678, true, ((mkRat (136677) 500000))⟩,
    ⟨468, true, ((mkRat (67131) 200000))⟩,
    ⟨268, true, ((mkRat (55133) 250000))⟩,
    ⟨267, true, ((mkRat (78699) 500000))⟩,
    ⟨367, false, ((mkRat (145923) 1000000))⟩,
    ⟨467, true, ((mkRat (304087) 1000000))⟩,
    ⟨37, true, ((mkRat (239431) 1000000))⟩,
    ⟨347, true, ((mkRat (47127) 250000))⟩,
    ⟨367, true, ((mkRat (29489) 250000))⟩,
    ⟨278, true, ((mkRat (274527) 1000000))⟩,
    ⟨38, false, ((mkRat (452617) 500000))⟩,
    ⟨28, true, ((mkRat (801787) 1000000))⟩,
    ⟨678, true, ((mkRat (32899) 100000))⟩,
    ⟨278, false, ((mkRat (315873) 1000000))⟩,
    ⟨68, false, ((mkRat (59123) 125000))⟩,
    ⟨789, true, ((mkRat (10677) 50000))⟩,
    ⟨378, false, ((mkRat (79397) 500000))⟩,
    ⟨248, true, ((mkRat (61111) 125000))⟩,
    ⟨489, true, ((mkRat (68213) 500000))⟩,
    ⟨27, true, ((mkRat (241041) 1000000))⟩,
    ⟨478, true, ((mkRat (428987) 1000000))⟩,
    ⟨278, false, ((mkRat (151553) 500000))⟩,
    ⟨237, false, ((mkRat (11153) 125000))⟩]
theorem ppmp_node_rmppmmpppEndRecords_eq : ppmp_node_rmppmmpppEndRecords = ppmp_node_rmppmmpppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmppmmpppEndArea0_checked :
    ppmp_node_rmppmmpppEnd.area.checkSlice .ppmp ppmp_node_rmppmmpppEndInput ppmp_node_rmppmmpppEndFacts3 ppmp_node_rmppmmpppEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmpppEndArea1_checked :
    ppmp_node_rmppmmpppEnd.area.checkSlice .ppmp ppmp_node_rmppmmpppEndInput ppmp_node_rmppmmpppEndFacts3 ppmp_node_rmppmmpppEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmpppEndArea2_checked :
    ppmp_node_rmppmmpppEnd.area.checkSlice .ppmp ppmp_node_rmppmmpppEndInput ppmp_node_rmppmmpppEndFacts3 ppmp_node_rmppmmpppEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmpppEndArea3_checked :
    ppmp_node_rmppmmpppEnd.area.checkSlice .ppmp ppmp_node_rmppmmpppEndInput ppmp_node_rmppmmpppEndFacts3 ppmp_node_rmppmmpppEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmpppEndArea4_checked :
    ppmp_node_rmppmmpppEnd.area.checkSlice .ppmp ppmp_node_rmppmmpppEndInput ppmp_node_rmppmmpppEndFacts3 ppmp_node_rmppmmpppEndRecords (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmpppEndArea5_checked :
    ppmp_node_rmppmmpppEnd.area.checkSlice .ppmp ppmp_node_rmppmmpppEndInput ppmp_node_rmppmmpppEndFacts3 ppmp_node_rmppmmpppEndRecords (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmpppEndArea6_checked :
    ppmp_node_rmppmmpppEnd.area.checkSlice .ppmp ppmp_node_rmppmmpppEndInput ppmp_node_rmppmmpppEndFacts3 ppmp_node_rmppmmpppEndRecords (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmpppEndArea7_checked :
    ppmp_node_rmppmmpppEnd.area.checkSlice .ppmp ppmp_node_rmppmmpppEndInput ppmp_node_rmppmmpppEndFacts3 ppmp_node_rmppmmpppEndRecords (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmpppEndArea8_checked :
    ppmp_node_rmppmmpppEnd.area.checkSlice .ppmp ppmp_node_rmppmmpppEndInput ppmp_node_rmppmmpppEndFacts3 ppmp_node_rmppmmpppEndRecords (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmpppEndArea9_checked :
    ppmp_node_rmppmmpppEnd.area.checkSlice .ppmp ppmp_node_rmppmmpppEndInput ppmp_node_rmppmmpppEndFacts3 ppmp_node_rmppmmpppEndRecords (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmpppEndArea10_checked :
    ppmp_node_rmppmmpppEnd.area.checkSlice .ppmp ppmp_node_rmppmmpppEndInput ppmp_node_rmppmmpppEndFacts3 ppmp_node_rmppmmpppEndRecords (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmpppEndArea11_checked :
    ppmp_node_rmppmmpppEnd.area.checkSlice .ppmp ppmp_node_rmppmmpppEndInput ppmp_node_rmppmmpppEndFacts3 ppmp_node_rmppmmpppEndRecords (132,6) = true := by
  decide +kernel

theorem ppmp_node_rmppmmpppEndArea_checked :
    ppmp_node_rmppmmpppEnd.area.check .ppmp ppmp_node_rmppmmpppEndInput ppmp_node_rmppmmpppEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmppmmpppEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 6)] ppmp_node_rmppmmpppEndRecords_eq (by decide +kernel) ppmp_node_rmppmmpppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmmpppEndArea0_checked, ppmp_node_rmppmmpppEndArea1_checked, ppmp_node_rmppmmpppEndArea2_checked, ppmp_node_rmppmmpppEndArea3_checked, ppmp_node_rmppmmpppEndArea4_checked, ppmp_node_rmppmmpppEndArea5_checked, ppmp_node_rmppmmpppEndArea6_checked, ppmp_node_rmppmmpppEndArea7_checked, ppmp_node_rmppmmpppEndArea8_checked, ppmp_node_rmppmmpppEndArea9_checked, ppmp_node_rmppmmpppEndArea10_checked, ppmp_node_rmppmmpppEndArea11_checked]

theorem ppmp_node_rmppmmpppEnd_checked : ppmp_node_rmppmmpppEnd.check .ppmp ppmp_node_rmppmmpppEndInput (Bracket.fact (6, 8, 9) true :: (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rmppmmpppEndSigns_checked ppmp_node_rmppmmpppEndArea_checked
  rw [← ppmp_node_rmppmmpppEndRecords_eq]
  decide +kernel

def ppmp_node_rmppmmppp : Branch :=
  .area ppmp_node_rmppmmpppEnd

theorem ppmp_node_rmppmmppp_checked : ppmp_node_rmppmmppp.check .ppmp [((mkRat (52317) 125000), (mkRat (902509) 1000000)), ((mkRat (204293) 500000), (mkRat (85049) 100000)), ((mkRat (27327) 250000), (mkRat (56893) 250000)), ((mkRat (6439) 62500), (mkRat (111061) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (182683) 1000000), (mkRat (203299) 250000)), ((mkRat (36703) 250000), (mkRat (343109) 500000)), ((mkRat (105097) 125000), 1), ((mkRat (73681) 250000), (mkRat (151789) 250000)), ((mkRat (498613) 1000000), (mkRat (813229) 1000000)), ((mkRat (105097) 125000), 1), ((mkRat (19651) 50000), (mkRat (203299) 250000)), ((mkRat (451819) 1000000), (mkRat (217263) 250000))] (Bracket.fact (6, 8, 9) true :: (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true := by
  change ppmp_node_rmppmmpppEnd.check .ppmp ppmp_node_rmppmmpppEndInput (Bracket.fact (6, 8, 9) true :: (Bracket.fact (2, 8, 9) true :: (Bracket.fact (2, 4, 6) true :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))) = true
  rw [ppmp_node_rmppmmpppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
