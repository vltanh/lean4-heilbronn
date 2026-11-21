module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rmppmmmp of the ppmp table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def ppmp_node_rmppmmmpEnd : AreaLeaf :=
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
    .support ⟨(3, 6, 7), [], 4, ((4, 6, 7), true)⟩ 8 4 true,
    .support ⟨(3, 6, 7), [], 1, ((1, 6, 7), true)⟩ 4 1 true,
    .line ⟨1, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨7, 9, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .capacity ⟨(2, 3, 8), [6], 9, ((2, 8, 9), true)⟩ true ((mkRat (145393332171) 250000000000)),
    .plucker ⟨2, 0, 6, 8, 9⟩ ((2, 6, 9), true),
    .plucker ⟨8, 0, 2, 6, 9⟩ ((6, 8, 9), true)],
    ⟨[(.floor (0, 1, 3) false, ((mkRat (52317) 125000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (5498359749) 15625000000))),
    (.floor (0, 1, 8) false, ((mkRat (26085936321) 125000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (204293) 500000))),
    (.cost (0, 2, 6) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 7) true, ((mkRat (15052512533) 125000000000))),
    (.floor (0, 2, 9) true, ((mkRat (92303458967) 500000000000))),
    (.floor (0, 3, 4) true, ((mkRat (118681406527) 125000000000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [], ((mkRat (93) 1000))),
    (.floor (0, 4, 8) false, ((mkRat (276491) 1000000))),
    (.floor (0, 4, 9) false, ((mkRat (24998053957) 125000000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (0, 7, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 4) true, ((mkRat (66406772471) 500000000000))),
    (.floor (1, 2, 8) true, ((mkRat (47651105401) 125000000000))),
    (.floor (1, 3, 4) true, ((mkRat (10439106843) 62500000000))),
    (.cost (1, 3, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 8) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (2, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (2, 6, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (2, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (2, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (902509) 1000000))),
    (.cap (0, 1, 7) false .box, ((mkRat (902509) 1000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (4838692757) 25000000000))),
    (.cap (0, 2, 8) true .box, ((mkRat (85049) 100000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15449041447) 15625000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (236374402549) 250000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (15150568041) 15625000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (11353263959) 15625000000))),
    (.cap (0, 7, 8) true .box, ((mkRat (213261695547) 250000000000))),
    (.cap (1, 7, 8) true .box, ((mkRat (170537877237) 250000000000))),
    (.cap (2, 3, 4) true .box, ((mkRat (82618919433) 125000000000))),
    (.cap (2, 3, 8) true .box, ((mkRat (145393332171) 250000000000))),
    (.cap (2, 4, 7) false .box, ((mkRat (97117225209) 125000000000))),
    (.cap (2, 4, 8) false .box, ((mkRat (142041) 200000))),
    (.cap (2, 7, 8) true .box, ((mkRat (141220220613) 250000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (31628695593) 50000000000))),
    (.cap (4, 7, 8) true .box, ((mkRat (25044527079) 50000000000)))], #[⟨.relation (.fan (0, 2, 8) 9), [34, 8, 17], ⟨areaIndex (0, 2, 8), true, ((mkRat (185303) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [55, 42, 17], ⟨areaIndex (0, 3, 9), false, ((mkRat (379749) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [56, 43, 14], ⟨areaIndex (0, 4, 6), false, ((mkRat (783637) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [58, 14, 48], ⟨areaIndex (0, 6, 8), false, ((mkRat (667047) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 8⟩), [10, 3, 0, 15, 55], ⟨areaIndex (0, 1, 6), true, ((mkRat (144029) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 4, 6, 8⟩), [5, 15, 6, 12, 53], ⟨areaIndex (0, 4, 6), true, ((mkRat (164269) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [9, 14, 11, 72, 56], ⟨areaIndex (0, 3, 6), true, ((mkRat (106819) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 15, 73, 12, 55], ⟨areaIndex (0, 4, 6), true, ((mkRat (311403) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [9, 16, 11, 12, 56], ⟨areaIndex (0, 3, 8), true, ((mkRat (706071) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [9, 16, 11, 12, 55], ⟨areaIndex (0, 4, 7), true, ((mkRat (724097) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 8⟩), [11, 15, 75, 14, 58], ⟨areaIndex (0, 3, 6), true, ((mkRat (107393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [20, 77, 21, 9, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (7357) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 9, 35, 4, 60], ⟨areaIndex (0, 3, 7), true, ((mkRat (146679) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [28, 9, 37, 4, 68], ⟨areaIndex (2, 3, 4), true, ((mkRat (180083) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [36, 79, 40, 9, 55], ⟨areaIndex (3, 4, 7), true, ((mkRat (136671) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 8⟩), [45, 1, 22, 76, 57], ⟨areaIndex (1, 4, 7), true, ((mkRat (32097) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 6, 7⟩), [81, 74, 78, 76, 54], ⟨areaIndex (4, 6, 7), true, ((mkRat (517) 4000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 8⟩), [81, 12, 45, 9, 56], ⟨areaIndex (3, 4, 8), true, ((mkRat (312163) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 4, 6, 8⟩), [45, 14, 83, 16, 56], ⟨areaIndex (6, 7, 8), true, ((mkRat (119267) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 6, 7, 9⟩), [16, 49, 17, 85, 70], ⟨areaIndex (7, 8, 9), true, ((mkRat (56693) 500000))⟩⟩,
    ⟨.relation (.six 0 3 2 4 6 8), [44, 4, 31, 9, 29, 77, 55], ⟨areaIndex (2, 4, 6), true, ((mkRat (152521) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 6 8), [31, 2, 24, 7, 19, 14, 58], ⟨areaIndex (1, 2, 6), true, ((mkRat (29827) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 8), [78, 16, 44, 79, 84, 14, 56], ⟨areaIndex (3, 6, 8), true, ((mkRat (31279) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 7 9), [81, 17, 46, 75, 41, 12, 58], ⟨areaIndex (3, 4, 9), true, ((mkRat (122019) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 7 8), [79, 24, 40, 71, 16, 21, 55], ⟨areaIndex (1, 6, 7), true, ((mkRat (125711) 1000000))⟩⟩,
    ⟨.relation (.six 2 4 0 3 6 7), [38, 5, 14, 80, 79, 87, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (60407) 500000))⟩⟩,
    ⟨.relation (.six 2 7 0 3 4 9), [9, 33, 90, 7, 13, 26, 68], ⟨areaIndex (2, 4, 7), true, ((mkRat (392613) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 1 3 6), [0, 31, 21, 67, 92, 19, 61], ⟨areaIndex (0, 1, 6), true, ((mkRat (205383) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 6 7), [38, 67, 14, 27, 79, 31, 64], ⟨areaIndex (0, 3, 6), true, ((mkRat (131097) 1000000))⟩⟩,
    ⟨.relation (.six 4 6 0 3 7 8), [79, 44, 40, 74, 16, 78, 55], ⟨areaIndex (4, 6, 7), true, ((mkRat (160313) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 0 2 8 9), [67, 46, 34, 76, 17, 93, 66], ⟨areaIndex (0, 2, 9), true, ((mkRat (69037) 250000))⟩⟩,
    ⟨.relation (.six 4 7 0 6 8 9), [15, 46, 49, 76, 17, 96, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (216009) 1000000))⟩⟩,
    ⟨.relation (.six 4 7 1 6 8 9), [24, 46, 49, 82, 25, 96, 66], ⟨areaIndex (1, 6, 9), true, ((mkRat (26351) 250000))⟩⟩,
    ⟨.relation (.six 6 9 0 3 7 8), [79, 49, 40, 98, 16, 39, 55], ⟨areaIndex (6, 7, 9), true, ((mkRat (1624) 15625))⟩⟩,
    ⟨.relation (.six 7 9 1 2 4 8), [18, 86, 22, 33, 19, 46, 63], ⟨areaIndex (1, 7, 9), true, ((mkRat (107657) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [9, 49, 78, 17, 95, 47, 69], ⟨areaIndex (3, 8, 9), true, ((mkRat (71103) 500000))⟩⟩,
    ⟨.relation (.six 8 9 0 4 6 7), [96, 17, 14, 47, 76, 49, 69], ⟨areaIndex (7, 8, 9), true, ((mkRat (28999) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [91, 94, 14], ⟨areaIndex (0, 1, 7), true, ((mkRat (212047) 500000))⟩⟩,
    ⟨.relation (.affine (0, 2, 8, 9)), [34, 97, 17], ⟨areaIndex (0, 2, 8), true, ((mkRat (115537) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [84, 9, 55], ⟨areaIndex (0, 4, 8), true, ((mkRat (79029) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [90, 9, 68], ⟨areaIndex (0, 4, 9), true, ((mkRat (77993) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [39, 95, 98], ⟨areaIndex (0, 3, 9), true, ((mkRat (220053) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [14, 98, 100], ⟨areaIndex (0, 7, 9), true, ((mkRat (82589) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [17, 98, 49], ⟨areaIndex (0, 6, 8), true, ((mkRat (402009) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 6, 7)), [30, 88, 91], ⟨areaIndex (1, 2, 7), true, ((mkRat (338019) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 6, 8, 9)), [25, 99, 49], ⟨areaIndex (1, 6, 8), true, ((mkRat (72851) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [46, 47, 103], ⟨areaIndex (4, 7, 8), true, ((mkRat (75499) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 21, 95, 94, 9, 20], ⟨areaIndex (3, 4, 6), true, ((mkRat (122099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [50, 21, 95, 94, 76, 82, 81], ⟨areaIndex (4, 6, 7), true, ((mkRat (95829) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [51, 91, 14, 94, 107, 23, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (247) 2000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 8), 9, 3, 7, false⟩, [53, 34, 17, 97, 79, 26, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (98869) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [54, 114, 74, 95, 16, 40, 113], ⟨areaIndex (6, 7, 8), true, ((mkRat (12183) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [54, 114, 74, 95, 109, 117, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (67179) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 3, true⟩, [55, 89, 110, 95, 55], ⟨areaIndex (0, 3, 6), false, ((mkRat (193547) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [55, 89, 110, 95, 9, 106], ⟨areaIndex (0, 4, 6), true, ((mkRat (2797) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [55, 89, 110, 95, 1, 20, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (62237) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [55, 102, 17, 108, 1, 20, 22], ⟨areaIndex (1, 4, 9), true, ((mkRat (100281) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 2, 3, true⟩, [55, 102, 17, 108, 52, 61], ⟨areaIndex (2, 3, 9), false, ((mkRat (466009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [56, 115, 14, 121, 9, 79], ⟨areaIndex (0, 3, 6), true, ((mkRat (158761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [56, 115, 14, 121, 56], ⟨areaIndex (0, 4, 6), false, ((mkRat (684979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 8, false⟩, [56, 115, 14, 121, 106, 58], ⟨areaIndex (0, 6, 8), false, ((mkRat (572297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 0, 3, true⟩, [127, 49, 17, 98, 120, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (70111) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 3, 7, false⟩, [127, 49, 17, 98, 79, 38, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (101723) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 4, 8, true⟩, [127, 49, 17, 98, 106, 44], ⟨areaIndex (4, 8, 9), true, ((mkRat (24177) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 7, 8, false⟩, [127, 49, 17, 98, 16, 118], ⟨areaIndex (7, 8, 9), true, ((mkRat (144453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 6, 0, 1, true⟩, [58, 118, 110, 14, 104, 3], ⟨areaIndex (0, 1, 6), true, ((mkRat (22261) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 6, 0, 8, false⟩, [58, 118, 110, 14, 58], ⟨areaIndex (0, 6, 8), false, ((mkRat (565119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 6, 3, 8, true⟩, [58, 118, 110, 14, 55, 40], ⟨areaIndex (3, 6, 8), false, ((mkRat (176507) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 6, 4, 8, false⟩, [58, 118, 110, 14, 57, 66], ⟨areaIndex (4, 6, 8), false, ((mkRat (541021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 9, 0, 7, true⟩, [58, 131, 17, 109, 58], ⟨areaIndex (0, 7, 9), false, ((mkRat (307797) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 2, 3, false⟩, [136, 119, 98, 14, 4, 26, 28], ⟨areaIndex (2, 3, 6), true, ((mkRat (121099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 7, 8), 9, 3, 6, true⟩, [59, 131, 25, 101, 21, 38, 89], ⟨areaIndex (3, 6, 9), true, ((mkRat (25751) 250000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 9), 6, 0, 4, true⟩, [124, 138, 32, 137, 5, 9, 107], ⟨areaIndex (0, 4, 6), true, ((mkRat (230273) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 4, false⟩, [135, 49, 130, 116, 126, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (297133) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [66, 131, 130, 46, 9, 79, 75], ⟨areaIndex (0, 3, 9), true, ((mkRat (241027) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 2, false⟩, [66, 131, 130, 46, 18, 111, 19], ⟨areaIndex (1, 2, 9), true, ((mkRat (27319) 125000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [66, 131, 130, 46, 122, 91, 112], ⟨areaIndex (1, 6, 9), true, ((mkRat (77853) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [66, 131, 130, 46, 114, 38, 89], ⟨areaIndex (3, 6, 9), true, ((mkRat (56581) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [21, 125, 132], ⟨areaIndex (0, 1, 3), true, ((mkRat (474371) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [102, 141, 17], ⟨areaIndex (0, 3, 8), true, ((mkRat (35863) 50000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 9), [133, 17, 49], ⟨areaIndex (0, 6, 9), false, ((mkRat (379119) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 2, 8) 9), [34, 142, 25], ⟨areaIndex (1, 2, 8), true, ((mkRat (50569) 125000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [25, 143, 49], ⟨areaIndex (1, 6, 8), true, ((mkRat (170853) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 8) 6), [137, 31, 89], ⟨areaIndex (2, 3, 8), true, ((mkRat (185247) 500000))⟩⟩,
    ⟨.relation (.fan (2, 3, 9) 6), [137, 32, 144], ⟨areaIndex (2, 3, 9), true, ((mkRat (327261) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [46, 130, 131], ⟨areaIndex (4, 7, 8), true, ((mkRat (334161) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [146, 1, 106, 145, 54], ⟨areaIndex (0, 1, 8), true, ((mkRat (219129) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [9, 14, 79, 139, 56], ⟨areaIndex (0, 3, 6), true, ((mkRat (160731) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [9, 16, 79, 106, 55], ⟨areaIndex (0, 4, 7), true, ((mkRat (372971) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [20, 154, 21, 9, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (127583) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 9, 81, 4, 60], ⟨areaIndex (0, 3, 7), true, ((mkRat (19103) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [90, 157, 129, 9, 128], ⟨areaIndex (3, 4, 7), true, ((mkRat (164351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [90, 1, 123, 9, 140], ⟨areaIndex (1, 3, 4), true, ((mkRat (179313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [46, 1, 123, 155, 140], ⟨areaIndex (1, 4, 7), true, ((mkRat (14043) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [158, 107, 46, 9, 56], ⟨areaIndex (3, 4, 9), true, ((mkRat (71971) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 8⟩), [21, 110, 149, 154, 134], ⟨areaIndex (0, 1, 6), true, ((mkRat (261489) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 6, 7, 9⟩), [16, 49, 17, 118, 133], ⟨areaIndex (7, 8, 9), true, ((mkRat (9143) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 8⟩), [116, 17, 107, 49, 147], ⟨areaIndex (4, 8, 9), true, ((mkRat (106823) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [156, 16, 38, 106, 158, 110, 55], ⟨areaIndex (4, 6, 7), true, ((mkRat (194619) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 7 8), [157, 149, 40, 162, 16, 21, 55], ⟨areaIndex (1, 6, 7), true, ((mkRat (149213) 1000000))⟩⟩,
    ⟨.relation (.six 2 8 0 1 3 6), [145, 31, 21, 105, 154, 148, 61], ⟨areaIndex (0, 1, 6), true, ((mkRat (130783) 500000))⟩⟩,
    ⟨.relation (.six 2 8 0 3 6 7), [38, 105, 14, 150, 157, 31, 64], ⟨areaIndex (0, 3, 6), true, ((mkRat (162243) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [110, 161, 49, 9, 17, 156, 65], ⟨areaIndex (0, 6, 9), true, ((mkRat (12491) 50000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [110, 161, 49, 9, 17, 156, 147], ⟨areaIndex (3, 4, 8), true, ((mkRat (83367) 200000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [152, 168, 16, 156, 106, 38, 56], ⟨areaIndex (3, 6, 8), true, ((mkRat (177547) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [9, 49, 156, 17, 168, 164, 126], ⟨areaIndex (3, 8, 9), true, ((mkRat (171531) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [170, 9, 55], ⟨areaIndex (0, 4, 8), true, ((mkRat (105197) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [161, 9, 128], ⟨areaIndex (0, 4, 9), true, ((mkRat (392283) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [144, 168, 169], ⟨areaIndex (0, 3, 9), true, ((mkRat (21009) 40000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [172, 55, 17], ⟨areaIndex (0, 3, 9), false, ((mkRat (680967) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [165, 139, 14], ⟨areaIndex (0, 4, 7), true, ((mkRat (149633) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [14, 169, 119], ⟨areaIndex (0, 7, 9), true, ((mkRat (238589) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [17, 169, 49], ⟨areaIndex (0, 6, 8), true, ((mkRat (21791) 50000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [178, 17, 163], ⟨areaIndex (0, 7, 8), true, ((mkRat (358233) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [164, 116, 49], ⟨areaIndex (4, 6, 8), true, ((mkRat (323323) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [46, 164, 163], ⟨areaIndex (4, 7, 8), true, ((mkRat (346111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 21, 168, 167, 9, 159], ⟨areaIndex (3, 4, 6), true, ((mkRat (16259) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [50, 21, 168, 167, 177, 160, 158], ⟨areaIndex (4, 6, 7), true, ((mkRat (209987) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 9, true⟩, [51, 166, 14, 167, 174, 123, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (143231) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [54, 183, 139, 168, 180, 40, 182], ⟨areaIndex (6, 7, 8), true, ((mkRat (27069) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [54, 183, 139, 168, 178, 129, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (147603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [55, 171, 179, 168, 9, 173], ⟨areaIndex (0, 4, 6), true, ((mkRat (509847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 1, 4, true⟩, [55, 171, 179, 168, 1, 159, 22], ⟨areaIndex (1, 4, 6), true, ((mkRat (26557) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 0, 7, true⟩, [55, 172, 17, 175, 157, 58], ⟨areaIndex (0, 7, 9), false, ((mkRat (11987) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [55, 172, 17, 175, 1, 159, 22], ⟨areaIndex (1, 4, 9), true, ((mkRat (101489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 2, 3, true⟩, [55, 172, 17, 175, 52, 61], ⟨areaIndex (2, 3, 9), false, ((mkRat (18159) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 3, true⟩, [176, 144, 169, 168, 176], ⟨areaIndex (0, 3, 6), false, ((mkRat (63597) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [56, 184, 14, 188, 56], ⟨areaIndex (0, 4, 6), false, ((mkRat (13333) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 8, false⟩, [56, 184, 14, 188, 173, 58], ⟨areaIndex (0, 6, 8), false, ((mkRat (546133) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 0, 3, true⟩, [195, 49, 17, 169, 193, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (677633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 0, 8, false⟩, [195, 49, 17, 169, 195], ⟨areaIndex (0, 8, 9), false, ((mkRat (203313) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 1, 8, true⟩, [195, 49, 17, 169, 153, 149], ⟨areaIndex (1, 8, 9), true, ((mkRat (95503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 4, 8, true⟩, [195, 49, 17, 169, 173, 181], ⟨areaIndex (4, 8, 9), true, ((mkRat (126713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 7, 8, false⟩, [195, 49, 17, 169, 180, 186], ⟨areaIndex (7, 8, 9), true, ((mkRat (158881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 6, 3, 8, true⟩, [58, 186, 179, 14, 55, 40], ⟨areaIndex (3, 6, 8), false, ((mkRat (311853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 6, 4, 7, false⟩, [58, 186, 179, 14, 56, 182], ⟨areaIndex (4, 6, 7), false, ((mkRat (330807) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 6, 4, 8, false⟩, [58, 186, 179, 14, 57, 66], ⟨areaIndex (4, 6, 8), false, ((mkRat (21283) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 0, 8, false⟩, [190, 187, 169, 14, 58, 197], ⟨areaIndex (0, 6, 8), false, ((mkRat (135537) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 2, 3, false⟩, [190, 187, 169, 14, 4, 26, 151], ⟨areaIndex (2, 3, 6), true, ((mkRat (129349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(2, 3, 9), 6, 0, 4, true⟩, [192, 144, 32, 205, 5, 9, 174], ⟨areaIndex (0, 4, 6), true, ((mkRat (255243) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 0, 4, false⟩, [203, 49, 199, 185, 194, 57], ⟨areaIndex (0, 4, 9), false, ((mkRat (36583) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 6, 8), 9, 3, 7, false⟩, [203, 49, 199, 185, 158, 38, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (105471) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 1, 6, false⟩, [66, 200, 199, 46, 189, 166, 149], ⟨areaIndex (1, 6, 9), true, ((mkRat (175731) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 9), [204, 17, 49], ⟨areaIndex (0, 6, 9), false, ((mkRat (89037) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [14, 179, 186], ⟨areaIndex (0, 7, 8), true, ((mkRat (186343) 250000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [14, 169, 187], ⟨areaIndex (0, 7, 9), true, ((mkRat (490423) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 6, 8) 9), [198, 209, 49], ⟨areaIndex (1, 6, 8), true, ((mkRat (182117) 500000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [46, 199, 200], ⟨areaIndex (4, 7, 8), true, ((mkRat (189297) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 7⟩), [9, 14, 157, 206, 56], ⟨areaIndex (0, 3, 6), true, ((mkRat (171521) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 179, 215, 173, 55], ⟨areaIndex (0, 4, 6), true, ((mkRat (64247) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 8⟩), [9, 211, 157, 173, 55], ⟨areaIndex (0, 4, 7), true, ((mkRat (408251) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [159, 215, 21, 9, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (26383) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 7⟩), [26, 9, 158, 4, 60], ⟨areaIndex (0, 3, 7), true, ((mkRat (78359) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 9⟩), [161, 219, 208, 9, 196], ⟨areaIndex (3, 4, 7), true, ((mkRat (45267) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [161, 1, 191, 9, 207], ⟨areaIndex (1, 3, 4), true, ((mkRat (187493) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 7, 9⟩), [46, 1, 191, 217, 207], ⟨areaIndex (1, 4, 7), true, ((mkRat (39087) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [220, 174, 46, 9, 56], ⟨areaIndex (3, 4, 9), true, ((mkRat (82159) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 1, 3, 8⟩), [21, 179, 213, 215, 201], ⟨areaIndex (0, 1, 6), true, ((mkRat (330299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [218, 14, 38, 216, 202], ⟨areaIndex (0, 3, 6), true, ((mkRat (181579) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 8⟩), [185, 17, 174, 49, 210], ⟨areaIndex (4, 8, 9), true, ((mkRat (139837) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 6, 7, 8⟩), [212, 49, 17, 187, 210], ⟨areaIndex (7, 8, 9), true, ((mkRat (83303) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 6 7), [218, 211, 38, 173, 220, 179, 55], ⟨areaIndex (4, 6, 7), true, ((mkRat (57211) 250000))⟩⟩,
    ⟨.relation (.six 0 8 4 6 7 9), [228, 17, 187, 173, 46, 179, 58], ⟨areaIndex (4, 6, 9), true, ((mkRat (145271) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 8 9), [179, 223, 49, 9, 17, 218, 210], ⟨areaIndex (3, 4, 8), true, ((mkRat (483451) 1000000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [214, 225, 211, 218, 173, 38, 56], ⟨areaIndex (3, 6, 8), true, ((mkRat (10633) 50000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 9), [46, 225, 212, 218, 174, 38, 56], ⟨areaIndex (3, 6, 9), true, ((mkRat (761) 6250))⟩⟩,
    ⟨.relation (.six 4 7 0 6 8 9), [179, 46, 49, 217, 17, 228, 66], ⟨areaIndex (0, 6, 9), true, ((mkRat (275007) 1000000))⟩⟩,
    ⟨.relation (.six 8 9 0 3 4 6), [9, 49, 218, 17, 225, 226, 194], ⟨areaIndex (3, 8, 9), true, ((mkRat (94471) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [220, 9, 56], ⟨areaIndex (0, 3, 7), true, ((mkRat (80441) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [230, 9, 55], ⟨areaIndex (0, 4, 8), true, ((mkRat (121851) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [223, 9, 196], ⟨areaIndex (0, 4, 9), true, ((mkRat (54517) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 9)), [232, 225, 233], ⟨areaIndex (0, 3, 9), true, ((mkRat (289173) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [234, 238, 17], ⟨areaIndex (0, 3, 8), true, ((mkRat (13442) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 8, 9)), [234, 55, 17], ⟨areaIndex (0, 3, 9), false, ((mkRat (165889) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 7)), [228, 216, 14], ⟨areaIndex (0, 4, 7), true, ((mkRat (41791) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 7, 8)), [66, 56, 211], ⟨areaIndex (0, 4, 8), false, ((mkRat (145031) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [14, 233, 187], ⟨areaIndex (0, 7, 9), true, ((mkRat (51561) 100000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [17, 233, 49], ⟨areaIndex (0, 6, 8), true, ((mkRat (461007) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 7, 8, 9)), [243, 17, 227], ⟨areaIndex (0, 7, 8), true, ((mkRat (48451) 62500))⟩⟩,
    ⟨.relation (.affine (4, 6, 8, 9)), [226, 229, 49], ⟨areaIndex (4, 6, 8), true, ((mkRat (94527) 250000))⟩⟩,
    ⟨.relation (.affine (4, 7, 8, 9)), [46, 226, 227], ⟨areaIndex (4, 7, 8), true, ((mkRat (399443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 3, 4, false⟩, [50, 21, 225, 224, 9, 221], ⟨areaIndex (3, 4, 6), true, ((mkRat (135559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 6, 4, 7, true⟩, [50, 21, 225, 224, 241, 222, 220], ⟨areaIndex (4, 6, 7), true, ((mkRat (235411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [54, 248, 216, 225, 245, 40, 247], ⟨areaIndex (6, 7, 8), true, ((mkRat (242811) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 9, false⟩, [54, 248, 216, 225, 243, 208, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (157423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 4, true⟩, [55, 231, 244, 225, 9, 236], ⟨areaIndex (0, 4, 6), true, ((mkRat (278269) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 6, 0, 7, true⟩, [55, 231, 244, 225, 235, 58], ⟨areaIndex (0, 6, 7), false, ((mkRat (20851) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 1, 4, true⟩, [55, 234, 17, 238, 1, 221, 22], ⟨areaIndex (1, 4, 9), true, ((mkRat (51147) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 3, true⟩, [240, 232, 233, 225, 240], ⟨areaIndex (0, 3, 6), false, ((mkRat (266789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [56, 249, 14, 252, 9, 235], ⟨areaIndex (0, 3, 6), true, ((mkRat (45851) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 4, false⟩, [56, 249, 14, 252, 56], ⟨areaIndex (0, 4, 6), false, ((mkRat (320613) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 8, false⟩, [56, 249, 14, 252, 236, 58], ⟨areaIndex (0, 6, 8), false, ((mkRat (517377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 0, 3, true⟩, [258, 49, 17, 233, 255, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (326771) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 0, 7, true⟩, [258, 49, 17, 233, 253, 58], ⟨areaIndex (0, 7, 9), false, ((mkRat (144089) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 0, 8, false⟩, [258, 49, 17, 233, 258], ⟨areaIndex (0, 8, 9), false, ((mkRat (14937) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 3, 4, false⟩, [258, 49, 17, 233, 9, 248, 65], ⟨areaIndex (3, 4, 9), false, ((mkRat (210127) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 3, 8, false⟩, [258, 49, 17, 233, 239, 231], ⟨areaIndex (3, 8, 9), true, ((mkRat (38573) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 4, 8, true⟩, [258, 49, 17, 233, 236, 246], ⟨areaIndex (4, 8, 9), true, ((mkRat (77789) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 8), 9, 7, 8, false⟩, [258, 49, 17, 233, 245, 250], ⟨areaIndex (7, 8, 9), true, ((mkRat (182993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 6, 3, 8, true⟩, [58, 250, 244, 14, 55, 40], ⟨areaIndex (3, 6, 8), false, ((mkRat (28119) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 6, 4, 7, false⟩, [58, 250, 244, 14, 56, 247], ⟨areaIndex (4, 6, 7), false, ((mkRat (74091) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 8), 6, 7, 8, true⟩, [58, 250, 244, 14, 58], ⟨areaIndex (6, 7, 8), false, ((mkRat (1869) 6250))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 0, 8, false⟩, [260, 251, 233, 14, 58, 261], ⟨areaIndex (0, 6, 8), false, ((mkRat (253253) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 4, 9, true⟩, [260, 251, 233, 14, 237, 46], ⟨areaIndex (4, 6, 9), true, ((mkRat (81749) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 3, false⟩, [66, 265, 264, 46, 9, 235, 239], ⟨areaIndex (0, 3, 9), true, ((mkRat (36177) 62500))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 0, 4, false⟩, [66, 265, 264, 46, 56, 242], ⟨areaIndex (0, 4, 9), false, ((mkRat (285001) 500000))⟩⟩,
    ⟨.barycentric ⟨(4, 7, 8), 9, 3, 6, true⟩, [66, 265, 264, 46, 248, 38, 231], ⟨areaIndex (3, 6, 9), true, ((mkRat (26153) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 8) 9), [263, 271, 17], ⟨areaIndex (0, 3, 8), true, ((mkRat (864697) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 6), [259, 273, 233], ⟨areaIndex (0, 3, 6), false, ((mkRat (24777) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 7) 6), [249, 252, 14], ⟨areaIndex (0, 4, 7), true, ((mkRat (884949) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 6, 8) 9), [269, 17, 49], ⟨areaIndex (0, 6, 9), false, ((mkRat (160253) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 8) 6), [14, 244, 250], ⟨areaIndex (0, 7, 8), true, ((mkRat (398409) 500000))⟩⟩,
    ⟨.relation (.fan (0, 7, 9) 6), [14, 233, 251], ⟨areaIndex (0, 7, 9), true, ((mkRat (52543) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [223, 263, 264], ⟨areaIndex (3, 4, 8), true, ((mkRat (512761) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 8) 9), [264, 270, 49], ⟨areaIndex (4, 6, 8), true, ((mkRat (103019) 250000))⟩⟩,
    ⟨.relation (.fan (4, 7, 8) 9), [46, 264, 265], ⟨areaIndex (4, 7, 8), true, ((mkRat (431571) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 8⟩), [9, 244, 256, 236, 55], ⟨areaIndex (0, 4, 6), true, ((mkRat (557479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 6⟩), [221, 256, 21, 9, 50], ⟨areaIndex (3, 4, 6), true, ((mkRat (67969) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 4, 6, 7, 8⟩), [280, 38, 284, 40, 266], ⟨areaIndex (3, 4, 7), true, ((mkRat (53637) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [223, 1, 254, 9, 272], ⟨areaIndex (1, 3, 4), true, ((mkRat (493) 2500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [285, 237, 46, 9, 56], ⟨areaIndex (3, 4, 9), true, ((mkRat (93783) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 7, 9⟩), [262, 56, 46, 9, 237], ⟨areaIndex (3, 4, 7), false, ((mkRat (132353) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 1, 3, 7, 9⟩), [285, 254, 46, 286, 262], ⟨areaIndex (1, 4, 7), true, ((mkRat (47931) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 7⟩), [284, 14, 38, 283, 267], ⟨areaIndex (0, 3, 6), true, ((mkRat (54399) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 4, 8⟩), [284, 244, 281, 290, 257], ⟨areaIndex (3, 6, 8), true, ((mkRat (237567) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 7, 8⟩), [275, 268, 38, 244, 291], ⟨areaIndex (0, 6, 7), false, ((mkRat (65707) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨6, 0, 3, 8, 9⟩), [273, 244, 290, 49, 266], ⟨areaIndex (0, 6, 9), true, ((mkRat (143177) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [288, 58, 282, 235, 276], ⟨areaIndex (3, 7, 8), false, ((mkRat (35341) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [38, 278, 294, 292, 268], ⟨areaIndex (0, 3, 7), true, ((mkRat (170153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 3, 4, 6⟩), [287, 293, 273, 237, 259], ⟨areaIndex (4, 6, 9), true, ((mkRat (21181) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 4, 6, 8⟩), [296, 17, 237, 49, 277], ⟨areaIndex (4, 8, 9), true, ((mkRat (175719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 0, 6, 7, 8⟩), [279, 49, 17, 251, 277], ⟨areaIndex (7, 8, 9), true, ((mkRat (9907) 50000))⟩⟩,
    ⟨.relation (.six 0 3 4 7 8 9), [298, 9, 297, 295, 46, 274, 259], ⟨areaIndex (4, 7, 8), true, ((mkRat (9133) 20000))⟩⟩,
    ⟨.relation (.six 3 6 0 1 4 7), [1, 38, 289, 290, 276, 21, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (73499) 500000))⟩⟩,
    ⟨.relation (.six 3 6 0 4 7 8), [299, 290, 278, 300, 236, 38, 56], ⟨areaIndex (3, 6, 8), true, ((mkRat (270023) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 6, 8)), [301, 55, 244], ⟨areaIndex (0, 3, 6), false, ((mkRat (53617) 250000))⟩⟩]⟩, .interval 290 302⟩

def ppmp_node_rmppmmmpEndInput : Box := [((mkRat (52317) 125000), (mkRat (902509) 1000000)), ((mkRat (204293) 500000), (mkRat (85049) 100000)), ((mkRat (27327) 250000), (mkRat (56893) 250000)), ((mkRat (6439) 62500), (mkRat (111061) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (182683) 1000000), (mkRat (203299) 250000)), ((mkRat (36703) 250000), (mkRat (343109) 500000)), ((mkRat (105097) 125000), 1), ((mkRat (73681) 250000), (mkRat (151789) 250000)), ((mkRat (498613) 1000000), (mkRat (813229) 1000000)), ((mkRat (105097) 125000), 1), ((mkRat (19651) 50000), (mkRat (203299) 250000)), ((mkRat (451819) 1000000), (mkRat (217263) 250000))]

def ppmp_node_rmppmmmpEndFacts0 : List SFact := (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp))))))))

def ppmp_node_rmppmmmpEndSignData1 : List SignStep := (ppmp_node_rmppmmmpEnd.signs.drop 0).take 8
def ppmp_node_rmppmmmpEndFacts1 : List SFact := ppmp_node_rmppmmmpEndSignData1.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmmpEndFacts0
theorem ppmp_node_rmppmmmpEndSigns1_checked :
    replaySigns .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts0 ppmp_node_rmppmmmpEndSignData1 = some ppmp_node_rmppmmmpEndFacts1 := by
  decide +kernel

def ppmp_node_rmppmmmpEndSignData2 : List SignStep := (ppmp_node_rmppmmmpEnd.signs.drop 8).take 8
def ppmp_node_rmppmmmpEndFacts2 : List SFact := ppmp_node_rmppmmmpEndSignData2.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmmpEndFacts1
theorem ppmp_node_rmppmmmpEndSigns2_checked :
    replaySigns .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts1 ppmp_node_rmppmmmpEndSignData2 = some ppmp_node_rmppmmmpEndFacts2 := by
  decide +kernel

def ppmp_node_rmppmmmpEndSignData3 : List SignStep := (ppmp_node_rmppmmmpEnd.signs.drop 16).take 7
def ppmp_node_rmppmmmpEndFacts3 : List SFact := ppmp_node_rmppmmmpEndSignData3.reverse.flatMap SignStep.facts ++ ppmp_node_rmppmmmpEndFacts2
theorem ppmp_node_rmppmmmpEndSigns3_checked :
    replaySigns .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts2 ppmp_node_rmppmmmpEndSignData3 = some ppmp_node_rmppmmmpEndFacts3 := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndSigns_checked :
    replaySigns .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts0 ppmp_node_rmppmmmpEnd.signs = some ppmp_node_rmppmmmpEndFacts3 := by
  let chunks := ppmp_node_rmppmmmpEndSignData1 ++ (ppmp_node_rmppmmmpEndSignData2 ++ (ppmp_node_rmppmmmpEndSignData3))
  have hSteps : chunks = ppmp_node_rmppmmmpEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts0 steps = some ppmp_node_rmppmmmpEndFacts3)
    hSteps (replaySigns_compose ppmp_node_rmppmmmpEndSigns1_checked (replaySigns_compose ppmp_node_rmppmmmpEndSigns2_checked (ppmp_node_rmppmmmpEndSigns3_checked)))

theorem ppmp_node_rmppmmmpEndSeeds0_checked :
    (listSlice ppmp_node_rmppmmmpEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndSeeds1_checked :
    (listSlice ppmp_node_rmppmmmpEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndSeeds2_checked :
    (listSlice ppmp_node_rmppmmmpEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndSeeds3_checked :
    (listSlice ppmp_node_rmppmmmpEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndSeeds4_checked :
    (listSlice ppmp_node_rmppmmmpEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndSeeds5_checked :
    (listSlice ppmp_node_rmppmmmpEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndSeeds6_checked :
    (listSlice ppmp_node_rmppmmmpEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndSeeds7_checked :
    (listSlice ppmp_node_rmppmmmpEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndSeeds8_checked :
    (listSlice ppmp_node_rmppmmmpEnd.area.seeds (64,3)).all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 v kind) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndSeeds_checked : ppmp_node_rmppmmmpEnd.area.seeds.all (fun (kind,v) => seedCheck .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmmmpEndSeeds0_checked, ppmp_node_rmppmmmpEndSeeds1_checked, ppmp_node_rmppmmmpEndSeeds2_checked, ppmp_node_rmppmmmpEndSeeds3_checked, ppmp_node_rmppmmmpEndSeeds4_checked, ppmp_node_rmppmmmpEndSeeds5_checked, ppmp_node_rmppmmmpEndSeeds6_checked, ppmp_node_rmppmmmpEndSeeds7_checked, ppmp_node_rmppmmmpEndSeeds8_checked]

def ppmp_node_rmppmmmpEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (52317) 125000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (5498359749) 15625000000))⟩,
    ⟨18, true, ((mkRat (26085936321) 125000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (204293) 500000))⟩,
    ⟨26, true, ((mkRat (93) 1000))⟩,
    ⟨27, true, ((mkRat (15052512533) 125000000000))⟩,
    ⟨29, true, ((mkRat (92303458967) 500000000000))⟩,
    ⟨34, true, ((mkRat (118681406527) 125000000000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (93) 1000))⟩,
    ⟨48, true, ((mkRat (276491) 1000000))⟩,
    ⟨49, true, ((mkRat (24998053957) 125000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (279) 1000))⟩,
    ⟨78, true, ((mkRat (347) 500))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨124, true, ((mkRat (66406772471) 500000000000))⟩,
    ⟨128, true, ((mkRat (47651105401) 125000000000))⟩,
    ⟨134, true, ((mkRat (10439106843) 62500000000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨168, true, ((mkRat (279) 1000))⟩,
    ⟨189, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨238, true, ((mkRat (279) 1000))⟩,
    ⟨239, true, ((mkRat (279) 1000))⟩,
    ⟨248, true, ((mkRat (279) 1000))⟩,
    ⟨267, true, ((mkRat (93) 1000))⟩,
    ⟨268, true, ((mkRat (93) 1000))⟩,
    ⟨269, true, ((mkRat (93) 1000))⟩,
    ⟨279, true, ((mkRat (279) 1000))⟩,
    ⟨289, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨467, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨478, true, ((mkRat (279) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (902509) 1000000))⟩,
    ⟨17, false, ((mkRat (902509) 1000000))⟩,
    ⟨23, false, ((mkRat (4838692757) 25000000000))⟩,
    ⟨28, false, ((mkRat (85049) 100000))⟩,
    ⟨34, false, ((mkRat (15449041447) 15625000000))⟩,
    ⟨38, false, ((mkRat (236374402549) 250000000000))⟩,
    ⟨47, false, ((mkRat (15150568041) 15625000000))⟩,
    ⟨48, false, ((mkRat (11353263959) 15625000000))⟩,
    ⟨78, false, ((mkRat (213261695547) 250000000000))⟩,
    ⟨178, false, ((mkRat (170537877237) 250000000000))⟩,
    ⟨234, false, ((mkRat (82618919433) 125000000000))⟩,
    ⟨238, false, ((mkRat (145393332171) 250000000000))⟩,
    ⟨247, false, ((mkRat (97117225209) 125000000000))⟩,
    ⟨248, false, ((mkRat (142041) 200000))⟩,
    ⟨278, false, ((mkRat (141220220613) 250000000000))⟩,
    ⟨348, false, ((mkRat (31628695593) 50000000000))⟩,
    ⟨478, false, ((mkRat (25044527079) 50000000000))⟩,
    ⟨28, true, ((mkRat (185303) 500000))⟩,
    ⟨39, false, ((mkRat (379749) 500000))⟩,
    ⟨46, false, ((mkRat (783637) 1000000))⟩,
    ⟨68, false, ((mkRat (667047) 1000000))⟩,
    ⟨16, true, ((mkRat (144029) 1000000))⟩,
    ⟨46, true, ((mkRat (164269) 1000000))⟩,
    ⟨36, true, ((mkRat (106819) 1000000))⟩,
    ⟨46, true, ((mkRat (311403) 1000000))⟩,
    ⟨38, true, ((mkRat (706071) 1000000))⟩,
    ⟨47, true, ((mkRat (724097) 1000000))⟩,
    ⟨36, true, ((mkRat (107393) 1000000))⟩,
    ⟨346, true, ((mkRat (7357) 62500))⟩,
    ⟨37, true, ((mkRat (146679) 1000000))⟩,
    ⟨234, true, ((mkRat (180083) 500000))⟩,
    ⟨347, true, ((mkRat (136671) 1000000))⟩,
    ⟨147, true, ((mkRat (32097) 250000))⟩,
    ⟨467, true, ((mkRat (517) 4000))⟩,
    ⟨348, true, ((mkRat (312163) 1000000))⟩,
    ⟨678, true, ((mkRat (119267) 1000000))⟩,
    ⟨789, true, ((mkRat (56693) 500000))⟩,
    ⟨246, true, ((mkRat (152521) 1000000))⟩,
    ⟨126, true, ((mkRat (29827) 250000))⟩,
    ⟨368, true, ((mkRat (31279) 200000))⟩,
    ⟨349, true, ((mkRat (122019) 1000000))⟩,
    ⟨167, true, ((mkRat (125711) 1000000))⟩,
    ⟨36, true, ((mkRat (60407) 500000))⟩,
    ⟨247, true, ((mkRat (392613) 1000000))⟩,
    ⟨16, true, ((mkRat (205383) 1000000))⟩,
    ⟨36, true, ((mkRat (131097) 1000000))⟩,
    ⟨467, true, ((mkRat (160313) 1000000))⟩,
    ⟨29, true, ((mkRat (69037) 250000))⟩,
    ⟨69, true, ((mkRat (216009) 1000000))⟩,
    ⟨169, true, ((mkRat (26351) 250000))⟩,
    ⟨679, true, ((mkRat (1624) 15625))⟩,
    ⟨179, true, ((mkRat (107657) 1000000))⟩,
    ⟨389, true, ((mkRat (71103) 500000))⟩,
    ⟨789, true, ((mkRat (28999) 250000))⟩,
    ⟨17, true, ((mkRat (212047) 500000))⟩,
    ⟨28, true, ((mkRat (115537) 250000))⟩,
    ⟨48, true, ((mkRat (79029) 250000))⟩,
    ⟨49, true, ((mkRat (77993) 250000))⟩,
    ⟨39, true, ((mkRat (220053) 500000))⟩,
    ⟨79, true, ((mkRat (82589) 200000))⟩,
    ⟨68, true, ((mkRat (402009) 1000000))⟩,
    ⟨127, true, ((mkRat (338019) 1000000))⟩,
    ⟨168, true, ((mkRat (72851) 250000))⟩,
    ⟨478, true, ((mkRat (75499) 250000))⟩,
    ⟨346, true, ((mkRat (122099) 1000000))⟩,
    ⟨467, true, ((mkRat (95829) 500000))⟩,
    ⟨469, true, ((mkRat (247) 2000))⟩,
    ⟨379, true, ((mkRat (98869) 1000000))⟩,
    ⟨678, true, ((mkRat (12183) 62500))⟩,
    ⟨679, true, ((mkRat (67179) 500000))⟩,
    ⟨36, false, ((mkRat (193547) 500000))⟩,
    ⟨46, true, ((mkRat (2797) 6250))⟩,
    ⟨146, true, ((mkRat (62237) 500000))⟩,
    ⟨149, true, ((mkRat (100281) 1000000))⟩,
    ⟨239, false, ((mkRat (466009) 1000000))⟩,
    ⟨36, true, ((mkRat (158761) 1000000))⟩,
    ⟨46, false, ((mkRat (684979) 1000000))⟩,
    ⟨68, false, ((mkRat (572297) 1000000))⟩,
    ⟨39, false, ((mkRat (70111) 100000))⟩,
    ⟨379, true, ((mkRat (101723) 1000000))⟩,
    ⟨489, true, ((mkRat (24177) 250000))⟩,
    ⟨789, true, ((mkRat (144453) 1000000))⟩,
    ⟨16, true, ((mkRat (22261) 100000))⟩,
    ⟨68, false, ((mkRat (565119) 1000000))⟩,
    ⟨368, false, ((mkRat (176507) 500000))⟩,
    ⟨468, false, ((mkRat (541021) 1000000))⟩,
    ⟨79, false, ((mkRat (307797) 500000))⟩,
    ⟨236, true, ((mkRat (121099) 1000000))⟩,
    ⟨369, true, ((mkRat (25751) 250000))⟩,
    ⟨46, true, ((mkRat (230273) 500000))⟩,
    ⟨49, false, ((mkRat (297133) 500000))⟩,
    ⟨39, true, ((mkRat (241027) 500000))⟩,
    ⟨129, true, ((mkRat (27319) 125000))⟩,
    ⟨169, true, ((mkRat (77853) 500000))⟩,
    ⟨369, true, ((mkRat (56581) 500000))⟩,
    ⟨13, true, ((mkRat (474371) 1000000))⟩,
    ⟨38, true, ((mkRat (35863) 50000))⟩,
    ⟨69, false, ((mkRat (379119) 1000000))⟩,
    ⟨128, true, ((mkRat (50569) 125000))⟩,
    ⟨168, true, ((mkRat (170853) 500000))⟩,
    ⟨238, true, ((mkRat (185247) 500000))⟩,
    ⟨239, true, ((mkRat (327261) 1000000))⟩,
    ⟨478, true, ((mkRat (334161) 1000000))⟩,
    ⟨18, true, ((mkRat (219129) 1000000))⟩,
    ⟨36, true, ((mkRat (160731) 1000000))⟩,
    ⟨47, true, ((mkRat (372971) 500000))⟩,
    ⟨346, true, ((mkRat (127583) 1000000))⟩,
    ⟨37, true, ((mkRat (19103) 125000))⟩,
    ⟨347, true, ((mkRat (164351) 1000000))⟩,
    ⟨134, true, ((mkRat (179313) 1000000))⟩,
    ⟨147, true, ((mkRat (14043) 100000))⟩,
    ⟨349, true, ((mkRat (71971) 500000))⟩,
    ⟨16, true, ((mkRat (261489) 1000000))⟩,
    ⟨789, true, ((mkRat (9143) 62500))⟩,
    ⟨489, true, ((mkRat (106823) 1000000))⟩,
    ⟨467, true, ((mkRat (194619) 1000000))⟩,
    ⟨167, true, ((mkRat (149213) 1000000))⟩,
    ⟨16, true, ((mkRat (130783) 500000))⟩,
    ⟨36, true, ((mkRat (162243) 1000000))⟩,
    ⟨69, true, ((mkRat (12491) 50000))⟩,
    ⟨348, true, ((mkRat (83367) 200000))⟩,
    ⟨368, true, ((mkRat (177547) 1000000))⟩,
    ⟨389, true, ((mkRat (171531) 1000000))⟩,
    ⟨48, true, ((mkRat (105197) 250000))⟩,
    ⟨49, true, ((mkRat (392283) 1000000))⟩,
    ⟨39, true, ((mkRat (21009) 40000))⟩,
    ⟨39, false, ((mkRat (680967) 1000000))⟩,
    ⟨47, true, ((mkRat (149633) 200000))⟩,
    ⟨79, true, ((mkRat (238589) 500000))⟩,
    ⟨68, true, ((mkRat (21791) 50000))⟩,
    ⟨78, true, ((mkRat (358233) 500000))⟩,
    ⟨468, true, ((mkRat (323323) 1000000))⟩,
    ⟨478, true, ((mkRat (346111) 1000000))⟩,
    ⟨346, true, ((mkRat (16259) 125000))⟩,
    ⟨467, true, ((mkRat (209987) 1000000))⟩,
    ⟨469, true, ((mkRat (143231) 1000000))⟩,
    ⟨678, true, ((mkRat (27069) 125000))⟩,
    ⟨679, true, ((mkRat (147603) 1000000))⟩,
    ⟨46, true, ((mkRat (509847) 1000000))⟩,
    ⟨146, true, ((mkRat (26557) 200000))⟩,
    ⟨79, false, ((mkRat (11987) 20000))⟩,
    ⟨149, true, ((mkRat (101489) 1000000))⟩,
    ⟨239, false, ((mkRat (18159) 40000))⟩,
    ⟨36, false, ((mkRat (63597) 200000))⟩,
    ⟨46, false, ((mkRat (13333) 20000))⟩,
    ⟨68, false, ((mkRat (546133) 1000000))⟩,
    ⟨39, false, ((mkRat (677633) 1000000))⟩,
    ⟨89, false, ((mkRat (203313) 1000000))⟩,
    ⟨189, true, ((mkRat (95503) 1000000))⟩,
    ⟨489, true, ((mkRat (126713) 1000000))⟩,
    ⟨789, true, ((mkRat (158881) 1000000))⟩,
    ⟨368, false, ((mkRat (311853) 1000000))⟩,
    ⟨467, false, ((mkRat (330807) 1000000))⟩,
    ⟨468, false, ((mkRat (21283) 40000))⟩,
    ⟨68, false, ((mkRat (135537) 250000))⟩,
    ⟨236, true, ((mkRat (129349) 1000000))⟩,
    ⟨46, true, ((mkRat (255243) 500000))⟩,
    ⟨49, false, ((mkRat (36583) 62500))⟩,
    ⟨379, true, ((mkRat (105471) 1000000))⟩,
    ⟨169, true, ((mkRat (175731) 1000000))⟩,
    ⟨69, false, ((mkRat (89037) 250000))⟩,
    ⟨78, true, ((mkRat (186343) 250000))⟩,
    ⟨79, true, ((mkRat (490423) 1000000))⟩,
    ⟨168, true, ((mkRat (182117) 500000))⟩,
    ⟨478, true, ((mkRat (189297) 500000))⟩,
    ⟨36, true, ((mkRat (171521) 1000000))⟩,
    ⟨46, true, ((mkRat (64247) 125000))⟩,
    ⟨47, true, ((mkRat (408251) 500000))⟩,
    ⟨346, true, ((mkRat (26383) 200000))⟩,
    ⟨37, true, ((mkRat (78359) 500000))⟩,
    ⟨347, true, ((mkRat (45267) 250000))⟩,
    ⟨134, true, ((mkRat (187493) 1000000))⟩,
    ⟨147, true, ((mkRat (39087) 250000))⟩,
    ⟨349, true, ((mkRat (82159) 500000))⟩,
    ⟨16, true, ((mkRat (330299) 1000000))⟩,
    ⟨36, true, ((mkRat (181579) 1000000))⟩,
    ⟨489, true, ((mkRat (139837) 1000000))⟩,
    ⟨789, true, ((mkRat (83303) 500000))⟩,
    ⟨467, true, ((mkRat (57211) 250000))⟩,
    ⟨469, true, ((mkRat (145271) 1000000))⟩,
    ⟨348, true, ((mkRat (483451) 1000000))⟩,
    ⟨368, true, ((mkRat (10633) 50000))⟩,
    ⟨369, true, ((mkRat (761) 6250))⟩,
    ⟨69, true, ((mkRat (275007) 1000000))⟩,
    ⟨389, true, ((mkRat (94471) 500000))⟩,
    ⟨37, true, ((mkRat (80441) 500000))⟩,
    ⟨48, true, ((mkRat (121851) 250000))⟩,
    ⟨49, true, ((mkRat (54517) 125000))⟩,
    ⟨39, true, ((mkRat (289173) 500000))⟩,
    ⟨38, true, ((mkRat (13442) 15625))⟩,
    ⟨39, false, ((mkRat (165889) 250000))⟩,
    ⟨47, true, ((mkRat (41791) 50000))⟩,
    ⟨48, false, ((mkRat (145031) 200000))⟩,
    ⟨79, true, ((mkRat (51561) 100000))⟩,
    ⟨68, true, ((mkRat (461007) 1000000))⟩,
    ⟨78, true, ((mkRat (48451) 62500))⟩,
    ⟨468, true, ((mkRat (94527) 250000))⟩,
    ⟨478, true, ((mkRat (399443) 1000000))⟩,
    ⟨346, true, ((mkRat (135559) 1000000))⟩,
    ⟨467, true, ((mkRat (235411) 1000000))⟩,
    ⟨678, true, ((mkRat (242811) 1000000))⟩,
    ⟨679, true, ((mkRat (157423) 1000000))⟩,
    ⟨46, true, ((mkRat (278269) 500000))⟩,
    ⟨67, false, ((mkRat (20851) 125000))⟩,
    ⟨149, true, ((mkRat (51147) 500000))⟩,
    ⟨36, false, ((mkRat (266789) 1000000))⟩,
    ⟨36, true, ((mkRat (45851) 250000))⟩,
    ⟨46, false, ((mkRat (320613) 500000))⟩,
    ⟨68, false, ((mkRat (517377) 1000000))⟩,
    ⟨39, false, ((mkRat (326771) 500000))⟩,
    ⟨79, false, ((mkRat (144089) 250000))⟩,
    ⟨89, false, ((mkRat (14937) 100000))⟩,
    ⟨349, false, ((mkRat (210127) 1000000))⟩,
    ⟨389, true, ((mkRat (38573) 200000))⟩,
    ⟨489, true, ((mkRat (77789) 500000))⟩,
    ⟨789, true, ((mkRat (182993) 1000000))⟩,
    ⟨368, false, ((mkRat (28119) 100000))⟩,
    ⟨467, false, ((mkRat (74091) 250000))⟩,
    ⟨678, false, ((mkRat (1869) 6250))⟩,
    ⟨68, false, ((mkRat (253253) 500000))⟩,
    ⟨469, true, ((mkRat (81749) 500000))⟩,
    ⟨39, true, ((mkRat (36177) 62500))⟩,
    ⟨49, false, ((mkRat (285001) 500000))⟩,
    ⟨369, true, ((mkRat (26153) 200000))⟩,
    ⟨38, true, ((mkRat (864697) 1000000))⟩,
    ⟨36, false, ((mkRat (24777) 100000))⟩,
    ⟨47, true, ((mkRat (884949) 1000000))⟩,
    ⟨69, false, ((mkRat (160253) 500000))⟩,
    ⟨78, true, ((mkRat (398409) 500000))⟩,
    ⟨79, true, ((mkRat (52543) 100000))⟩,
    ⟨348, true, ((mkRat (512761) 1000000))⟩,
    ⟨468, true, ((mkRat (103019) 250000))⟩,
    ⟨478, true, ((mkRat (431571) 1000000))⟩,
    ⟨46, true, ((mkRat (557479) 1000000))⟩,
    ⟨346, true, ((mkRat (67969) 500000))⟩,
    ⟨347, true, ((mkRat (53637) 250000))⟩,
    ⟨134, true, ((mkRat (493) 2500))⟩,
    ⟨349, true, ((mkRat (93783) 500000))⟩,
    ⟨347, false, ((mkRat (132353) 500000))⟩,
    ⟨147, true, ((mkRat (47931) 250000))⟩,
    ⟨36, true, ((mkRat (54399) 250000))⟩,
    ⟨368, true, ((mkRat (237567) 1000000))⟩,
    ⟨67, false, ((mkRat (65707) 500000))⟩,
    ⟨69, true, ((mkRat (143177) 500000))⟩,
    ⟨378, false, ((mkRat (35341) 200000))⟩,
    ⟨37, true, ((mkRat (170153) 1000000))⟩,
    ⟨469, true, ((mkRat (21181) 125000))⟩,
    ⟨489, true, ((mkRat (175719) 1000000))⟩,
    ⟨789, true, ((mkRat (9907) 50000))⟩,
    ⟨478, true, ((mkRat (9133) 20000))⟩,
    ⟨346, true, ((mkRat (73499) 500000))⟩,
    ⟨368, true, ((mkRat (270023) 1000000))⟩,
    ⟨36, false, ((mkRat (53617) 250000))⟩]
theorem ppmp_node_rmppmmmpEndRecords_eq : ppmp_node_rmppmmmpEndRecords = ppmp_node_rmppmmmpEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem ppmp_node_rmppmmmpEndArea0_checked :
    ppmp_node_rmppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 ppmp_node_rmppmmmpEndRecords (0,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndArea1_checked :
    ppmp_node_rmppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 ppmp_node_rmppmmmpEndRecords (12,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndArea2_checked :
    ppmp_node_rmppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 ppmp_node_rmppmmmpEndRecords (24,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndArea3_checked :
    ppmp_node_rmppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 ppmp_node_rmppmmmpEndRecords (36,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndArea4_checked :
    ppmp_node_rmppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 ppmp_node_rmppmmmpEndRecords (48,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndArea5_checked :
    ppmp_node_rmppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 ppmp_node_rmppmmmpEndRecords (60,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndArea6_checked :
    ppmp_node_rmppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 ppmp_node_rmppmmmpEndRecords (72,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndArea7_checked :
    ppmp_node_rmppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 ppmp_node_rmppmmmpEndRecords (84,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndArea8_checked :
    ppmp_node_rmppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 ppmp_node_rmppmmmpEndRecords (96,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndArea9_checked :
    ppmp_node_rmppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 ppmp_node_rmppmmmpEndRecords (108,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndArea10_checked :
    ppmp_node_rmppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 ppmp_node_rmppmmmpEndRecords (120,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndArea11_checked :
    ppmp_node_rmppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 ppmp_node_rmppmmmpEndRecords (132,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndArea12_checked :
    ppmp_node_rmppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 ppmp_node_rmppmmmpEndRecords (144,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndArea13_checked :
    ppmp_node_rmppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 ppmp_node_rmppmmmpEndRecords (156,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndArea14_checked :
    ppmp_node_rmppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 ppmp_node_rmppmmmpEndRecords (168,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndArea15_checked :
    ppmp_node_rmppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 ppmp_node_rmppmmmpEndRecords (180,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndArea16_checked :
    ppmp_node_rmppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 ppmp_node_rmppmmmpEndRecords (192,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndArea17_checked :
    ppmp_node_rmppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 ppmp_node_rmppmmmpEndRecords (204,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndArea18_checked :
    ppmp_node_rmppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 ppmp_node_rmppmmmpEndRecords (216,12) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndArea19_checked :
    ppmp_node_rmppmmmpEnd.area.checkSlice .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 ppmp_node_rmppmmmpEndRecords (228,8) = true := by
  decide +kernel

theorem ppmp_node_rmppmmmpEndArea_checked :
    ppmp_node_rmppmmmpEnd.area.check .ppmp ppmp_node_rmppmmmpEndInput ppmp_node_rmppmmmpEndFacts3 = true := by
  apply AreaStage.check_of_slices ppmp_node_rmppmmmpEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 8)] ppmp_node_rmppmmmpEndRecords_eq (by decide +kernel) ppmp_node_rmppmmmpEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, ppmp_node_rmppmmmpEndArea0_checked, ppmp_node_rmppmmmpEndArea1_checked, ppmp_node_rmppmmmpEndArea2_checked, ppmp_node_rmppmmmpEndArea3_checked, ppmp_node_rmppmmmpEndArea4_checked, ppmp_node_rmppmmmpEndArea5_checked, ppmp_node_rmppmmmpEndArea6_checked, ppmp_node_rmppmmmpEndArea7_checked, ppmp_node_rmppmmmpEndArea8_checked, ppmp_node_rmppmmmpEndArea9_checked, ppmp_node_rmppmmmpEndArea10_checked, ppmp_node_rmppmmmpEndArea11_checked, ppmp_node_rmppmmmpEndArea12_checked, ppmp_node_rmppmmmpEndArea13_checked, ppmp_node_rmppmmmpEndArea14_checked, ppmp_node_rmppmmmpEndArea15_checked, ppmp_node_rmppmmmpEndArea16_checked, ppmp_node_rmppmmmpEndArea17_checked, ppmp_node_rmppmmmpEndArea18_checked, ppmp_node_rmppmmmpEndArea19_checked]

theorem ppmp_node_rmppmmmpEnd_checked : ppmp_node_rmppmmmpEnd.check .ppmp ppmp_node_rmppmmmpEndInput (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))) = true := by
  apply AreaLeaf.check_of_parts ppmp_node_rmppmmmpEndSigns_checked ppmp_node_rmppmmmpEndArea_checked
  rw [← ppmp_node_rmppmmmpEndRecords_eq]
  decide +kernel

def ppmp_node_rmppmmmp : Branch :=
  .area ppmp_node_rmppmmmpEnd

theorem ppmp_node_rmppmmmp_checked : ppmp_node_rmppmmmp.check .ppmp [((mkRat (52317) 125000), (mkRat (902509) 1000000)), ((mkRat (204293) 500000), (mkRat (85049) 100000)), ((mkRat (27327) 250000), (mkRat (56893) 250000)), ((mkRat (6439) 62500), (mkRat (111061) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (182683) 1000000), (mkRat (203299) 250000)), ((mkRat (36703) 250000), (mkRat (343109) 500000)), ((mkRat (105097) 125000), 1), ((mkRat (73681) 250000), (mkRat (151789) 250000)), ((mkRat (498613) 1000000), (mkRat (813229) 1000000)), ((mkRat (105097) 125000), 1), ((mkRat (19651) 50000), (mkRat (203299) 250000)), ((mkRat (451819) 1000000), (mkRat (217263) 250000))] (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))) = true := by
  change ppmp_node_rmppmmmpEnd.check .ppmp ppmp_node_rmppmmmpEndInput (Bracket.fact (2, 6, 8) true :: (Bracket.fact (2, 4, 6) false :: (Bracket.fact (1, 3, 6) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) true :: (Bracket.fact (0, 6, 7) false :: (initial .ppmp)))))))) = true
  rw [ppmp_node_rmppmmmpEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
