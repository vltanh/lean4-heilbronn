module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmpppmmmmppp of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpppmmmmpppStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-125516106353) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-26827039183) 125000000000)),
    .box (0, 4, 5) false ((mkRat (-594824967) 12500000000)),
    .box (0, 4, 6) false ((mkRat (3589229123) 50000000000)),
    .box (0, 4, 9) false ((mkRat (-50741973377) 250000000000)),
    .box (1, 2, 9) true ((mkRat (8565891) 390625000)),
    .box (1, 5, 7) true ((mkRat (-37115001069) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-10314333683) 100000000000)),
    .box (1, 7, 9) false ((mkRat (17003572079) 200000000000)),
    .box (1, 8, 9) false ((mkRat (-218373089) 125000000000)),
    .box (2, 5, 7) false ((mkRat (715467103) 12500000000)),
    .box (2, 5, 9) false ((mkRat (22842994851) 250000000000)),
    .box (2, 6, 7) false ((mkRat (-396269119) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-1863833083) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-9442768237) 62500000000)),
    .box (3, 6, 8) false ((mkRat (-819987253) 100000000000)),
    .box (4, 5, 7) true ((mkRat (-39428585651) 250000000000)),
    .box (4, 6, 7) true ((mkRat (-35862162531) 1000000000000)),
    .support ⟨(0, 2, 6), [], 8, ((2, 6, 8), false)⟩ 7 8 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 5, 9), [], 4, ((4, 5, 9), true)⟩ 8 4 true,
    .support ⟨(2, 5, 9), [], 1, ((1, 5, 9), true)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(4, 5, 9), [], 3, ((3, 5, 9), false)⟩ 2 3 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (85480826899) 125000000000)),
    .plucker ⟨6, 0, 1, 2, 9⟩ ((2, 6, 9), false),
    .plucker ⟨6, 0, 7, 8, 9⟩ ((6, 8, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (62459) 125000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 6) false, ((mkRat (151338157) 1250000000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (115813855629) 125000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 8) true, ((mkRat (377214745741) 500000000000))),
    (.floor (0, 4, 7) false, ((mkRat (55706638629) 125000000000))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 8, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (368497243) 2500000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (124077321) 156250000))),
    (.cap (0, 1, 3) false .box, ((mkRat (11139) 12500))),
    (.cap (0, 1, 7) false .box, ((mkRat (11139) 12500))),
    (.cap (0, 1, 8) false .box, ((mkRat (9803645541) 12500000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (2394851583) 3125000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (4901839479) 6250000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989109616551) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (199337446113) 250000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (14702797191) 15625000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (784294332677) 1000000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (155153) 200000))),
    (.cap (1, 3, 8) true .box, ((mkRat (169650448497) 200000000000))),
    (.cap (1, 3, 9) true .box, ((mkRat (28594357811) 50000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (337837155379) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (138961698379) 200000000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (675195803507) 1000000000000))),
    (.cap (3, 6, 7) false .box, ((mkRat (1175594281) 2000000000)))], #[⟨.relation (.fan (0, 1, 9) 6), [27, 2, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (30707) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [52, 37, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (12227) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [5, 62, 0, 12, 63], ⟨areaIndex (0, 1, 5), true, ((mkRat (122723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [4, 12, 5, 10, 63], ⟨areaIndex (0, 4, 5), true, ((mkRat (36677) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [6, 12, 5, 15, 63], ⟨areaIndex (0, 5, 7), true, ((mkRat (2993) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [7, 12, 5, 16, 63], ⟨areaIndex (0, 5, 8), true, ((mkRat (8057) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [20, 62, 27, 0, 57], ⟨areaIndex (0, 1, 6), true, ((mkRat (131191) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [19, 28, 21, 24, 56], ⟨areaIndex (1, 4, 7), true, ((mkRat (26669) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 9⟩), [37, 0, 23, 6, 55], ⟨areaIndex (0, 3, 9), true, ((mkRat (61899) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [36, 23, 38, 21, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (26669) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [32, 65, 39, 4, 58], ⟨areaIndex (0, 4, 6), true, ((mkRat (76383) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [36, 8, 40, 6, 59], ⟨areaIndex (0, 7, 8), true, ((mkRat (76271) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [36, 69, 40, 21, 59], ⟨areaIndex (1, 7, 8), true, ((mkRat (10717) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 5, 9⟩), [38, 67, 7, 41, 60], ⟨areaIndex (0, 8, 9), true, ((mkRat (121669) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 7 8), [36, 64, 74, 5, 22, 66, 55], ⟨areaIndex (0, 5, 8), true, ((mkRat (134661) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 75, 27, 7, 23, 13, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (136969) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [31, 13, 39, 7, 32, 76, 54], ⟨areaIndex (3, 5, 6), true, ((mkRat (138509) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [42, 0, 73, 20, 13, 21, 56], ⟨areaIndex (0, 6, 7), true, ((mkRat (29519) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [79, 23, 43, 0, 15, 20, 55], ⟨areaIndex (0, 6, 9), true, ((mkRat (31033) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [73, 23, 44, 0, 15, 22, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (4949) 25000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 7 9), [6, 27, 71, 68, 15, 20, 63], ⟨areaIndex (1, 6, 7), true, ((mkRat (35653) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [7, 27, 38, 68, 81, 20, 63], ⟨areaIndex (1, 6, 8), true, ((mkRat (41209) 250000))⟩⟩,
    ⟨.relation (.six 3 7 0 1 6 8), [68, 36, 83, 6, 13, 21, 61], ⟨areaIndex (0, 1, 8), true, ((mkRat (162589) 500000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [71, 9, 15, 33, 70, 40, 52], ⟨areaIndex (4, 8, 9), true, ((mkRat (52983) 500000))⟩⟩,
    ⟨.relation (.six 4 8 1 3 6 7), [20, 40, 35, 24, 82, 33, 55], ⟨areaIndex (4, 6, 8), true, ((mkRat (19177) 200000))⟩⟩,
    ⟨.relation (.six 6 9 1 3 7 8), [36, 27, 74, 77, 22, 43, 55], ⟨areaIndex (6, 8, 9), true, ((mkRat (28317) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 44, 22, 15, 84, 71, 53], ⟨areaIndex (1, 7, 9), true, ((mkRat (77419) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 44, 33, 15, 9, 71, 53], ⟨areaIndex (4, 7, 9), true, ((mkRat (150773) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [83, 68, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (389027) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [27, 68, 80], ⟨areaIndex (0, 1, 9), true, ((mkRat (348323) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [34, 4, 63], ⟨areaIndex (0, 4, 9), true, ((mkRat (2551) 6250))⟩⟩,
    ⟨.relation (.affine (0, 3, 5, 6)), [78, 5, 11], ⟨areaIndex (0, 3, 6), true, ((mkRat (324509) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [71, 52, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (298837) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [86, 72, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (341651) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [55, 20, 82], ⟨areaIndex (3, 6, 7), false, ((mkRat (540153) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [77, 20, 27], ⟨areaIndex (1, 3, 9), true, ((mkRat (322969) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [71, 55, 88], ⟨areaIndex (1, 3, 9), false, ((mkRat (514251) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 78, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (324509) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [34, 38, 85], ⟨areaIndex (3, 4, 8), true, ((mkRat (145983) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [38, 77, 87], ⟨areaIndex (3, 6, 8), true, ((mkRat (343237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [45, 18, 3, 64, 70, 97, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (145287) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 5, 9, false⟩, [48, 83, 13, 68, 12, 26, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (23011) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 7, 9, true⟩, [48, 83, 13, 68, 15, 88, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (25083) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [49, 27, 80, 68, 73, 74, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (2563) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [52, 71, 15, 70, 90, 22, 74], ⟨areaIndex (1, 8, 9), true, ((mkRat (53331) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [52, 71, 15, 70, 95, 100, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (149473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [52, 71, 15, 70, 13, 101, 105], ⟨areaIndex (6, 8, 9), true, ((mkRat (125881) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 1, true⟩, [94, 102, 12, 5, 0, 91], ⟨areaIndex (0, 1, 5), true, ((mkRat (2639) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [94, 102, 12, 5, 4, 92], ⟨areaIndex (0, 4, 5), true, ((mkRat (207679) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [94, 102, 12, 5, 51, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (333411) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [56, 38, 106, 97, 46, 48], ⟨areaIndex (0, 1, 9), false, ((mkRat (376373) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 3, 7, false⟩, [56, 38, 106, 97, 21, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (111497) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [98, 77, 27, 20, 21, 88], ⟨areaIndex (1, 6, 7), true, ((mkRat (38377) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 4, 8, true⟩, [98, 77, 27, 20, 24, 100, 107], ⟨areaIndex (4, 6, 8), true, ((mkRat (27839) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [111, 39, 78, 32, 0, 1, 109], ⟨areaIndex (0, 1, 6), true, ((mkRat (155149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [111, 39, 78, 32, 4, 110], ⟨areaIndex (0, 4, 6), true, ((mkRat (79091) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 0, 6, true⟩, [60, 41, 38, 102, 93, 11, 13], ⟨areaIndex (0, 6, 9), true, ((mkRat (124887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 7, true⟩, [96, 104, 113, 77, 21, 114], ⟨areaIndex (1, 7, 9), true, ((mkRat (32119) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 8, true⟩, [96, 104, 113, 77, 22, 83, 74], ⟨areaIndex (1, 8, 9), true, ((mkRat (9123) 40000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [83, 116, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (82597) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [27, 116, 118], ⟨areaIndex (0, 1, 9), true, ((mkRat (93259) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [52, 113, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (592853) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [115, 117, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (390377) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [55, 20, 114], ⟨areaIndex (3, 6, 7), false, ((mkRat (529257) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [55, 113, 119], ⟨areaIndex (1, 3, 9), false, ((mkRat (503673) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 113, 89], ⟨areaIndex (3, 4, 7), true, ((mkRat (35527) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 38, 107], ⟨areaIndex (3, 4, 8), true, ((mkRat (335473) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [5, 122, 0, 12, 123], ⟨areaIndex (0, 1, 5), true, ((mkRat (1369) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [4, 12, 5, 92, 123], ⟨areaIndex (0, 4, 5), true, ((mkRat (209367) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [7, 12, 5, 81, 123], ⟨areaIndex (0, 5, 8), true, ((mkRat (149399) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [20, 122, 27, 0, 126], ⟨areaIndex (0, 1, 6), true, ((mkRat (161139) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [19, 74, 21, 24, 56], ⟨areaIndex (1, 4, 7), true, ((mkRat (111337) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 9⟩), [21, 27, 20, 119, 126], ⟨areaIndex (1, 6, 7), true, ((mkRat (31559) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 9⟩), [113, 0, 97, 6, 55], ⟨areaIndex (0, 3, 9), true, ((mkRat (360743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [32, 130, 39, 4, 111], ⟨areaIndex (0, 4, 6), true, ((mkRat (79209) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [36, 79, 6, 105, 125], ⟨areaIndex (0, 7, 8), true, ((mkRat (80183) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [36, 133, 40, 21, 59], ⟨areaIndex (1, 7, 8), true, ((mkRat (53897) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 81, 27, 7, 97, 13, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (151229) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [99, 13, 39, 7, 32, 131, 54], ⟨areaIndex (3, 5, 6), true, ((mkRat (145653) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [105, 0, 137, 20, 13, 21, 56], ⟨areaIndex (0, 6, 7), true, ((mkRat (7703) 50000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [141, 97, 104, 0, 15, 20, 55], ⟨areaIndex (0, 6, 9), true, ((mkRat (139911) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [137, 97, 44, 0, 15, 22, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (209863) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [7, 27, 38, 132, 143, 20, 123], ⟨areaIndex (1, 6, 8), true, ((mkRat (5517) 31250))⟩⟩,
    ⟨.relation (.six 6 9 1 3 4 7), [19, 104, 127, 27, 133, 139, 55], ⟨areaIndex (4, 6, 9), true, ((mkRat (50189) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 44, 22, 15, 121, 113, 53], ⟨areaIndex (1, 7, 9), true, ((mkRat (166909) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 44, 128, 15, 124, 113, 53], ⟨areaIndex (4, 7, 9), true, ((mkRat (170981) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [27, 132, 142], ⟨areaIndex (0, 1, 9), true, ((mkRat (7881) 20000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [34, 4, 123], ⟨areaIndex (0, 4, 9), true, ((mkRat (426657) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [115, 136, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (390613) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [55, 20, 134], ⟨areaIndex (3, 6, 7), false, ((mkRat (52497) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [139, 20, 27], ⟨areaIndex (1, 3, 9), true, ((mkRat (337229) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [113, 55, 146], ⟨areaIndex (1, 3, 9), false, ((mkRat (497359) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [38, 56, 152], ⟨areaIndex (1, 8, 9), false, ((mkRat (52253) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 140, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (331653) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [38, 139, 108], ⟨areaIndex (3, 6, 8), true, ((mkRat (37011) 100000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [39, 145, 103], ⟨areaIndex (4, 5, 9), true, ((mkRat (308433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [45, 18, 3, 129, 135, 152, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (152959) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [47, 134, 141, 132, 150, 24, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (145699) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [112, 27, 142, 132, 137, 138, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (13009) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [52, 113, 15, 135, 150, 128, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (162897) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [52, 113, 15, 135, 13, 156, 160], ⟨areaIndex (6, 8, 9), true, ((mkRat (13033) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [123, 158, 12, 5, 4, 149], ⟨areaIndex (0, 4, 5), true, ((mkRat (212269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [123, 158, 12, 5, 51, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (664201) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [123, 158, 12, 5, 13, 156, 162], ⟨areaIndex (5, 6, 8), true, ((mkRat (5693) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [54, 159, 13, 136, 12, 157, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (23709) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [54, 159, 13, 136, 15, 147, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (51123) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [56, 38, 120, 152, 46, 48], ⟨areaIndex (0, 1, 9), false, ((mkRat (15019) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 3, 7, false⟩, [56, 38, 120, 152, 21, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (113061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [153, 139, 27, 20, 0, 148], ⟨areaIndex (0, 1, 6), true, ((mkRat (83557) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [153, 139, 27, 20, 21, 146], ⟨areaIndex (1, 6, 7), true, ((mkRat (160979) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 4, 8, true⟩, [153, 139, 27, 20, 24, 128, 161], ⟨areaIndex (4, 6, 8), true, ((mkRat (151409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [164, 39, 140, 32, 4, 163], ⟨areaIndex (0, 4, 6), true, ((mkRat (159449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 7, true⟩, [151, 167, 169, 139, 21, 171], ⟨areaIndex (1, 7, 9), true, ((mkRat (42459) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 8, true⟩, [151, 167, 169, 139, 22, 144, 138], ⟨areaIndex (1, 8, 9), true, ((mkRat (236773) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [171, 170, 141], ⟨areaIndex (0, 1, 7), true, ((mkRat (482153) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [27, 170, 142], ⟨areaIndex (0, 1, 9), true, ((mkRat (16001) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [52, 169, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (591289) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [172, 173, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (201929) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [55, 20, 171], ⟨areaIndex (3, 6, 7), false, ((mkRat (260893) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [55, 169, 174], ⟨areaIndex (1, 3, 9), false, ((mkRat (123217) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [55, 169, 152], ⟨areaIndex (1, 7, 9), false, ((mkRat (13019) 40000))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 169, 147], ⟨areaIndex (3, 4, 7), true, ((mkRat (188521) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 38, 161], ⟨areaIndex (3, 4, 8), true, ((mkRat (348897) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [39, 172, 165], ⟨areaIndex (4, 5, 8), true, ((mkRat (193367) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [5, 177, 0, 12, 178], ⟨areaIndex (0, 1, 5), true, ((mkRat (141507) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [4, 12, 5, 149, 178], ⟨areaIndex (0, 4, 5), true, ((mkRat (21283) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [6, 12, 5, 15, 178], ⟨areaIndex (0, 5, 7), true, ((mkRat (61891) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [7, 12, 5, 143, 178], ⟨areaIndex (0, 5, 8), true, ((mkRat (151667) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [20, 177, 27, 0, 181], ⟨areaIndex (0, 1, 6), true, ((mkRat (33953) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [19, 138, 21, 24, 56], ⟨areaIndex (1, 4, 7), true, ((mkRat (55771) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 9⟩), [21, 27, 20, 174, 181], ⟨areaIndex (1, 6, 7), true, ((mkRat (81499) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 9⟩), [169, 0, 152, 6, 55], ⟨areaIndex (0, 3, 9), true, ((mkRat (93627) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [32, 187, 39, 4, 164], ⟨areaIndex (0, 4, 6), true, ((mkRat (19941) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 8, 9⟩), [138, 15, 176, 44, 182], ⟨areaIndex (0, 7, 8), true, ((mkRat (168569) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [36, 191, 40, 21, 59], ⟨areaIndex (1, 7, 8), true, ((mkRat (107821) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 9⟩), [169, 192, 21, 167, 180], ⟨areaIndex (1, 7, 9), true, ((mkRat (17131) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [38, 197, 152, 44, 154], ⟨areaIndex (3, 7, 9), true, ((mkRat (113137) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 143, 27, 7, 152, 13, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (38583) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [155, 13, 39, 7, 32, 189, 54], ⟨areaIndex (3, 5, 6), true, ((mkRat (146769) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [160, 0, 195, 20, 13, 21, 56], ⟨areaIndex (0, 6, 7), true, ((mkRat (77937) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [201, 152, 167, 0, 15, 20, 55], ⟨areaIndex (0, 6, 9), true, ((mkRat (28953) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [195, 152, 44, 0, 15, 22, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (216377) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [7, 27, 38, 190, 203, 20, 178], ⟨areaIndex (1, 6, 8), true, ((mkRat (179393) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 1 3 4 7), [19, 167, 183, 27, 191, 199, 55], ⟨areaIndex (4, 6, 9), true, ((mkRat (104163) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 44, 184, 15, 179, 198, 53], ⟨areaIndex (4, 7, 9), true, ((mkRat (174609) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [27, 190, 202], ⟨areaIndex (0, 1, 9), true, ((mkRat (40753) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [34, 4, 178], ⟨areaIndex (0, 4, 9), true, ((mkRat (428221) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [198, 52, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (591213) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [172, 194, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (403937) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [55, 20, 192], ⟨areaIndex (3, 6, 7), false, ((mkRat (519767) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [199, 20, 27], ⟨areaIndex (1, 3, 9), true, ((mkRat (85083) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [198, 55, 197], ⟨areaIndex (1, 3, 9), false, ((mkRat (245659) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [38, 56, 212], ⟨areaIndex (1, 8, 9), false, ((mkRat (414921) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 200, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (332769) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 198, 206], ⟨areaIndex (3, 4, 7), true, ((mkRat (190373) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [198, 199, 167], ⟨areaIndex (3, 6, 7), true, ((mkRat (73943) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [38, 199, 162], ⟨areaIndex (3, 6, 8), true, ((mkRat (188831) 500000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [39, 205, 166], ⟨areaIndex (4, 5, 9), true, ((mkRat (78927) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [45, 18, 3, 186, 193, 212, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (77467) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 7, 9, true⟩, [48, 204, 13, 190, 15, 197, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (20457) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [168, 27, 202, 190, 195, 196, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (21043) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [51, 215, 187, 5, 6, 216], ⟨areaIndex (3, 5, 7), true, ((mkRat (269283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [52, 223, 188, 5, 47, 55], ⟨areaIndex (1, 5, 7), false, ((mkRat (192319) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [52, 198, 15, 193, 210, 184, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (83483) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [52, 198, 15, 193, 13, 218, 222], ⟨areaIndex (6, 8, 9), true, ((mkRat (131939) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [209, 220, 12, 5, 4, 208], ⟨areaIndex (0, 4, 5), true, ((mkRat (13319) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [209, 220, 12, 5, 51, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (6633) 10000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 7, true⟩, [209, 220, 12, 5, 201, 217, 221], ⟨areaIndex (5, 6, 7), true, ((mkRat (39599) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [209, 220, 12, 5, 13, 218, 226], ⟨areaIndex (5, 6, 8), true, ((mkRat (143903) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [54, 172, 13, 194, 12, 219, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (7463) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [54, 172, 13, 194, 15, 206, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (102677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [56, 38, 175, 212, 46, 48], ⟨areaIndex (0, 1, 9), false, ((mkRat (750559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 3, 7, false⟩, [56, 38, 175, 212, 21, 36], ⟨areaIndex (3, 7, 9), true, ((mkRat (113401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [213, 199, 27, 20, 0, 207], ⟨areaIndex (0, 1, 6), true, ((mkRat (171721) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [213, 199, 27, 20, 21, 197], ⟨areaIndex (1, 6, 7), true, ((mkRat (163791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [224, 229, 236, 25, 24, 185, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (7777) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [228, 39, 200, 32, 4, 227], ⟨areaIndex (0, 4, 6), true, ((mkRat (159783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 7, true⟩, [211, 232, 234, 199, 21, 236], ⟨areaIndex (1, 7, 9), true, ((mkRat (172831) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 8, true⟩, [211, 232, 234, 199, 22, 204, 196], ⟨areaIndex (1, 8, 9), true, ((mkRat (3738) 15625))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [236, 235, 201], ⟨areaIndex (0, 1, 7), true, ((mkRat (245693) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [27, 235, 202], ⟨areaIndex (0, 1, 9), true, ((mkRat (204743) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [52, 234, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (590949) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [237, 238, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (408323) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [55, 20, 236], ⟨areaIndex (3, 6, 7), false, ((mkRat (259487) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [55, 234, 239], ⟨areaIndex (1, 3, 9), false, ((mkRat (489533) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [55, 234, 212], ⟨areaIndex (1, 7, 9), false, ((mkRat (20127) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 7) 9), [34, 234, 206], ⟨areaIndex (3, 4, 7), true, ((mkRat (38101) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 38, 225], ⟨areaIndex (3, 4, 8), true, ((mkRat (176483) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [39, 237, 230], ⟨areaIndex (4, 5, 8), true, ((mkRat (392443) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [5, 242, 0, 12, 243], ⟨areaIndex (0, 1, 5), true, ((mkRat (143077) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [4, 12, 5, 208, 243], ⟨areaIndex (0, 4, 5), true, ((mkRat (213199) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [6, 12, 5, 15, 243], ⟨areaIndex (0, 5, 7), true, ((mkRat (123853) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [7, 12, 5, 203, 243], ⟨areaIndex (0, 5, 8), true, ((mkRat (152779) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [20, 242, 27, 0, 246], ⟨areaIndex (0, 1, 6), true, ((mkRat (172719) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [19, 196, 21, 24, 56], ⟨areaIndex (1, 4, 7), true, ((mkRat (111551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 9⟩), [21, 27, 20, 239, 246], ⟨areaIndex (1, 6, 7), true, ((mkRat (164677) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 9⟩), [234, 0, 212, 6, 55], ⟨areaIndex (0, 3, 9), true, ((mkRat (377503) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [32, 252, 39, 4, 228], ⟨areaIndex (0, 4, 6), true, ((mkRat (39949) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 8, 9⟩), [196, 15, 241, 44, 247], ⟨areaIndex (0, 7, 8), true, ((mkRat (34609) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [36, 256, 40, 21, 59], ⟨areaIndex (1, 7, 8), true, ((mkRat (53911) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 9⟩), [234, 257, 21, 232, 245], ⟨areaIndex (1, 7, 9), true, ((mkRat (21661) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [38, 262, 212, 44, 214], ⟨areaIndex (3, 7, 9), true, ((mkRat (57561) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 203, 27, 7, 212, 13, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (9717) 62500))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [215, 13, 39, 7, 32, 254, 54], ⟨areaIndex (3, 5, 6), true, ((mkRat (147033) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [222, 0, 260, 20, 13, 21, 56], ⟨areaIndex (0, 6, 7), true, ((mkRat (78519) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [266, 212, 232, 0, 15, 20, 55], ⟨areaIndex (0, 6, 9), true, ((mkRat (2284) 15625))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [260, 212, 44, 0, 15, 22, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (43803) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [7, 27, 38, 255, 268, 20, 243], ⟨areaIndex (1, 6, 8), true, ((mkRat (22547) 125000))⟩⟩,
    ⟨.relation (.six 6 9 1 3 4 7), [19, 232, 248, 27, 256, 264, 55], ⟨areaIndex (4, 6, 9), true, ((mkRat (104959) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 44, 249, 15, 244, 263, 53], ⟨areaIndex (4, 7, 9), true, ((mkRat (17641) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [27, 255, 267], ⟨areaIndex (0, 1, 9), true, ((mkRat (82379) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [34, 4, 243], ⟨areaIndex (0, 4, 9), true, ((mkRat (428561) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [263, 52, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (147307) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [237, 259, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (25521) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [55, 20, 257], ⟨areaIndex (3, 6, 7), false, ((mkRat (64761) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [264, 20, 27], ⟨areaIndex (1, 3, 9), true, ((mkRat (10671) 31250))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [263, 55, 277], ⟨areaIndex (1, 7, 9), false, ((mkRat (319171) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [263, 55, 262], ⟨areaIndex (1, 3, 9), false, ((mkRat (97471) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [38, 56, 277], ⟨areaIndex (1, 8, 9), false, ((mkRat (413781) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 265, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (333033) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 263, 271], ⟨areaIndex (3, 4, 7), true, ((mkRat (96133) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [263, 264, 232], ⟨areaIndex (3, 6, 7), true, ((mkRat (373271) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [38, 264, 226], ⟨areaIndex (3, 6, 8), true, ((mkRat (380411) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [39, 270, 231], ⟨areaIndex (4, 5, 9), true, ((mkRat (317367) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [45, 18, 3, 251, 258, 277, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (155419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [233, 27, 267, 255, 260, 261, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (26451) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [51, 281, 252, 5, 6, 282], ⟨areaIndex (3, 5, 7), true, ((mkRat (4216) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [52, 288, 253, 5, 47, 55], ⟨areaIndex (1, 5, 7), false, ((mkRat (153853) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [52, 263, 15, 258, 275, 249, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (168849) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [52, 263, 15, 258, 13, 284, 287], ⟨areaIndex (6, 8, 9), true, ((mkRat (16573) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [274, 286, 12, 5, 4, 273], ⟨areaIndex (0, 4, 5), true, ((mkRat (1711) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [274, 286, 12, 5, 6, 15], ⟨areaIndex (0, 5, 7), true, ((mkRat (24843) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [274, 286, 12, 5, 7, 268], ⟨areaIndex (0, 5, 8), true, ((mkRat (76821) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [274, 286, 12, 5, 51, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (331101) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 7, true⟩, [274, 286, 12, 5, 266, 283, 232], ⟨areaIndex (5, 6, 7), true, ((mkRat (39931) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [274, 286, 12, 5, 13, 284, 291], ⟨areaIndex (5, 6, 8), true, ((mkRat (14461) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [54, 237, 13, 259, 12, 285, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (29901) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [54, 237, 13, 259, 15, 271, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (10289) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, false⟩, [55, 263, 262, 277, 0, 6], ⟨areaIndex (0, 3, 9), true, ((mkRat (379631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [56, 38, 240, 277, 46, 48], ⟨areaIndex (0, 1, 9), false, ((mkRat (46901) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [279, 264, 27, 20, 0, 272], ⟨areaIndex (0, 1, 6), true, ((mkRat (3479) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [279, 264, 27, 20, 21, 262], ⟨areaIndex (1, 6, 7), true, ((mkRat (165501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [289, 296, 303, 25, 24, 250, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (78711) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [295, 39, 265, 32, 4, 292], ⟨areaIndex (0, 4, 6), true, ((mkRat (40039) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 7, true⟩, [276, 299, 263, 264, 21, 303], ⟨areaIndex (1, 7, 9), true, ((mkRat (873) 5000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 8, true⟩, [276, 299, 263, 264, 22, 269, 261], ⟨areaIndex (1, 8, 9), true, ((mkRat (60089) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [303, 302, 266], ⟨areaIndex (0, 1, 7), true, ((mkRat (496489) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [27, 302, 267], ⟨areaIndex (0, 1, 9), true, ((mkRat (206563) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [304, 305, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (205289) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [55, 20, 303], ⟨areaIndex (3, 6, 7), false, ((mkRat (32329) 62500))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [55, 263, 306], ⟨areaIndex (1, 3, 9), false, ((mkRat (486043) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 38, 290], ⟨areaIndex (3, 4, 8), true, ((mkRat (354849) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [39, 304, 297], ⟨areaIndex (4, 5, 8), true, ((mkRat (49379) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [5, 309, 0, 12, 274], ⟨areaIndex (0, 1, 5), true, ((mkRat (14407) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [20, 309, 27, 0, 312], ⟨areaIndex (0, 1, 6), true, ((mkRat (34931) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [19, 261, 21, 24, 56], ⟨areaIndex (1, 4, 7), true, ((mkRat (1743) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 9⟩), [21, 27, 20, 306, 312], ⟨areaIndex (1, 6, 7), true, ((mkRat (83099) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 8, 9⟩), [261, 15, 308, 44, 278], ⟨areaIndex (0, 7, 8), true, ((mkRat (44021) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 9⟩), [263, 318, 21, 299, 311], ⟨areaIndex (1, 7, 9), true, ((mkRat (175033) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [38, 320, 277, 44, 280], ⟨areaIndex (3, 7, 9), true, ((mkRat (116087) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [17, 293, 29, 308, 18, 6, 50], ⟨areaIndex (1, 3, 5), true, ((mkRat (16451) 100000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 268, 27, 7, 277, 13, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (1949) 12500))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [281, 13, 39, 7, 32, 294, 54], ⟨areaIndex (3, 5, 6), true, ((mkRat (147167) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [287, 0, 319, 20, 13, 21, 56], ⟨areaIndex (0, 6, 7), true, ((mkRat (78859) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [325, 277, 299, 0, 15, 20, 55], ⟨areaIndex (0, 6, 9), true, ((mkRat (36711) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [319, 277, 44, 0, 15, 22, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (220607) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [7, 27, 38, 316, 327, 20, 274], ⟨areaIndex (1, 6, 8), true, ((mkRat (181459) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 1 3 4 7), [19, 299, 282, 27, 317, 323, 55], ⟨areaIndex (4, 6, 9), true, ((mkRat (52761) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 44, 313, 15, 310, 321, 53], ⟨areaIndex (4, 7, 9), true, ((mkRat (177293) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [27, 316, 326], ⟨areaIndex (0, 1, 9), true, ((mkRat (414499) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [34, 4, 274], ⟨areaIndex (0, 4, 9), true, ((mkRat (215141) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [321, 52, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (588263) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [55, 20, 318], ⟨areaIndex (3, 6, 7), false, ((mkRat (516567) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [323, 20, 27], ⟨areaIndex (1, 3, 9), true, ((mkRat (2137) 6250))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [321, 55, 335], ⟨areaIndex (1, 7, 9), false, ((mkRat (158879) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [321, 55, 320], ⟨areaIndex (1, 3, 9), false, ((mkRat (96929) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [38, 56, 335], ⟨areaIndex (1, 8, 9), false, ((mkRat (413333) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 324, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (333167) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 321, 330], ⟨areaIndex (3, 4, 7), true, ((mkRat (19319) 50000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [321, 323, 299], ⟨areaIndex (3, 6, 7), true, ((mkRat (374897) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [38, 323, 291], ⟨areaIndex (3, 6, 8), true, ((mkRat (5961) 15625))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [39, 329, 298], ⟨areaIndex (4, 5, 9), true, ((mkRat (159063) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [45, 18, 3, 315, 300, 335, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (3893) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [301, 27, 326, 316, 319, 261, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (106197) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [51, 339, 292, 5, 6, 340], ⟨areaIndex (3, 5, 7), true, ((mkRat (67523) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [52, 346, 293, 5, 47, 55], ⟨areaIndex (1, 5, 7), false, ((mkRat (769213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [52, 321, 15, 300, 310, 313, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (169777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [52, 321, 15, 300, 13, 342, 345], ⟨areaIndex (6, 8, 9), true, ((mkRat (132933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [333, 344, 12, 5, 4, 332], ⟨areaIndex (0, 4, 5), true, ((mkRat (107249) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [333, 344, 12, 5, 6, 15], ⟨areaIndex (0, 5, 7), true, ((mkRat (62209) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [333, 344, 12, 5, 7, 327], ⟨areaIndex (0, 5, 8), true, ((mkRat (77073) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [333, 344, 12, 5, 51, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (330833) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 7, true⟩, [333, 344, 12, 5, 325, 341, 299], ⟨areaIndex (5, 6, 7), true, ((mkRat (32081) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [333, 344, 12, 5, 13, 342, 349], ⟨areaIndex (5, 6, 8), true, ((mkRat (144923) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [54, 304, 13, 305, 12, 343, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (59847) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [54, 304, 13, 305, 15, 330, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (20599) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, false⟩, [55, 321, 320, 335, 0, 6], ⟨areaIndex (0, 3, 9), true, ((mkRat (380653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [56, 38, 307, 335, 46, 48], ⟨areaIndex (0, 1, 9), false, ((mkRat (750359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [337, 323, 27, 20, 0, 331], ⟨areaIndex (0, 1, 6), true, ((mkRat (175423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [337, 323, 27, 20, 21, 320], ⟨areaIndex (1, 6, 7), true, ((mkRat (166761) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [347, 354, 361, 25, 24, 314, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (79239) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [353, 39, 324, 32, 4, 350], ⟨areaIndex (0, 4, 6), true, ((mkRat (160373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 7, true⟩, [334, 357, 321, 323, 21, 361], ⟨areaIndex (1, 7, 9), true, ((mkRat (21981) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 8, true⟩, [334, 357, 321, 323, 22, 328, 261], ⟨areaIndex (1, 8, 9), true, ((mkRat (60311) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [361, 360, 325], ⟨areaIndex (0, 1, 7), true, ((mkRat (249951) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [27, 360, 326], ⟨areaIndex (0, 1, 9), true, ((mkRat (415267) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [362, 363, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (411851) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [55, 20, 361], ⟨areaIndex (3, 6, 7), false, ((mkRat (129001) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [55, 321, 364], ⟨areaIndex (1, 3, 9), false, ((mkRat (48383) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 38, 348], ⟨areaIndex (3, 4, 8), true, ((mkRat (355777) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [38, 344, 41], ⟨areaIndex (3, 5, 8), true, ((mkRat (8543) 25000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [39, 362, 355], ⟨areaIndex (4, 5, 8), true, ((mkRat (396401) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [5, 367, 0, 12, 333], ⟨areaIndex (0, 1, 5), true, ((mkRat (28929) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [20, 367, 27, 0, 370], ⟨areaIndex (0, 1, 6), true, ((mkRat (87933) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 9⟩), [21, 27, 20, 364, 370], ⟨areaIndex (1, 6, 7), true, ((mkRat (83599) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 8, 9⟩), [38, 322, 372, 335, 56], ⟨areaIndex (3, 5, 9), true, ((mkRat (155779) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 8, 9⟩), [261, 15, 366, 44, 336], ⟨areaIndex (0, 7, 8), true, ((mkRat (35573) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 9⟩), [321, 376, 21, 357, 369], ⟨areaIndex (1, 7, 9), true, ((mkRat (88069) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [38, 379, 335, 44, 338], ⟨areaIndex (3, 7, 9), true, ((mkRat (116563) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [17, 351, 29, 366, 18, 6, 50], ⟨areaIndex (1, 3, 5), true, ((mkRat (164953) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 327, 27, 7, 335, 13, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (78081) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [339, 13, 39, 7, 32, 352, 54], ⟨areaIndex (3, 5, 6), true, ((mkRat (147243) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [345, 0, 378, 20, 13, 21, 56], ⟨areaIndex (0, 6, 7), true, ((mkRat (31629) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [384, 335, 357, 0, 15, 20, 55], ⟨areaIndex (0, 6, 9), true, ((mkRat (147191) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [378, 335, 44, 0, 15, 22, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (221493) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [7, 27, 38, 375, 386, 20, 333], ⟨areaIndex (1, 6, 8), true, ((mkRat (182089) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 1 3 4 7), [19, 357, 340, 27, 317, 382, 55], ⟨areaIndex (4, 6, 9), true, ((mkRat (105817) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 44, 371, 15, 368, 380, 53], ⟨areaIndex (4, 7, 9), true, ((mkRat (711) 4000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [27, 375, 385], ⟨areaIndex (0, 1, 9), true, ((mkRat (416057) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [34, 4, 333], ⟨areaIndex (0, 4, 9), true, ((mkRat (431247) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [380, 52, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (587787) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [55, 20, 376], ⟨areaIndex (3, 6, 7), false, ((mkRat (515567) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [382, 20, 27], ⟨areaIndex (1, 3, 9), true, ((mkRat (171081) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [380, 55, 394], ⟨areaIndex (1, 7, 9), false, ((mkRat (3963) 12500))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [380, 55, 379], ⟨areaIndex (1, 3, 9), false, ((mkRat (60383) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [38, 56, 394], ⟨areaIndex (1, 8, 9), false, ((mkRat (413091) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 383, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (333243) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 380, 389], ⟨areaIndex (3, 4, 7), true, ((mkRat (387313) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [38, 377, 41], ⟨areaIndex (3, 5, 8), true, ((mkRat (341779) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [380, 382, 357], ⟨areaIndex (3, 6, 7), true, ((mkRat (9393) 25000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [38, 382, 349], ⟨areaIndex (3, 6, 8), true, ((mkRat (76419) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [39, 388, 356], ⟨areaIndex (4, 5, 9), true, ((mkRat (318511) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [45, 18, 3, 374, 358, 394, 30], ⟨areaIndex (3, 5, 9), true, ((mkRat (38967) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [359, 27, 385, 375, 378, 261, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (4257) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [51, 398, 350, 5, 6, 399], ⟨areaIndex (3, 5, 7), true, ((mkRat (270233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [52, 406, 351, 5, 47, 55], ⟨areaIndex (1, 5, 7), false, ((mkRat (24037) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [52, 380, 15, 358, 368, 371, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (170261) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [52, 380, 15, 358, 13, 402, 405], ⟨areaIndex (6, 8, 9), true, ((mkRat (16641) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [392, 404, 12, 5, 4, 391], ⟨areaIndex (0, 4, 5), true, ((mkRat (8593) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [392, 404, 12, 5, 6, 15], ⟨areaIndex (0, 5, 7), true, ((mkRat (124519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [392, 404, 12, 5, 7, 386], ⟨areaIndex (0, 5, 8), true, ((mkRat (154411) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [392, 404, 12, 5, 51, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (661401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 7, true⟩, [392, 404, 12, 5, 384, 401, 357], ⟨areaIndex (5, 6, 7), true, ((mkRat (16077) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [392, 404, 12, 5, 13, 402, 409], ⟨areaIndex (5, 6, 8), true, ((mkRat (145089) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [54, 362, 13, 363, 12, 403, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (5987) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [54, 362, 13, 363, 15, 389, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (103049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, false⟩, [55, 380, 379, 394, 0, 6], ⟨areaIndex (0, 3, 9), true, ((mkRat (47647) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [56, 38, 365, 394, 46, 48], ⟨areaIndex (0, 1, 9), false, ((mkRat (750329) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 3, 5, true⟩, [56, 38, 365, 394, 381, 400], ⟨areaIndex (3, 5, 9), true, ((mkRat (155949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [396, 382, 27, 20, 0, 390], ⟨areaIndex (0, 1, 6), true, ((mkRat (176297) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [396, 382, 27, 20, 21, 379], ⟨areaIndex (1, 6, 7), true, ((mkRat (167519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [407, 414, 422, 25, 24, 373, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (159077) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [413, 39, 383, 32, 4, 410], ⟨areaIndex (0, 4, 6), true, ((mkRat (160483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 7, true⟩, [393, 417, 380, 382, 21, 422], ⟨areaIndex (1, 7, 9), true, ((mkRat (176587) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 8, true⟩, [393, 417, 380, 382, 22, 387, 261], ⟨areaIndex (1, 8, 9), true, ((mkRat (9671) 40000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [422, 421, 384], ⟨areaIndex (0, 1, 7), true, ((mkRat (501961) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [27, 421, 385], ⟨areaIndex (0, 1, 9), true, ((mkRat (52061) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [423, 424, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (5157) 12500))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [55, 20, 422], ⟨areaIndex (3, 6, 7), false, ((mkRat (257623) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [55, 380, 425], ⟨areaIndex (1, 3, 9), false, ((mkRat (96523) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 38, 408], ⟨areaIndex (3, 4, 8), true, ((mkRat (356261) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [38, 420, 41], ⟨areaIndex (3, 5, 8), true, ((mkRat (341949) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [39, 423, 415], ⟨areaIndex (4, 5, 8), true, ((mkRat (198583) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [20, 428, 27, 0, 431], ⟨areaIndex (0, 1, 6), true, ((mkRat (5517) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 9⟩), [21, 27, 20, 425, 431], ⟨areaIndex (1, 6, 7), true, ((mkRat (83881) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 8, 9⟩), [38, 381, 433, 394, 56], ⟨areaIndex (3, 5, 9), true, ((mkRat (156017) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 8, 9⟩), [261, 15, 427, 44, 395], ⟨areaIndex (0, 7, 8), true, ((mkRat (22359) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 9⟩), [380, 436, 21, 417, 430], ⟨areaIndex (1, 7, 9), true, ((mkRat (11047) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [38, 439, 394, 44, 397], ⟨areaIndex (3, 7, 9), true, ((mkRat (14603) 125000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [17, 411, 29, 427, 18, 6, 50], ⟨areaIndex (1, 3, 5), true, ((mkRat (5163) 31250))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 386, 27, 7, 394, 13, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (19537) 125000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [398, 13, 39, 7, 32, 412, 54], ⟨areaIndex (3, 5, 6), true, ((mkRat (147283) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [405, 0, 438, 20, 13, 21, 56], ⟨areaIndex (0, 6, 7), true, ((mkRat (15839) 100000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [444, 394, 417, 0, 15, 20, 55], ⟨areaIndex (0, 6, 9), true, ((mkRat (147383) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [438, 394, 44, 0, 15, 22, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (221993) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [7, 27, 38, 435, 446, 20, 392], ⟨areaIndex (1, 6, 8), true, ((mkRat (182423) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 1 3 4 7), [19, 417, 399, 27, 317, 442, 55], ⟨areaIndex (4, 6, 9), true, ((mkRat (105967) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 44, 432, 15, 429, 440, 53], ⟨areaIndex (4, 7, 9), true, ((mkRat (89) 500))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [27, 435, 445], ⟨areaIndex (0, 1, 9), true, ((mkRat (416927) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [34, 4, 392], ⟨areaIndex (0, 4, 9), true, ((mkRat (431723) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [440, 52, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (293763) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [55, 20, 436], ⟨areaIndex (3, 6, 7), false, ((mkRat (515003) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [442, 20, 27], ⟨areaIndex (1, 3, 9), true, ((mkRat (42787) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [440, 55, 454], ⟨areaIndex (1, 7, 9), false, ((mkRat (63329) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [440, 55, 439], ⟨areaIndex (1, 3, 9), false, ((mkRat (482189) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [38, 56, 454], ⟨areaIndex (1, 8, 9), false, ((mkRat (412957) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 443, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (333283) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 440, 449], ⟨areaIndex (3, 4, 7), true, ((mkRat (24239) 62500))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [38, 437, 41], ⟨areaIndex (3, 5, 8), true, ((mkRat (342017) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [440, 442, 417], ⟨areaIndex (3, 6, 7), true, ((mkRat (376169) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [38, 442, 409], ⟨areaIndex (3, 6, 8), true, ((mkRat (47803) 125000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [39, 448, 416], ⟨areaIndex (4, 5, 9), true, ((mkRat (318707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [419, 27, 445, 435, 438, 261, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (53277) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [51, 458, 410, 5, 6, 459], ⟨areaIndex (3, 5, 7), true, ((mkRat (270309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [52, 465, 411, 5, 47, 55], ⟨areaIndex (1, 5, 7), false, ((mkRat (769169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [52, 440, 15, 418, 429, 432, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (85263) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [52, 440, 15, 418, 13, 462, 464], ⟨areaIndex (6, 8, 9), true, ((mkRat (33309) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [452, 437, 12, 5, 4, 451], ⟨areaIndex (0, 4, 5), true, ((mkRat (53749) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [452, 437, 12, 5, 6, 15], ⟨areaIndex (0, 5, 7), true, ((mkRat (62287) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [452, 437, 12, 5, 7, 446], ⟨areaIndex (0, 5, 8), true, ((mkRat (77279) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [452, 437, 12, 5, 51, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (132251) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 7, true⟩, [452, 437, 12, 5, 444, 461, 417], ⟨areaIndex (5, 6, 7), true, ((mkRat (160977) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [452, 437, 12, 5, 13, 462, 468], ⟨areaIndex (5, 6, 8), true, ((mkRat (72591) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [54, 423, 13, 424, 12, 463, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (119763) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [54, 423, 13, 424, 15, 449, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (103079) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, false⟩, [55, 440, 439, 454, 0, 6], ⟨areaIndex (0, 3, 9), true, ((mkRat (47683) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [56, 38, 426, 454, 46, 48], ⟨areaIndex (0, 1, 9), false, ((mkRat (93789) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 3, 5, true⟩, [56, 38, 426, 454, 441, 460], ⟨areaIndex (3, 5, 9), true, ((mkRat (4879) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [456, 442, 27, 20, 0, 450], ⟨areaIndex (0, 1, 6), true, ((mkRat (11049) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [456, 442, 27, 20, 21, 439], ⟨areaIndex (1, 6, 7), true, ((mkRat (83971) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [466, 473, 481, 25, 24, 434, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (39853) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [472, 39, 443, 32, 4, 469], ⟨areaIndex (0, 4, 6), true, ((mkRat (160543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 7, true⟩, [453, 476, 440, 442, 21, 481], ⟨areaIndex (1, 7, 9), true, ((mkRat (177001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 8, true⟩, [453, 476, 440, 442, 22, 447, 261], ⟨areaIndex (1, 8, 9), true, ((mkRat (242069) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [481, 480, 444], ⟨areaIndex (0, 1, 7), true, ((mkRat (125779) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [27, 480, 445], ⟨areaIndex (0, 1, 9), true, ((mkRat (417167) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [482, 483, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (82591) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [55, 20, 481], ⟨areaIndex (3, 6, 7), false, ((mkRat (514823) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [55, 440, 484], ⟨areaIndex (1, 3, 9), false, ((mkRat (24097) 50000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 38, 467], ⟨areaIndex (3, 4, 8), true, ((mkRat (178263) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [38, 479, 41], ⟨areaIndex (3, 5, 8), true, ((mkRat (21383) 62500))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [39, 482, 474], ⟨areaIndex (4, 5, 8), true, ((mkRat (198797) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [20, 487, 27, 0, 490], ⟨areaIndex (0, 1, 6), true, ((mkRat (88461) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 9⟩), [21, 27, 20, 484, 490], ⟨areaIndex (1, 6, 7), true, ((mkRat (168077) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 8, 9⟩), [38, 441, 492, 454, 56], ⟨areaIndex (3, 5, 9), true, ((mkRat (156173) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 8, 9⟩), [261, 15, 486, 44, 455], ⟨areaIndex (0, 7, 8), true, ((mkRat (35887) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 9⟩), [440, 495, 21, 476, 489], ⟨areaIndex (1, 7, 9), true, ((mkRat (88547) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [38, 498, 454, 44, 457], ⟨areaIndex (3, 7, 9), true, ((mkRat (116969) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [17, 470, 29, 486, 18, 6, 50], ⟨areaIndex (1, 3, 5), true, ((mkRat (165363) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 446, 27, 7, 454, 13, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (156371) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [458, 13, 39, 7, 32, 471, 54], ⟨areaIndex (3, 5, 6), true, ((mkRat (29461) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [464, 0, 497, 20, 13, 21, 56], ⟨areaIndex (0, 6, 7), true, ((mkRat (158527) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [503, 454, 476, 0, 15, 20, 55], ⟨areaIndex (0, 6, 9), true, ((mkRat (14749) 100000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [497, 454, 44, 0, 15, 22, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (3473) 15625))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [7, 27, 38, 494, 505, 20, 452], ⟨areaIndex (1, 6, 8), true, ((mkRat (11413) 62500))⟩⟩,
    ⟨.relation (.six 6 9 1 3 4 7), [19, 476, 459, 27, 317, 501, 55], ⟨areaIndex (4, 6, 9), true, ((mkRat (2121) 20000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 44, 491, 15, 488, 499, 53], ⟨areaIndex (4, 7, 9), true, ((mkRat (178139) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [27, 494, 504], ⟨areaIndex (0, 1, 9), true, ((mkRat (104353) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [34, 4, 452], ⟨areaIndex (0, 4, 9), true, ((mkRat (26999) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [499, 52, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (587381) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [55, 20, 495], ⟨areaIndex (3, 6, 7), false, ((mkRat (8042) 15625))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [501, 20, 27], ⟨areaIndex (1, 3, 9), true, ((mkRat (342371) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [499, 55, 513], ⟨areaIndex (1, 7, 9), false, ((mkRat (12657) 40000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [499, 55, 498], ⟨areaIndex (1, 3, 9), false, ((mkRat (240851) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [38, 56, 513], ⟨areaIndex (1, 8, 9), false, ((mkRat (206441) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 502, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (66661) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 499, 508], ⟨areaIndex (3, 4, 7), true, ((mkRat (97027) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [38, 496, 41], ⟨areaIndex (3, 5, 8), true, ((mkRat (342173) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [499, 501, 476], ⟨areaIndex (3, 6, 7), true, ((mkRat (376419) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [38, 501, 468], ⟨areaIndex (3, 6, 8), true, ((mkRat (382607) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [39, 507, 475], ⟨areaIndex (4, 5, 9), true, ((mkRat (318813) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [478, 27, 504, 494, 497, 261, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (106627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [51, 517, 469, 5, 6, 518], ⟨areaIndex (3, 5, 7), true, ((mkRat (270351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [52, 524, 470, 5, 47, 55], ⟨areaIndex (1, 5, 7), false, ((mkRat (769161) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [52, 499, 15, 477, 488, 491, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (170673) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [52, 499, 15, 477, 13, 521, 523], ⟨areaIndex (6, 8, 9), true, ((mkRat (66649) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [511, 496, 12, 5, 4, 510], ⟨areaIndex (0, 4, 5), true, ((mkRat (21509) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [511, 496, 12, 5, 6, 15], ⟨areaIndex (0, 5, 7), true, ((mkRat (24921) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [511, 496, 12, 5, 7, 505], ⟨areaIndex (0, 5, 8), true, ((mkRat (154641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [511, 496, 12, 5, 51, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (330587) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 7, true⟩, [511, 496, 12, 5, 503, 520, 476], ⟨areaIndex (5, 6, 7), true, ((mkRat (161099) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [511, 496, 12, 5, 13, 521, 527], ⟨areaIndex (5, 6, 8), true, ((mkRat (145233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [54, 482, 13, 483, 12, 522, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (3743) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [54, 482, 13, 483, 15, 508, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (20619) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, false⟩, [55, 499, 498, 513, 0, 6], ⟨areaIndex (0, 3, 9), true, ((mkRat (3053) 8000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [56, 38, 485, 513, 46, 48], ⟨areaIndex (0, 1, 9), false, ((mkRat (750303) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 3, 5, true⟩, [56, 38, 485, 513, 500, 519], ⟨areaIndex (3, 5, 9), true, ((mkRat (156237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [515, 501, 27, 20, 0, 509], ⟨areaIndex (0, 1, 6), true, ((mkRat (177057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [515, 501, 27, 20, 21, 498], ⟨areaIndex (1, 6, 7), true, ((mkRat (84089) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [525, 532, 540, 25, 24, 493, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (159599) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [531, 39, 502, 32, 4, 528], ⟨areaIndex (0, 4, 6), true, ((mkRat (2509) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 7, true⟩, [512, 535, 499, 501, 21, 540], ⟨areaIndex (1, 7, 9), true, ((mkRat (11077) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 8, true⟩, [512, 535, 499, 501, 22, 506, 261], ⟨areaIndex (1, 8, 9), true, ((mkRat (30279) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [540, 539, 503], ⟨areaIndex (0, 1, 7), true, ((mkRat (251881) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [27, 539, 504], ⟨areaIndex (0, 1, 9), true, ((mkRat (417547) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [541, 542, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (16527) 40000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [55, 20, 540], ⟨areaIndex (3, 6, 7), false, ((mkRat (514587) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [55, 499, 543], ⟨areaIndex (1, 3, 9), false, ((mkRat (120391) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 38, 526], ⟨areaIndex (3, 4, 8), true, ((mkRat (356673) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [38, 538, 41], ⟨areaIndex (3, 5, 8), true, ((mkRat (342237) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [39, 541, 533], ⟨areaIndex (4, 5, 8), true, ((mkRat (49729) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [20, 546, 27, 0, 549], ⟨areaIndex (0, 1, 6), true, ((mkRat (88567) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 9⟩), [21, 27, 20, 543, 549], ⟨areaIndex (1, 6, 7), true, ((mkRat (42063) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 8, 9⟩), [38, 500, 551, 513, 56], ⟨areaIndex (3, 5, 9), true, ((mkRat (156263) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 8, 9⟩), [261, 15, 545, 44, 514], ⟨areaIndex (0, 7, 8), true, ((mkRat (179749) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 9⟩), [499, 554, 21, 535, 548], ⟨areaIndex (1, 7, 9), true, ((mkRat (44321) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [38, 557, 513, 44, 516], ⟨areaIndex (3, 7, 9), true, ((mkRat (2341) 20000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [17, 529, 29, 545, 18, 6, 50], ⟨areaIndex (1, 3, 5), true, ((mkRat (82723) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 505, 27, 7, 513, 13, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (156413) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [517, 13, 39, 7, 32, 530, 54], ⟨areaIndex (3, 5, 6), true, ((mkRat (73659) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [523, 0, 556, 20, 13, 21, 56], ⟨areaIndex (0, 6, 7), true, ((mkRat (31721) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [562, 513, 535, 0, 15, 20, 55], ⟨areaIndex (0, 6, 9), true, ((mkRat (2951) 20000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [556, 513, 44, 0, 15, 22, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (55607) 250000))⟩⟩,
    ⟨.relation (.six 6 9 1 3 4 7), [19, 535, 518, 27, 317, 560, 55], ⟨areaIndex (4, 6, 9), true, ((mkRat (6631) 62500))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 44, 550, 15, 547, 558, 53], ⟨areaIndex (4, 7, 9), true, ((mkRat (22277) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [27, 553, 563], ⟨areaIndex (0, 1, 9), true, ((mkRat (104421) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [34, 4, 511], ⟨areaIndex (0, 4, 9), true, ((mkRat (432129) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [558, 52, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (5873) 10000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [55, 20, 554], ⟨areaIndex (3, 6, 7), false, ((mkRat (514513) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [560, 20, 27], ⟨areaIndex (1, 3, 9), true, ((mkRat (342413) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [558, 55, 571], ⟨areaIndex (1, 7, 9), false, ((mkRat (158151) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [558, 55, 557], ⟨areaIndex (1, 3, 9), false, ((mkRat (481431) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [38, 56, 571], ⟨areaIndex (1, 8, 9), false, ((mkRat (10321) 25000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 561, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (166659) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 558, 566], ⟨areaIndex (3, 4, 7), true, ((mkRat (194133) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [38, 555, 41], ⟨areaIndex (3, 5, 8), true, ((mkRat (342263) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [558, 560, 535], ⟨areaIndex (3, 6, 7), true, ((mkRat (188279) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [38, 560, 527], ⟨areaIndex (3, 6, 8), true, ((mkRat (382711) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [39, 565, 534], ⟨areaIndex (4, 5, 9), true, ((mkRat (39859) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [537, 27, 563, 553, 556, 261, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (106667) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [51, 575, 528, 5, 6, 576], ⟨areaIndex (3, 5, 7), true, ((mkRat (2163) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [52, 582, 529, 5, 47, 55], ⟨areaIndex (1, 5, 7), false, ((mkRat (192289) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [52, 558, 15, 536, 547, 550, 40], ⟨areaIndex (4, 8, 9), true, ((mkRat (34151) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [52, 558, 15, 536, 13, 579, 581], ⟨areaIndex (6, 8, 9), true, ((mkRat (33333) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [569, 555, 12, 5, 4, 568], ⟨areaIndex (0, 4, 5), true, ((mkRat (215143) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [569, 555, 12, 5, 6, 15], ⟨areaIndex (0, 5, 7), true, ((mkRat (62311) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [569, 555, 12, 5, 7, 564], ⟨areaIndex (0, 5, 8), true, ((mkRat (154687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [569, 555, 12, 5, 51, 34], ⟨areaIndex (3, 4, 5), false, ((mkRat (661129) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 7, true⟩, [569, 555, 12, 5, 562, 578, 535], ⟨areaIndex (5, 6, 7), true, ((mkRat (161167) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [569, 555, 12, 5, 13, 579, 585], ⟨areaIndex (5, 6, 8), true, ((mkRat (72631) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 5, 9, false⟩, [54, 541, 13, 542, 12, 580, 41], ⟨areaIndex (5, 6, 9), true, ((mkRat (119783) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [54, 541, 13, 542, 15, 566, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (1611) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 3, 5, true⟩, [56, 38, 544, 571, 559, 577], ⟨areaIndex (3, 5, 9), true, ((mkRat (156299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [573, 560, 27, 20, 0, 567], ⟨areaIndex (0, 1, 6), true, ((mkRat (177209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [573, 560, 27, 20, 21, 557], ⟨areaIndex (1, 6, 7), true, ((mkRat (168309) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [583, 590, 596, 25, 24, 552, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (19963) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [589, 39, 561, 32, 4, 586], ⟨areaIndex (0, 4, 6), true, ((mkRat (80297) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 7, true⟩, [570, 593, 558, 560, 21, 596], ⟨areaIndex (1, 7, 9), true, ((mkRat (177361) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [596, 595, 562], ⟨areaIndex (0, 1, 7), true, ((mkRat (504123) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [27, 595, 563], ⟨areaIndex (0, 1, 9), true, ((mkRat (417759) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [597, 598, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (206649) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [55, 20, 596], ⟨areaIndex (3, 6, 7), false, ((mkRat (64307) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [55, 558, 599], ⟨areaIndex (1, 3, 9), false, ((mkRat (240677) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [34, 38, 584], ⟨areaIndex (3, 4, 8), true, ((mkRat (71351) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [38, 594, 41], ⟨areaIndex (3, 5, 8), true, ((mkRat (342299) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [39, 597, 591], ⟨areaIndex (4, 5, 8), true, ((mkRat (198983) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [20, 601, 27, 0, 604], ⟨areaIndex (0, 1, 6), true, ((mkRat (44313) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 9⟩), [21, 27, 20, 599, 604], ⟨areaIndex (1, 6, 7), true, ((mkRat (168351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 8, 9⟩), [38, 559, 606, 571, 56], ⟨areaIndex (3, 5, 9), true, ((mkRat (78157) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 8, 9⟩), [261, 15, 600, 44, 572], ⟨areaIndex (0, 7, 8), true, ((mkRat (7197) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 9⟩), [558, 609, 21, 593, 603], ⟨areaIndex (1, 7, 9), true, ((mkRat (17739) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [38, 612, 571, 44, 574], ⟨areaIndex (3, 7, 9), true, ((mkRat (23419) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 564, 27, 7, 571, 13, 48], ⟨areaIndex (3, 6, 9), true, ((mkRat (39109) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [575, 13, 39, 7, 32, 588, 54], ⟨areaIndex (3, 5, 6), true, ((mkRat (5893) 40000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [581, 0, 611, 20, 13, 21, 56], ⟨areaIndex (0, 6, 7), true, ((mkRat (19831) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [611, 571, 44, 0, 15, 22, 55], ⟨areaIndex (0, 8, 9), true, ((mkRat (55629) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [7, 27, 38, 608, 617, 20, 569], ⟨areaIndex (1, 6, 8), true, ((mkRat (182769) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 1 3 4 7), [19, 593, 576, 27, 317, 614, 55], ⟨areaIndex (4, 6, 9), true, ((mkRat (106121) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 44, 605, 15, 602, 613, 53], ⟨areaIndex (4, 7, 9), true, ((mkRat (178259) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [609, 608, 616], ⟨areaIndex (0, 1, 7), true, ((mkRat (504251) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [618, 608, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (453021) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [613, 52, 15], ⟨areaIndex (0, 3, 9), false, ((mkRat (117451) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [55, 20, 609], ⟨areaIndex (3, 6, 7), false, ((mkRat (257207) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [614, 20, 27], ⟨areaIndex (1, 3, 9), true, ((mkRat (85609) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [613, 55, 612], ⟨areaIndex (1, 3, 9), false, ((mkRat (1504) 3125))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [32, 615, 39], ⟨areaIndex (3, 4, 5), true, ((mkRat (13333) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [34, 613, 620], ⟨areaIndex (3, 4, 7), true, ((mkRat (194177) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [613, 614, 593], ⟨areaIndex (3, 6, 7), true, ((mkRat (75327) 200000))⟩⟩,
    ⟨.relation (.affine (4, 5, 6, 9)), [39, 619, 592], ⟨areaIndex (4, 5, 9), true, ((mkRat (39863) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [51, 627, 586, 5, 6, 628], ⟨areaIndex (3, 5, 7), true, ((mkRat (270389) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [52, 631, 587, 5, 47, 55], ⟨areaIndex (1, 5, 7), false, ((mkRat (384577) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [623, 610, 12, 5, 623], ⟨areaIndex (0, 3, 5), false, ((mkRat (337941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [623, 610, 12, 5, 6, 15], ⟨areaIndex (0, 5, 7), true, ((mkRat (15579) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 7, true⟩, [623, 610, 12, 5, 616, 629, 593], ⟨areaIndex (5, 6, 7), true, ((mkRat (32241) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [54, 597, 13, 598, 15, 620, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (103109) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, false⟩, [55, 613, 612, 625, 0, 6], ⟨areaIndex (0, 3, 9), true, ((mkRat (95441) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [626, 614, 27, 20, 21, 612], ⟨areaIndex (1, 6, 7), true, ((mkRat (84191) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [632, 635, 638, 25, 24, 607, 40], ⟨areaIndex (4, 6, 8), true, ((mkRat (79881) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 7, true⟩, [624, 636, 613, 614, 21, 638], ⟨areaIndex (1, 7, 9), true, ((mkRat (177433) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 621 (0, 1, 7) false, [((mkRat (-504251) 1000000), []), (1, [0, 8])]⟩,
    ⟨.endpoint 622 (0, 1, 8) false, [((mkRat (-453021) 1000000), []), (1, [0, 10])]⟩,
    ⟨.endpoint 21 (1, 3, 7) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 607 (4, 5, 8) true, [((mkRat (-198983) 500000), []), (1, [3, 5]), (-1, [3, 11]), (-1, [4]), (1, [4, 11]), (-1, [5, 10]), (1, [10])]⟩,
    ⟨.endpoint 629 (3, 6, 7) false, [((mkRat (-75327) 200000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 639 (4, 6, 8) true, [((mkRat (-79881) 500000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.endpoint 613 (3, 7, 9) true, [((mkRat (-23419) 200000), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 39 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 633 (0, 3, 5) true, [((mkRat (337941) 1000000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 634 (0, 5, 7) true, [((mkRat (-15579) 125000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 20 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 638 (1, 6, 7) true, [((mkRat (-84191) 500000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 637 (0, 3, 9) true, [((mkRat (-95441) 250000), []), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 640 (1, 7, 9) false, [((mkRat (-177433) 1000000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 625 (1, 3, 9) true, [((mkRat (-85609) 250000), []), (-1, [0]), (1, [0, 12]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 630 (4, 5, 9) true, [((mkRat (-39863) 125000), []), (1, [3, 5]), (-1, [3, 13]), (-1, [4]), (1, [4, 13]), (-1, [5, 12]), (1, [12])]⟩,
    ⟨.endpoint 38 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 5 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 15 (0, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.relation (.quad (2, 3, 4, 5) [6] false), [((mkRat (551) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 3]), (1, [3, 5]), (-1, [4])]⟩],
    [⟨0, 0, true, ((mkRat (504251) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (257363) 500000))⟩,
    ⟨2, 8, true, ((mkRat (50047) 62500))⟩,
    ⟨3, 5, false, ((mkRat (487) 1000))⟩,
    ⟨4, 6, false, ((mkRat (514499) 1000000))⟩,
    ⟨5, 7, false, ((mkRat (397029) 500000))⟩,
    ⟨6, 12, false, ((mkRat (849059) 1000000))⟩,
    ⟨7, 6, true, ((mkRat (242537) 1000000))⟩,
    ⟨8, 5, false, ((mkRat (450399) 1000000))⟩,
    ⟨9, 4, true, ((mkRat (124703) 500000))⟩,
    ⟨10, 7, true, ((mkRat (396591) 1000000))⟩,
    ⟨11, 7, false, ((mkRat (720071) 1000000))⟩,
    ⟨12, 13, true, ((mkRat (43309) 100000))⟩,
    ⟨13, 13, false, ((mkRat (354139) 500000))⟩,
    ⟨14, 13, true, ((mkRat (254367) 500000))⟩,
    ⟨15, 12, true, ((mkRat (257063) 500000))⟩,
    ⟨16, 12, false, ((mkRat (842039) 1000000))⟩,
    ⟨7, 6, true, ((mkRat (255917) 1000000))⟩,
    ⟨17, 5, true, ((mkRat (119027) 1000000))⟩,
    ⟨9, 4, true, ((mkRat (2499) 10000))⟩,
    ⟨18, 12, true, ((mkRat (568523) 1000000))⟩,
    ⟨11, 7, false, ((mkRat (179981) 250000))⟩,
    ⟨13, 13, false, ((mkRat (141487) 200000))⟩,
    ⟨14, 13, true, ((mkRat (102323) 200000))⟩,
    ⟨19, 4, false, ((mkRat (150947) 250000))⟩,
    ⟨16, 12, false, ((mkRat (841653) 1000000))⟩,
    ⟨7, 6, true, ((mkRat (4003) 15625))⟩,
    ⟨17, 5, true, ((mkRat (59539) 500000))⟩,
    ⟨8, 5, false, ((mkRat (5629) 12500))⟩,
    ⟨9, 4, true, ((mkRat (249947) 1000000))⟩,
    ⟨18, 12, true, ((mkRat (71393) 125000))⟩,
    ⟨13, 13, false, ((mkRat (353703) 500000))⟩,
    ⟨14, 13, true, ((mkRat (511773) 1000000))⟩,
    ⟨19, 4, false, ((mkRat (150937) 250000))⟩],
    [((mkRat (257363) 500000), (mkRat (11139) 12500)), ((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (249947) 1000000), (mkRat (150937) 250000)), ((mkRat (59539) 500000), (mkRat (5629) 12500)), ((mkRat (4003) 15625), (mkRat (514499) 1000000)), ((mkRat (396591) 1000000), (mkRat (179981) 250000)), ((mkRat (50047) 62500), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (71393) 125000), (mkRat (841653) 1000000)), ((mkRat (511773) 1000000), (mkRat (353703) 500000))]⟩⟩

def bittt_node_rpmpmmpppmmmmpppStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-150415708561) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-177561430167) 500000000000)),
    .box (0, 4, 5) false ((mkRat (-56360039) 781250000)),
    .box (0, 4, 6) false ((mkRat (1754104491) 62500000000)),
    .box (0, 4, 9) false ((mkRat (-36478623167) 125000000000)),
    .box (1, 2, 9) true ((mkRat (-2136426783) 12500000000)),
    .box (1, 3, 9) true ((mkRat (-1456773607) 62500000000)),
    .box (1, 5, 7) true ((mkRat (-122465950869) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-137282836419) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (-5682570661) 250000000000)),
    .box (1, 6, 8) true ((mkRat (38610928033) 500000000000)),
    .box (1, 7, 9) false ((mkRat (3835732017) 125000000000)),
    .box (1, 8, 9) false ((mkRat (-3805168747) 62500000000)),
    .box (2, 4, 9) false ((mkRat (16498835663) 250000000000)),
    .box (2, 5, 7) false ((mkRat (6968446629) 125000000000)),
    .box (2, 5, 9) false ((mkRat (1627831101) 25000000000)),
    .box (2, 6, 7) false ((mkRat (-53178024693) 500000000000)),
    .box (2, 6, 8) false ((mkRat (-1413345067) 125000000000)),
    .box (2, 6, 9) false ((mkRat (37613942791) 1000000000000)),
    .box (3, 4, 5) true ((mkRat (-45040990827) 1000000000000)),
    .box (3, 5, 8) false ((mkRat (-21525621531) 125000000000)),
    .box (3, 5, 9) false ((mkRat (-1633887063) 125000000000)),
    .box (3, 6, 8) false ((mkRat (-123542865153) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (70820304361) 1000000000000)),
    .box (4, 5, 7) true ((mkRat (-22624435021) 125000000000)),
    .box (4, 5, 9) true ((mkRat (635498651) 125000000000)),
    .box (4, 6, 7) true ((mkRat (-89557495843) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (34753281211) 500000000000)),
    .box (6, 8, 9) false ((mkRat (4204571467) 50000000000)),
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (170846453141) 250000000000))],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (257363) 500000))),
    (.floor (0, 1, 5) false, ((mkRat (64327109761) 500000000000))),
    (.floor (0, 1, 6) false, ((mkRat (1030224089) 7812500000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (115813855629) 125000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 8) true, ((mkRat (377214745741) 500000000000))),
    (.floor (0, 3, 9) true, ((mkRat (177561430167) 500000000000))),
    (.floor (0, 4, 7) false, ((mkRat (56655138629) 125000000000))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.floor (0, 4, 9) false, ((mkRat (36478623167) 125000000000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (1862974709) 12500000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (124077321) 156250000))),
    (.cap (0, 1, 3) false .box, ((mkRat (11139) 12500))),
    (.cap (0, 1, 7) false .box, ((mkRat (11139) 12500))),
    (.cap (0, 1, 8) false .box, ((mkRat (9803645541) 12500000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (9375172767) 12500000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (4901839479) 6250000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989109616551) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (49784870221) 62500000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (14702797191) 15625000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (784294332677) 1000000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (155153) 200000))),
    (.cap (1, 3, 8) true .box, ((mkRat (846447553911) 1000000000000))),
    (.cap (1, 3, 9) true .box, ((mkRat (538068299957) 1000000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (335249562413) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (138961698379) 200000000000))),
    (.cap (3, 6, 7) false .box, ((mkRat (901594083) 1562500000)))], #[⟨.relation (.fan (0, 1, 9) 6), [26, 2, 14], ⟨areaIndex (0, 1, 9), true, ((mkRat (79467) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [51, 36, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (305279) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [4, 12, 5, 11, 61], ⟨areaIndex (0, 4, 5), true, ((mkRat (185577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [6, 12, 5, 16, 61], ⟨areaIndex (0, 5, 7), true, ((mkRat (959) 8000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 7, 8, 9⟩), [7, 16, 8, 15, 51], ⟨areaIndex (0, 8, 9), true, ((mkRat (64771) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [20, 60, 26, 0, 56], ⟨areaIndex (0, 1, 6), true, ((mkRat (28781) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [19, 27, 21, 24, 55], ⟨areaIndex (1, 4, 7), true, ((mkRat (13363) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [35, 23, 37, 21, 55], ⟨areaIndex (3, 7, 9), true, ((mkRat (13363) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [31, 62, 38, 4, 57], ⟨areaIndex (0, 4, 6), true, ((mkRat (154249) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [35, 9, 39, 6, 58], ⟨areaIndex (0, 7, 8), true, ((mkRat (76779) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [35, 66, 39, 21, 58], ⟨areaIndex (1, 7, 8), true, ((mkRat (67) 625))⟩⟩,
    ⟨.relation (.six 0 5 1 3 7 8), [35, 1, 70, 5, 22, 63, 54], ⟨areaIndex (0, 5, 8), true, ((mkRat (67757) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 64, 26, 7, 23, 13, 47], ⟨areaIndex (3, 6, 9), true, ((mkRat (137903) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [30, 13, 38, 7, 31, 71, 53], ⟨areaIndex (3, 5, 6), true, ((mkRat (13861) 100000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [41, 0, 69, 20, 13, 21, 55], ⟨areaIndex (0, 6, 7), true, ((mkRat (5987) 40000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [74, 23, 42, 0, 16, 20, 54], ⟨areaIndex (0, 6, 9), true, ((mkRat (25337) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [69, 23, 43, 0, 16, 22, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (20013) 100000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 7 9), [6, 26, 67, 65, 16, 20, 61], ⟨areaIndex (1, 6, 7), true, ((mkRat (9067) 62500))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [7, 26, 37, 65, 76, 20, 61], ⟨areaIndex (1, 6, 8), true, ((mkRat (167317) 1000000))⟩⟩,
    ⟨.relation (.six 3 7 0 1 6 8), [65, 35, 78, 6, 13, 21, 59], ⟨areaIndex (0, 1, 8), true, ((mkRat (84071) 250000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [67, 10, 16, 32, 8, 39, 51], ⟨areaIndex (4, 8, 9), true, ((mkRat (111479) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 1 3 6 7), [20, 39, 34, 24, 77, 32, 54], ⟨areaIndex (4, 6, 8), true, ((mkRat (9677) 100000))⟩⟩,
    ⟨.relation (.six 6 9 1 3 7 8), [35, 26, 70, 72, 22, 42, 54], ⟨areaIndex (6, 8, 9), true, ((mkRat (113403) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 43, 22, 16, 79, 67, 52], ⟨areaIndex (1, 7, 9), true, ((mkRat (157667) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [78, 65, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (202111) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [26, 65, 75], ⟨areaIndex (0, 1, 9), true, ((mkRat (36359) 100000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [33, 4, 61], ⟨areaIndex (0, 4, 9), true, ((mkRat (51119) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [67, 51, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (298327) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [81, 68, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (344019) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [54, 20, 77], ⟨areaIndex (3, 6, 7), false, ((mkRat (537693) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [72, 20, 26], ⟨areaIndex (1, 3, 9), true, ((mkRat (323903) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [67, 54, 83], ⟨areaIndex (1, 3, 9), false, ((mkRat (255597) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [31, 73, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (32461) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [33, 37, 80], ⟨areaIndex (3, 4, 8), true, ((mkRat (297479) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [37, 72, 82], ⟨areaIndex (3, 6, 8), true, ((mkRat (172153) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [44, 18, 3, 1, 8, 90, 29], ⟨areaIndex (3, 5, 9), true, ((mkRat (7537) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 7, 9, true⟩, [47, 78, 13, 65, 16, 83, 43], ⟨areaIndex (6, 7, 9), true, ((mkRat (25167) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [48, 26, 75, 65, 69, 70, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (102907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [51, 67, 16, 8, 84, 22, 70], ⟨areaIndex (1, 8, 9), true, ((mkRat (53893) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [51, 67, 16, 8, 88, 93, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (75281) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [51, 67, 16, 8, 13, 94, 97], ⟨areaIndex (6, 8, 9), true, ((mkRat (126757) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [87, 95, 12, 5, 4, 86], ⟨areaIndex (0, 4, 5), true, ((mkRat (208157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [87, 95, 12, 5, 50, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (666271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 3, 7, false⟩, [55, 37, 98, 90, 21, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (111837) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [91, 72, 26, 20, 0, 85], ⟨areaIndex (0, 1, 6), true, ((mkRat (159789) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [91, 72, 26, 20, 21, 83], ⟨areaIndex (1, 6, 7), true, ((mkRat (154941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 4, 8, true⟩, [91, 72, 26, 20, 24, 93, 99], ⟨areaIndex (4, 6, 8), true, ((mkRat (2198) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [102, 38, 73, 31, 4, 101], ⟨areaIndex (0, 4, 6), true, ((mkRat (7919) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 7, true⟩, [89, 96, 103, 72, 21, 105], ⟨areaIndex (1, 7, 9), true, ((mkRat (81079) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 8, true⟩, [89, 96, 103, 72, 22, 78, 70], ⟨areaIndex (1, 8, 9), true, ((mkRat (45913) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [78, 104, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (210053) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [26, 104, 75], ⟨areaIndex (0, 1, 9), true, ((mkRat (189737) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [51, 103, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (591721) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [106, 107, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (98013) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [54, 20, 105], ⟨areaIndex (3, 6, 7), false, ((mkRat (32989) 62500))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [54, 103, 108], ⟨areaIndex (1, 3, 9), false, ((mkRat (50177) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 37, 99], ⟨areaIndex (3, 4, 8), true, ((mkRat (168281) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [5, 111, 0, 12, 112], ⟨areaIndex (0, 1, 5), true, ((mkRat (7027) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [4, 12, 5, 86, 112], ⟨areaIndex (0, 4, 5), true, ((mkRat (52473) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [7, 12, 5, 76, 112], ⟨areaIndex (0, 5, 8), true, ((mkRat (75013) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [20, 111, 26, 0, 115], ⟨areaIndex (0, 1, 6), true, ((mkRat (82867) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [19, 70, 21, 24, 55], ⟨areaIndex (1, 4, 7), true, ((mkRat (3487) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 9⟩), [21, 26, 20, 108, 115], ⟨areaIndex (1, 6, 7), true, ((mkRat (158683) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 9⟩), [103, 0, 90, 6, 54], ⟨areaIndex (0, 3, 9), true, ((mkRat (5687) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [31, 118, 38, 4, 102], ⟨areaIndex (0, 4, 6), true, ((mkRat (79311) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [35, 74, 6, 97, 114], ⟨areaIndex (0, 7, 8), true, ((mkRat (161677) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [35, 121, 39, 21, 58], ⟨areaIndex (1, 7, 8), true, ((mkRat (107827) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 76, 26, 7, 90, 13, 47], ⟨areaIndex (3, 6, 9), true, ((mkRat (151597) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [92, 13, 38, 7, 31, 119, 53], ⟨areaIndex (3, 5, 6), true, ((mkRat (7287) 50000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [97, 0, 125, 20, 13, 21, 55], ⟨areaIndex (0, 6, 7), true, ((mkRat (156591) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [129, 90, 96, 0, 16, 20, 54], ⟨areaIndex (0, 6, 9), true, ((mkRat (143323) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [125, 90, 43, 0, 16, 22, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (26551) 125000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [7, 26, 37, 120, 131, 20, 112], ⟨areaIndex (1, 6, 8), true, ((mkRat (44501) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 43, 22, 16, 110, 103, 52], ⟨areaIndex (1, 7, 9), true, ((mkRat (10587) 62500))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 43, 116, 16, 113, 103, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (171429) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [26, 120, 130], ⟨areaIndex (0, 1, 9), true, ((mkRat (402057) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [33, 4, 112], ⟨areaIndex (0, 4, 9), true, ((mkRat (427789) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [106, 124, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (196147) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [54, 20, 122], ⟨areaIndex (3, 6, 7), false, ((mkRat (262041) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [127, 20, 26], ⟨areaIndex (1, 3, 9), true, ((mkRat (337597) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [103, 54, 133], ⟨areaIndex (1, 3, 9), false, ((mkRat (61817) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [37, 55, 139], ⟨areaIndex (1, 8, 9), false, ((mkRat (415851) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [31, 128, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (16587) 50000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [37, 127, 100], ⟨areaIndex (3, 6, 8), true, ((mkRat (185677) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [44, 18, 3, 117, 123, 139, 29], ⟨areaIndex (3, 5, 9), true, ((mkRat (7669) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [46, 122, 129, 120, 137, 24, 39], ⟨areaIndex (4, 6, 8), true, ((mkRat (29259) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [48, 26, 130, 120, 125, 126, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (104349) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [51, 103, 16, 123, 137, 116, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (163457) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [51, 103, 16, 123, 13, 143, 146], ⟨areaIndex (6, 8, 9), true, ((mkRat (32671) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [112, 144, 12, 5, 4, 136], ⟨areaIndex (0, 4, 5), true, ((mkRat (212853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [112, 144, 12, 5, 50, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (663579) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [112, 144, 12, 5, 13, 143, 148], ⟨areaIndex (5, 6, 8), true, ((mkRat (142671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [53, 145, 13, 124, 16, 134, 43], ⟨areaIndex (6, 7, 9), true, ((mkRat (102299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 3, 7, false⟩, [55, 37, 109, 139, 21, 35], ⟨areaIndex (3, 7, 9), true, ((mkRat (56671) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [140, 127, 26, 20, 0, 135], ⟨areaIndex (0, 1, 6), true, ((mkRat (34481) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [140, 127, 26, 20, 21, 133], ⟨areaIndex (1, 6, 7), true, ((mkRat (32473) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 4, 8, true⟩, [140, 127, 26, 20, 24, 116, 147], ⟨areaIndex (4, 6, 8), true, ((mkRat (38013) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [150, 38, 128, 31, 4, 149], ⟨areaIndex (0, 4, 6), true, ((mkRat (499) 3125))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 7, true⟩, [138, 152, 153, 127, 21, 155], ⟨areaIndex (1, 7, 9), true, ((mkRat (8529) 50000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [155, 154, 129], ⟨areaIndex (0, 1, 7), true, ((mkRat (491361) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [132, 154, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (443409) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [26, 154, 130], ⟨areaIndex (0, 1, 9), true, ((mkRat (51091) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [51, 153, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (73777) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [156, 157, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (101183) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [54, 20, 155], ⟨areaIndex (3, 6, 7), false, ((mkRat (1301) 2500))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [54, 153, 158], ⟨areaIndex (1, 3, 9), false, ((mkRat (491843) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [54, 153, 139], ⟨areaIndex (1, 7, 9), false, ((mkRat (162413) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 37, 147], ⟨areaIndex (3, 4, 8), true, ((mkRat (349457) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [38, 156, 151], ⟨areaIndex (4, 5, 8), true, ((mkRat (387723) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [5, 161, 0, 12, 162], ⟨areaIndex (0, 1, 5), true, ((mkRat (36377) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [4, 12, 5, 136, 162], ⟨areaIndex (0, 4, 5), true, ((mkRat (53349) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [6, 12, 5, 16, 162], ⟨areaIndex (0, 5, 7), true, ((mkRat (124007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [7, 12, 5, 131, 162], ⟨areaIndex (0, 5, 8), true, ((mkRat (19043) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [20, 161, 26, 0, 165], ⟨areaIndex (0, 1, 6), true, ((mkRat (174611) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [19, 126, 21, 24, 55], ⟨areaIndex (1, 4, 7), true, ((mkRat (111791) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 9⟩), [21, 26, 20, 158, 165], ⟨areaIndex (1, 6, 7), true, ((mkRat (81739) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 9⟩), [153, 0, 139, 6, 54], ⟨areaIndex (0, 3, 9), true, ((mkRat (377217) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [31, 170, 38, 4, 150], ⟨areaIndex (0, 4, 6), true, ((mkRat (39939) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 8, 9⟩), [126, 16, 159, 43, 166], ⟨areaIndex (0, 7, 8), true, ((mkRat (171551) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [35, 174, 39, 21, 58], ⟨areaIndex (1, 7, 8), true, ((mkRat (53927) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 9⟩), [153, 175, 21, 152, 164], ⟨areaIndex (1, 7, 9), true, ((mkRat (17203) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [37, 180, 139, 43, 141], ⟨areaIndex (3, 7, 9), true, ((mkRat (113971) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [17, 171, 28, 159, 18, 6, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (82061) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 131, 26, 7, 139, 13, 47], ⟨areaIndex (3, 6, 9), true, ((mkRat (154677) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [142, 13, 38, 7, 31, 172, 53], ⟨areaIndex (3, 5, 6), true, ((mkRat (7343) 50000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [146, 0, 178, 20, 13, 21, 55], ⟨areaIndex (0, 6, 7), true, ((mkRat (158553) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [185, 139, 152, 0, 16, 20, 54], ⟨areaIndex (0, 6, 9), true, ((mkRat (18503) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [178, 139, 43, 0, 16, 22, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (219559) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [7, 26, 37, 173, 187, 20, 162], ⟨areaIndex (1, 6, 8), true, ((mkRat (22623) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 43, 22, 16, 160, 181, 52], ⟨areaIndex (1, 7, 9), true, ((mkRat (173167) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 43, 167, 16, 163, 181, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (175129) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [26, 173, 186], ⟨areaIndex (0, 1, 9), true, ((mkRat (83127) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [33, 4, 162], ⟨areaIndex (0, 4, 9), true, ((mkRat (214647) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [181, 51, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (589587) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [156, 177, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (50601) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [54, 20, 175], ⟨areaIndex (3, 6, 7), false, ((mkRat (519287) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [183, 20, 26], ⟨areaIndex (1, 3, 9), true, ((mkRat (340677) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [181, 54, 196], ⟨areaIndex (1, 7, 9), false, ((mkRat (321117) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [181, 54, 189], ⟨areaIndex (1, 3, 9), false, ((mkRat (488627) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [37, 55, 196], ⟨areaIndex (1, 8, 9), false, ((mkRat (412771) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [31, 184, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (16643) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 181, 190], ⟨areaIndex (3, 4, 7), true, ((mkRat (3821) 10000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [181, 183, 152], ⟨areaIndex (3, 6, 7), true, ((mkRat (370947) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [37, 183, 148], ⟨areaIndex (3, 6, 8), true, ((mkRat (378361) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [44, 18, 3, 169, 176, 196, 29], ⟨areaIndex (3, 5, 9), true, ((mkRat (38823) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 7, 9, true⟩, [47, 188, 13, 173, 16, 189, 43], ⟨areaIndex (6, 7, 9), true, ((mkRat (51253) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [48, 26, 186, 173, 178, 179, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (105671) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [50, 200, 170, 5, 6, 201], ⟨areaIndex (3, 5, 7), true, ((mkRat (134737) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [51, 207, 171, 5, 46, 54], ⟨areaIndex (1, 5, 7), false, ((mkRat (384561) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [51, 181, 16, 176, 194, 167, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (33511) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [51, 181, 16, 176, 13, 203, 206], ⟨areaIndex (6, 8, 9), true, ((mkRat (132317) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [193, 204, 12, 5, 4, 192], ⟨areaIndex (0, 4, 5), true, ((mkRat (213861) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [193, 204, 12, 5, 6, 16], ⟨areaIndex (0, 5, 7), true, ((mkRat (124139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [193, 204, 12, 5, 7, 187], ⟨areaIndex (0, 5, 8), true, ((mkRat (76817) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [193, 204, 12, 5, 50, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (662401) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 7, true⟩, [193, 204, 12, 5, 185, 202, 205], ⟨areaIndex (5, 6, 7), true, ((mkRat (159611) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [193, 204, 12, 5, 13, 203, 210], ⟨areaIndex (5, 6, 8), true, ((mkRat (144213) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [53, 156, 13, 177, 16, 190, 43], ⟨areaIndex (6, 7, 9), true, ((mkRat (51369) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, false⟩, [54, 181, 189, 196, 0, 6], ⟨areaIndex (0, 3, 9), true, ((mkRat (38039) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [198, 183, 26, 20, 0, 191], ⟨areaIndex (0, 1, 6), true, ((mkRat (88537) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [198, 183, 26, 20, 21, 189], ⟨areaIndex (1, 6, 7), true, ((mkRat (165047) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [208, 215, 220, 25, 24, 168, 39], ⟨areaIndex (4, 6, 8), true, ((mkRat (31249) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [214, 38, 184, 31, 4, 211], ⟨areaIndex (0, 4, 6), true, ((mkRat (80053) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 7, true⟩, [195, 217, 181, 183, 21, 220], ⟨areaIndex (1, 7, 9), true, ((mkRat (173527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 8, true⟩, [195, 217, 181, 183, 22, 188, 179], ⟨areaIndex (1, 8, 9), true, ((mkRat (239869) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [220, 219, 185], ⟨areaIndex (0, 1, 7), true, ((mkRat (250337) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [188, 219, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (225529) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [26, 219, 186], ⟨areaIndex (0, 1, 9), true, ((mkRat (209049) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [221, 222, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (409351) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [54, 20, 220], ⟨areaIndex (3, 6, 7), false, ((mkRat (258859) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [54, 181, 223], ⟨areaIndex (1, 3, 9), false, ((mkRat (488267) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 37, 209], ⟨areaIndex (3, 4, 8), true, ((mkRat (70711) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [37, 204, 40], ⟨areaIndex (3, 5, 8), true, ((mkRat (85323) 250000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [38, 221, 216], ⟨areaIndex (4, 5, 8), true, ((mkRat (196729) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [5, 227, 0, 12, 193], ⟨areaIndex (0, 1, 5), true, ((mkRat (147141) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [20, 227, 26, 0, 230], ⟨areaIndex (0, 1, 6), true, ((mkRat (88837) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [19, 179, 21, 24, 55], ⟨areaIndex (1, 4, 7), true, ((mkRat (559) 5000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 9⟩), [21, 26, 20, 223, 230], ⟨areaIndex (1, 6, 7), true, ((mkRat (165237) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 8, 9⟩), [37, 182, 232, 196, 55], ⟨areaIndex (3, 5, 9), true, ((mkRat (77697) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 8, 9⟩), [179, 16, 225, 43, 197], ⟨areaIndex (0, 7, 8), true, ((mkRat (88119) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [35, 236, 39, 21, 58], ⟨areaIndex (1, 7, 8), true, ((mkRat (6741) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 9⟩), [181, 237, 21, 217, 229], ⟨areaIndex (1, 7, 9), true, ((mkRat (34819) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [37, 241, 196, 43, 199], ⟨areaIndex (3, 7, 9), true, ((mkRat (115981) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [17, 212, 28, 225, 18, 6, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (165251) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 187, 26, 7, 196, 13, 47], ⟨areaIndex (3, 6, 9), true, ((mkRat (15589) 100000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [200, 13, 38, 7, 31, 213, 53], ⟨areaIndex (3, 5, 6), true, ((mkRat (73573) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [206, 0, 239, 20, 13, 21, 55], ⟨areaIndex (0, 6, 7), true, ((mkRat (2498) 15625))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [246, 196, 217, 0, 16, 20, 54], ⟨areaIndex (0, 6, 9), true, ((mkRat (37381) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [239, 196, 43, 0, 16, 22, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (111149) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [7, 26, 37, 235, 248, 20, 193], ⟨areaIndex (1, 6, 8), true, ((mkRat (45523) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 43, 22, 16, 226, 242, 52], ⟨areaIndex (1, 7, 9), true, ((mkRat (175057) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 43, 231, 16, 228, 242, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (176967) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [26, 235, 247], ⟨areaIndex (0, 1, 9), true, ((mkRat (210099) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [33, 4, 193], ⟨areaIndex (0, 4, 9), true, ((mkRat (429923) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [242, 51, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (587577) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [54, 20, 237], ⟨areaIndex (3, 6, 7), false, ((mkRat (64691) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [244, 20, 26], ⟨areaIndex (1, 3, 9), true, ((mkRat (34189) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [242, 54, 256], ⟨areaIndex (1, 7, 9), false, ((mkRat (158947) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [242, 54, 250], ⟨areaIndex (1, 3, 9), false, ((mkRat (484727) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [37, 55, 256], ⟨areaIndex (1, 8, 9), false, ((mkRat (205779) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [31, 245, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (166573) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 242, 251], ⟨areaIndex (3, 4, 7), true, ((mkRat (96487) 250000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [37, 238, 40], ⟨areaIndex (3, 5, 8), true, ((mkRat (170697) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [242, 244, 217], ⟨areaIndex (3, 6, 7), true, ((mkRat (374609) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [37, 244, 210], ⟨areaIndex (3, 6, 8), true, ((mkRat (381207) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [44, 18, 3, 234, 218, 256, 29], ⟨areaIndex (3, 5, 9), true, ((mkRat (77903) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [48, 26, 247, 235, 239, 240, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (106283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [50, 260, 211, 5, 6, 261], ⟨areaIndex (3, 5, 7), true, ((mkRat (270037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [51, 267, 212, 5, 46, 54], ⟨areaIndex (1, 5, 7), false, ((mkRat (769103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [51, 242, 16, 218, 228, 231, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (169481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [51, 242, 16, 218, 13, 264, 266], ⟨areaIndex (6, 8, 9), true, ((mkRat (2078) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [254, 265, 12, 5, 4, 253], ⟨areaIndex (0, 4, 5), true, ((mkRat (53673) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [254, 265, 12, 5, 6, 16], ⟨areaIndex (0, 5, 7), true, ((mkRat (31141) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [254, 265, 12, 5, 7, 248], ⟨areaIndex (0, 5, 8), true, ((mkRat (154593) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [254, 265, 12, 5, 50, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (661283) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 7, true⟩, [254, 265, 12, 5, 246, 263, 217], ⟨areaIndex (5, 6, 7), true, ((mkRat (160919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [254, 265, 12, 5, 13, 264, 270], ⟨areaIndex (5, 6, 8), true, ((mkRat (72473) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [53, 221, 13, 222, 16, 251, 43], ⟨areaIndex (6, 7, 9), true, ((mkRat (25739) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, false⟩, [54, 242, 250, 256, 0, 6], ⟨areaIndex (0, 3, 9), true, ((mkRat (382809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 3, 5, true⟩, [55, 37, 224, 256, 243, 262], ⟨areaIndex (3, 5, 9), true, ((mkRat (156049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [258, 244, 26, 20, 0, 252], ⟨areaIndex (0, 1, 6), true, ((mkRat (287) 1600))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [258, 244, 26, 20, 21, 250], ⟨areaIndex (1, 6, 7), true, ((mkRat (166737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [268, 275, 281, 25, 24, 233, 39], ⟨areaIndex (4, 6, 8), true, ((mkRat (158137) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [274, 38, 245, 31, 4, 271], ⟨areaIndex (0, 4, 6), true, ((mkRat (160493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 7, true⟩, [255, 277, 242, 244, 21, 281], ⟨areaIndex (1, 7, 9), true, ((mkRat (175429) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 8, true⟩, [255, 277, 242, 244, 22, 249, 240], ⟨areaIndex (1, 8, 9), true, ((mkRat (241099) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [281, 280, 246], ⟨areaIndex (0, 1, 7), true, ((mkRat (7906) 15625))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [26, 280, 247], ⟨areaIndex (0, 1, 9), true, ((mkRat (421899) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [282, 283, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (41163) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [54, 20, 281], ⟨areaIndex (3, 6, 7), false, ((mkRat (129007) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [54, 242, 284], ⟨areaIndex (1, 3, 9), false, ((mkRat (96871) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 37, 269], ⟨areaIndex (3, 4, 8), true, ((mkRat (355481) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [37, 279, 40], ⟨areaIndex (3, 5, 8), true, ((mkRat (342049) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [38, 282, 276], ⟨areaIndex (4, 5, 8), true, ((mkRat (396083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [20, 287, 26, 0, 290], ⟨areaIndex (0, 1, 6), true, ((mkRat (179839) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 9⟩), [21, 26, 20, 284, 290], ⟨areaIndex (1, 6, 7), true, ((mkRat (166937) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 8, 9⟩), [37, 243, 292, 256, 55], ⟨areaIndex (3, 5, 9), true, ((mkRat (156313) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 8, 9⟩), [240, 16, 286, 43, 257], ⟨areaIndex (0, 7, 8), true, ((mkRat (179579) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 9⟩), [242, 295, 21, 277, 289], ⟨areaIndex (1, 7, 9), true, ((mkRat (10999) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [37, 298, 256, 43, 259], ⟨areaIndex (3, 7, 9), true, ((mkRat (3657) 31250))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [17, 272, 28, 286, 18, 6, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (82981) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 248, 26, 7, 256, 13, 47], ⟨areaIndex (3, 6, 9), true, ((mkRat (156359) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [260, 13, 38, 7, 31, 273, 53], ⟨areaIndex (3, 5, 6), true, ((mkRat (147293) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [266, 0, 297, 20, 13, 21, 55], ⟨areaIndex (0, 6, 7), true, ((mkRat (160611) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [303, 256, 277, 0, 16, 20, 54], ⟨areaIndex (0, 6, 9), true, ((mkRat (37561) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [297, 256, 43, 0, 16, 22, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (112023) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [7, 26, 37, 294, 305, 20, 254], ⟨areaIndex (1, 6, 8), true, ((mkRat (91667) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 43, 291, 16, 288, 299, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (35579) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [26, 294, 304], ⟨areaIndex (0, 1, 9), true, ((mkRat (423083) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [33, 4, 254], ⟨areaIndex (0, 4, 9), true, ((mkRat (431933) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [299, 51, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (293267) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [54, 20, 295], ⟨areaIndex (3, 6, 7), false, ((mkRat (128957) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [301, 20, 26], ⟨areaIndex (1, 3, 9), true, ((mkRat (342359) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [299, 54, 312], ⟨areaIndex (1, 7, 9), false, ((mkRat (158191) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [299, 54, 298], ⟨areaIndex (1, 3, 9), false, ((mkRat (482757) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [37, 55, 312], ⟨areaIndex (1, 8, 9), false, ((mkRat (411089) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [31, 302, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (333293) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 299, 307], ⟨areaIndex (3, 4, 7), true, ((mkRat (387919) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [37, 296, 40], ⟨areaIndex (3, 5, 8), true, ((mkRat (342313) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [299, 301, 277], ⟨areaIndex (3, 6, 7), true, ((mkRat (376339) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [37, 301, 270], ⟨areaIndex (3, 6, 8), true, ((mkRat (382351) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [48, 26, 304, 294, 297, 240, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (106711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [50, 316, 271, 5, 6, 317], ⟨areaIndex (3, 5, 7), true, ((mkRat (10813) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [51, 322, 272, 5, 46, 54], ⟨areaIndex (1, 5, 7), false, ((mkRat (769041) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [51, 299, 16, 278, 288, 291, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (34091) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [51, 299, 16, 278, 13, 320, 321], ⟨areaIndex (6, 8, 9), true, ((mkRat (133371) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [310, 296, 12, 5, 4, 309], ⟨areaIndex (0, 4, 5), true, ((mkRat (6731) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [310, 296, 12, 5, 6, 16], ⟨areaIndex (0, 5, 7), true, ((mkRat (24957) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [310, 296, 12, 5, 7, 305], ⟨areaIndex (0, 5, 8), true, ((mkRat (31029) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [310, 296, 12, 5, 50, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (660701) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 7, true⟩, [310, 296, 12, 5, 303, 319, 277], ⟨areaIndex (5, 6, 7), true, ((mkRat (40417) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [310, 296, 12, 5, 13, 320, 325], ⟨areaIndex (5, 6, 8), true, ((mkRat (454) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [53, 282, 13, 283, 16, 307, 43], ⟨areaIndex (6, 7, 9), true, ((mkRat (51533) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, false⟩, [54, 299, 298, 312, 0, 6], ⟨areaIndex (0, 3, 9), true, ((mkRat (4799) 12500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [55, 37, 285, 312, 45, 47], ⟨areaIndex (0, 1, 9), false, ((mkRat (187501) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 3, 5, true⟩, [55, 37, 285, 312, 300, 318], ⟨areaIndex (3, 5, 9), true, ((mkRat (9793) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [314, 301, 26, 20, 0, 308], ⟨areaIndex (0, 1, 6), true, ((mkRat (90331) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [314, 301, 26, 20, 21, 298], ⟨areaIndex (1, 6, 7), true, ((mkRat (41899) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [323, 330, 337, 25, 24, 293, 39], ⟨areaIndex (4, 6, 8), true, ((mkRat (3181) 20000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [329, 38, 302, 31, 4, 326], ⟨areaIndex (0, 4, 6), true, ((mkRat (160733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 7, true⟩, [311, 332, 299, 301, 21, 337], ⟨areaIndex (1, 7, 9), true, ((mkRat (176687) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 8, true⟩, [311, 332, 299, 301, 22, 306, 240], ⟨areaIndex (1, 8, 9), true, ((mkRat (48419) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [337, 336, 303], ⟨areaIndex (0, 1, 7), true, ((mkRat (508869) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [26, 336, 304], ⟨areaIndex (0, 1, 9), true, ((mkRat (211953) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [338, 339, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (412783) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [54, 20, 337], ⟨areaIndex (3, 6, 7), false, ((mkRat (515169) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [54, 299, 340], ⟨areaIndex (1, 3, 9), false, ((mkRat (241027) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 37, 324], ⟨areaIndex (3, 4, 8), true, ((mkRat (71291) 200000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [37, 335, 40], ⟨areaIndex (3, 5, 8), true, ((mkRat (10709) 31250))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [38, 338, 331], ⟨areaIndex (4, 5, 8), true, ((mkRat (39733) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [20, 343, 26, 0, 346], ⟨areaIndex (0, 1, 6), true, ((mkRat (36217) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 9⟩), [21, 26, 20, 340, 346], ⟨areaIndex (1, 6, 7), true, ((mkRat (20997) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 8, 9⟩), [37, 300, 348, 312, 55], ⟨areaIndex (3, 5, 9), true, ((mkRat (156839) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 8, 9⟩), [240, 16, 342, 43, 313], ⟨areaIndex (0, 7, 8), true, ((mkRat (36257) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 9⟩), [299, 351, 21, 332, 345], ⟨areaIndex (1, 7, 9), true, ((mkRat (177) 1000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [37, 354, 312, 43, 315], ⟨areaIndex (3, 7, 9), true, ((mkRat (117493) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [17, 327, 28, 342, 18, 6, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (83173) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 305, 26, 7, 312, 13, 47], ⟨areaIndex (3, 6, 9), true, ((mkRat (78311) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [316, 13, 38, 7, 31, 328, 53], ⟨areaIndex (3, 5, 6), true, ((mkRat (9211) 62500))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [321, 0, 353, 20, 13, 21, 55], ⟨areaIndex (0, 6, 7), true, ((mkRat (161059) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [359, 312, 332, 0, 16, 20, 54], ⟨areaIndex (0, 6, 9), true, ((mkRat (37653) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [353, 312, 43, 0, 16, 22, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (56227) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [7, 26, 37, 350, 361, 20, 310], ⟨areaIndex (1, 6, 8), true, ((mkRat (91997) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 43, 347, 16, 344, 355, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (8917) 50000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [26, 350, 360], ⟨areaIndex (0, 1, 9), true, ((mkRat (424697) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [33, 4, 310], ⟨areaIndex (0, 4, 9), true, ((mkRat (27061) 62500))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [355, 51, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (117213) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [54, 20, 351], ⟨areaIndex (3, 6, 7), false, ((mkRat (514789) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [357, 20, 26], ⟨areaIndex (1, 3, 9), true, ((mkRat (171311) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [355, 54, 368], ⟨areaIndex (1, 7, 9), false, ((mkRat (6313) 20000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [355, 54, 354], ⟨areaIndex (1, 3, 9), false, ((mkRat (60159) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [37, 55, 368], ⟨areaIndex (1, 8, 9), false, ((mkRat (205413) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [31, 358, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (5209) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 355, 363], ⟨areaIndex (3, 4, 7), true, ((mkRat (388833) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [37, 352, 40], ⟨areaIndex (3, 5, 8), true, ((mkRat (342839) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [355, 357, 332], ⟨areaIndex (3, 6, 7), true, ((mkRat (377181) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [37, 357, 325], ⟨areaIndex (3, 6, 8), true, ((mkRat (382993) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [334, 26, 360, 350, 353, 240, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (10693) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [50, 372, 326, 5, 6, 373], ⟨areaIndex (3, 5, 7), true, ((mkRat (270469) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [51, 378, 327, 5, 46, 54], ⟨areaIndex (1, 5, 7), false, ((mkRat (769009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [51, 355, 16, 333, 344, 347, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (170927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [51, 355, 16, 333, 13, 376, 377], ⟨areaIndex (6, 8, 9), true, ((mkRat (133571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [366, 352, 12, 5, 4, 365], ⟨areaIndex (0, 4, 5), true, ((mkRat (21573) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [366, 352, 12, 5, 6, 16], ⟨areaIndex (0, 5, 7), true, ((mkRat (24977) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [366, 352, 12, 5, 7, 361], ⟨areaIndex (0, 5, 8), true, ((mkRat (77703) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [366, 352, 12, 5, 50, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (330219) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 7, true⟩, [366, 352, 12, 5, 359, 375, 332], ⟨areaIndex (5, 6, 7), true, ((mkRat (162083) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [366, 352, 12, 5, 13, 376, 381], ⟨areaIndex (5, 6, 8), true, ((mkRat (29091) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [53, 338, 13, 339, 16, 363, 43], ⟨areaIndex (6, 7, 9), true, ((mkRat (103119) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, false⟩, [54, 355, 354, 368, 0, 6], ⟨areaIndex (0, 3, 9), true, ((mkRat (384467) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [55, 37, 341, 368, 45, 47], ⟨areaIndex (0, 1, 9), false, ((mkRat (749971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 3, 5, true⟩, [55, 37, 341, 368, 356, 374], ⟨areaIndex (3, 5, 9), true, ((mkRat (157049) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [370, 357, 26, 20, 0, 364], ⟨areaIndex (0, 1, 6), true, ((mkRat (45383) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [370, 357, 26, 20, 21, 354], ⟨areaIndex (1, 6, 7), true, ((mkRat (16831) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [379, 386, 393, 25, 24, 349, 39], ⟨areaIndex (4, 6, 8), true, ((mkRat (159607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [385, 38, 358, 31, 4, 382], ⟨areaIndex (0, 4, 6), true, ((mkRat (32169) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 7, true⟩, [367, 388, 355, 357, 21, 393], ⟨areaIndex (1, 7, 9), true, ((mkRat (177431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 8, true⟩, [367, 388, 355, 357, 22, 362, 240], ⟨areaIndex (1, 8, 9), true, ((mkRat (48529) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [393, 392, 359], ⟨areaIndex (0, 1, 7), true, ((mkRat (510901) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [26, 392, 360], ⟨areaIndex (0, 1, 9), true, ((mkRat (53143) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [394, 395, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (103363) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [54, 20, 393], ⟨areaIndex (3, 6, 7), false, ((mkRat (102891) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [54, 355, 396], ⟨areaIndex (1, 3, 9), false, ((mkRat (480841) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 37, 380], ⟨areaIndex (3, 4, 8), true, ((mkRat (356927) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [37, 391, 40], ⟨areaIndex (3, 5, 8), true, ((mkRat (343049) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [38, 394, 387], ⟨areaIndex (4, 5, 8), true, ((mkRat (199031) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [20, 399, 26, 0, 402], ⟨areaIndex (0, 1, 6), true, ((mkRat (181781) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 9⟩), [21, 26, 20, 396, 402], ⟨areaIndex (1, 6, 7), true, ((mkRat (5267) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 8, 9⟩), [37, 356, 404, 368, 55], ⟨areaIndex (3, 5, 9), true, ((mkRat (78567) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 8, 9⟩), [240, 16, 398, 43, 369], ⟨areaIndex (0, 7, 8), true, ((mkRat (5697) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 9⟩), [355, 407, 21, 388, 401], ⟨areaIndex (1, 7, 9), true, ((mkRat (111) 625))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [37, 410, 368, 43, 371], ⟨areaIndex (3, 7, 9), true, ((mkRat (29441) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [17, 383, 28, 398, 18, 6, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (83303) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 361, 26, 7, 368, 13, 47], ⟨areaIndex (3, 6, 9), true, ((mkRat (31351) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [372, 13, 38, 7, 31, 384, 53], ⟨areaIndex (3, 5, 6), true, ((mkRat (147417) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [377, 0, 409, 20, 13, 21, 55], ⟨areaIndex (0, 6, 7), true, ((mkRat (20163) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [415, 368, 388, 0, 16, 20, 54], ⟨areaIndex (0, 6, 9), true, ((mkRat (15081) 100000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [409, 368, 43, 0, 16, 22, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (225419) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [7, 26, 37, 406, 417, 20, 366], ⟨areaIndex (1, 6, 8), true, ((mkRat (184333) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 43, 403, 16, 400, 411, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (17859) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [26, 406, 416], ⟨areaIndex (0, 1, 9), true, ((mkRat (425591) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [33, 4, 366], ⟨areaIndex (0, 4, 9), true, ((mkRat (86689) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [411, 51, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (292897) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [54, 20, 407], ⟨areaIndex (3, 6, 7), false, ((mkRat (514221) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [413, 20, 26], ⟨areaIndex (1, 3, 9), true, ((mkRat (68551) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [411, 54, 424], ⟨areaIndex (1, 7, 9), false, ((mkRat (157623) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [411, 54, 410], ⟨areaIndex (1, 3, 9), false, ((mkRat (480401) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [37, 55, 424], ⟨areaIndex (1, 8, 9), false, ((mkRat (410693) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [31, 414, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (333417) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 411, 419], ⟨areaIndex (3, 4, 7), true, ((mkRat (194677) 500000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [37, 408, 40], ⟨areaIndex (3, 5, 8), true, ((mkRat (171567) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [411, 413, 388], ⟨areaIndex (3, 6, 7), true, ((mkRat (188819) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [37, 413, 381], ⟨areaIndex (3, 6, 8), true, ((mkRat (191663) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [390, 26, 416, 406, 409, 240, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (107061) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [50, 428, 382, 5, 6, 429], ⟨areaIndex (3, 5, 7), true, ((mkRat (270547) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [51, 434, 383, 5, 46, 54], ⟨areaIndex (1, 5, 7), false, ((mkRat (153799) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [51, 411, 16, 389, 400, 403, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (17119) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [51, 411, 16, 389, 13, 432, 433], ⟨areaIndex (6, 8, 9), true, ((mkRat (66841) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [422, 408, 12, 5, 4, 421], ⟨areaIndex (0, 4, 5), true, ((mkRat (43181) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [422, 408, 12, 5, 6, 16], ⟨areaIndex (0, 5, 7), true, ((mkRat (124943) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [422, 408, 12, 5, 7, 417], ⟨areaIndex (0, 5, 8), true, ((mkRat (155559) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [422, 408, 12, 5, 50, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (330143) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 7, true⟩, [422, 408, 12, 5, 415, 431, 388], ⟨areaIndex (5, 6, 7), true, ((mkRat (40577) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [422, 408, 12, 5, 13, 432, 437], ⟨areaIndex (5, 6, 8), true, ((mkRat (2911) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [53, 394, 13, 395, 16, 419, 43], ⟨areaIndex (6, 7, 9), true, ((mkRat (103149) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, false⟩, [54, 411, 410, 424, 0, 6], ⟨areaIndex (0, 3, 9), true, ((mkRat (192383) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [55, 37, 397, 424, 45, 47], ⟨areaIndex (0, 1, 9), false, ((mkRat (374977) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 3, 5, true⟩, [55, 37, 397, 424, 412, 430], ⟨areaIndex (3, 5, 9), true, ((mkRat (157251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [426, 413, 26, 20, 0, 420], ⟨areaIndex (0, 1, 6), true, ((mkRat (91017) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [426, 413, 26, 20, 21, 410], ⟨areaIndex (1, 6, 7), true, ((mkRat (168731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [435, 442, 449, 25, 24, 405, 39], ⟨areaIndex (4, 6, 8), true, ((mkRat (31987) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [441, 38, 414, 31, 4, 438], ⟨areaIndex (0, 4, 6), true, ((mkRat (160907) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 7, true⟩, [423, 444, 411, 413, 21, 449], ⟨areaIndex (1, 7, 9), true, ((mkRat (177853) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 8, true⟩, [423, 444, 411, 413, 22, 418, 240], ⟨areaIndex (1, 8, 9), true, ((mkRat (121473) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [449, 448, 415], ⟨areaIndex (0, 1, 7), true, ((mkRat (512069) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [26, 448, 416], ⟨areaIndex (0, 1, 9), true, ((mkRat (106461) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [450, 451, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (206921) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [54, 20, 449], ⟨areaIndex (3, 6, 7), false, ((mkRat (257017) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [54, 411, 452], ⟨areaIndex (1, 3, 9), false, ((mkRat (120037) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 37, 436], ⟨areaIndex (3, 4, 8), true, ((mkRat (35719) 100000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [37, 447, 40], ⟨areaIndex (3, 5, 8), true, ((mkRat (343251) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [38, 450, 443], ⟨areaIndex (4, 5, 8), true, ((mkRat (79697) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [20, 455, 26, 0, 458], ⟨areaIndex (0, 1, 6), true, ((mkRat (182179) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 9⟩), [21, 26, 20, 452, 458], ⟨areaIndex (1, 6, 7), true, ((mkRat (168869) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 8, 9⟩), [37, 412, 460, 424, 55], ⟨areaIndex (3, 5, 9), true, ((mkRat (157299) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 8, 9⟩), [240, 16, 454, 43, 425], ⟨areaIndex (0, 7, 8), true, ((mkRat (91441) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 9⟩), [411, 463, 21, 444, 457], ⟨areaIndex (1, 7, 9), true, ((mkRat (177949) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [37, 466, 424, 43, 427], ⟨areaIndex (3, 7, 9), true, ((mkRat (117911) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [17, 439, 28, 454, 18, 6, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (33351) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 417, 26, 7, 424, 13, 47], ⟨areaIndex (3, 6, 9), true, ((mkRat (4901) 31250))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [428, 13, 38, 7, 31, 440, 53], ⟨areaIndex (3, 5, 6), true, ((mkRat (1843) 12500))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [433, 0, 465, 20, 13, 21, 55], ⟨areaIndex (0, 6, 7), true, ((mkRat (161447) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [471, 424, 444, 0, 16, 20, 54], ⟨areaIndex (0, 6, 9), true, ((mkRat (150921) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [465, 424, 43, 0, 16, 22, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (112853) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [7, 26, 37, 462, 473, 20, 422], ⟨areaIndex (1, 6, 8), true, ((mkRat (184527) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 43, 459, 16, 456, 467, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (178729) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [26, 462, 472], ⟨areaIndex (0, 1, 9), true, ((mkRat (4261) 10000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [33, 4, 422], ⟨areaIndex (0, 4, 9), true, ((mkRat (108429) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [467, 51, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (585647) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [54, 20, 463], ⟨areaIndex (3, 6, 7), false, ((mkRat (64237) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [469, 20, 26], ⟨areaIndex (1, 3, 9), true, ((mkRat (21427) 62500))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [467, 54, 480], ⟨areaIndex (1, 7, 9), false, ((mkRat (157511) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [467, 54, 466], ⟨areaIndex (1, 3, 9), false, ((mkRat (95981) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [37, 55, 480], ⟨areaIndex (1, 8, 9), false, ((mkRat (51327) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [31, 470, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (1042) 3125))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 467, 475], ⟨areaIndex (3, 4, 7), true, ((mkRat (9741) 25000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [37, 464, 40], ⟨areaIndex (3, 5, 8), true, ((mkRat (343299) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [467, 469, 444], ⟨areaIndex (3, 6, 7), true, ((mkRat (94473) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [37, 469, 437], ⟨areaIndex (3, 6, 8), true, ((mkRat (191757) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [446, 26, 472, 462, 465, 240, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (21427) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [50, 484, 438, 5, 6, 485], ⟨areaIndex (3, 5, 7), true, ((mkRat (27059) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [51, 490, 439, 5, 46, 54], ⟨areaIndex (1, 5, 7), false, ((mkRat (384493) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [51, 467, 16, 445, 456, 459, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (171337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [51, 467, 16, 445, 13, 488, 489], ⟨areaIndex (6, 8, 9), true, ((mkRat (26749) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [478, 464, 12, 5, 4, 477], ⟨areaIndex (0, 4, 5), true, ((mkRat (108001) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [478, 464, 12, 5, 6, 16], ⟨areaIndex (0, 5, 7), true, ((mkRat (62487) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [478, 464, 12, 5, 7, 473], ⟨areaIndex (0, 5, 8), true, ((mkRat (38911) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [478, 464, 12, 5, 50, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (660203) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 7, true⟩, [478, 464, 12, 5, 471, 487, 444], ⟨areaIndex (5, 6, 7), true, ((mkRat (40609) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [478, 464, 12, 5, 13, 488, 493], ⟨areaIndex (5, 6, 8), true, ((mkRat (145603) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [53, 450, 13, 451, 16, 475, 43], ⟨areaIndex (6, 7, 9), true, ((mkRat (20633) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, false⟩, [54, 467, 466, 480, 0, 6], ⟨areaIndex (0, 3, 9), true, ((mkRat (96233) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 3, 5, true⟩, [55, 37, 453, 480, 468, 486], ⟨areaIndex (3, 5, 9), true, ((mkRat (78683) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [482, 469, 26, 20, 0, 476], ⟨areaIndex (0, 1, 6), true, ((mkRat (182321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [482, 469, 26, 20, 21, 466], ⟨areaIndex (1, 6, 7), true, ((mkRat (168973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [491, 498, 504, 25, 24, 461, 39], ⟨areaIndex (4, 6, 8), true, ((mkRat (1281) 8000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [497, 38, 470, 31, 4, 494], ⟨areaIndex (0, 4, 6), true, ((mkRat (8047) 50000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 7, true⟩, [479, 500, 467, 469, 21, 504], ⟨areaIndex (1, 7, 9), true, ((mkRat (178091) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 8, true⟩, [479, 500, 467, 469, 22, 474, 240], ⟨areaIndex (1, 8, 9), true, ((mkRat (60779) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [504, 503, 471], ⟨areaIndex (0, 1, 7), true, ((mkRat (512741) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [26, 503, 472], ⟨areaIndex (0, 1, 9), true, ((mkRat (213121) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [505, 506, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (82813) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [54, 20, 504], ⟨areaIndex (3, 6, 7), false, ((mkRat (8028) 15625))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [54, 467, 507], ⟨areaIndex (1, 3, 9), false, ((mkRat (479763) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 37, 492], ⟨areaIndex (3, 4, 8), true, ((mkRat (357337) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [37, 502, 40], ⟨areaIndex (3, 5, 8), true, ((mkRat (171683) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [38, 505, 499], ⟨areaIndex (4, 5, 8), true, ((mkRat (49841) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [20, 510, 26, 0, 513], ⟨areaIndex (0, 1, 6), true, ((mkRat (91201) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 9⟩), [21, 26, 20, 507, 513], ⟨areaIndex (1, 6, 7), true, ((mkRat (169051) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 8, 9⟩), [37, 468, 515, 480, 55], ⟨areaIndex (3, 5, 9), true, ((mkRat (157393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 8, 9⟩), [240, 16, 509, 43, 481], ⟨areaIndex (0, 7, 8), true, ((mkRat (183211) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 9⟩), [467, 518, 21, 500, 512], ⟨areaIndex (1, 7, 9), true, ((mkRat (35629) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [37, 521, 480, 43, 483], ⟨areaIndex (3, 7, 9), true, ((mkRat (23599) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [17, 495, 28, 509, 18, 6, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (166841) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 473, 26, 7, 480, 13, 47], ⟨areaIndex (3, 6, 9), true, ((mkRat (251) 1600))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [484, 13, 38, 7, 31, 496, 53], ⟨areaIndex (3, 5, 6), true, ((mkRat (147453) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [489, 0, 520, 20, 13, 21, 55], ⟨areaIndex (0, 6, 7), true, ((mkRat (20191) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [526, 480, 500, 0, 16, 20, 54], ⟨areaIndex (0, 6, 9), true, ((mkRat (150983) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [520, 480, 43, 0, 16, 22, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (22587) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 43, 514, 16, 511, 522, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (22351) 125000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [26, 517, 527], ⟨areaIndex (0, 1, 9), true, ((mkRat (85277) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [33, 4, 478], ⟨areaIndex (0, 4, 9), true, ((mkRat (433863) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [522, 51, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (585563) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [54, 20, 518], ⟨areaIndex (3, 6, 7), false, ((mkRat (256857) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [524, 20, 26], ⟨areaIndex (1, 3, 9), true, ((mkRat (2743) 8000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [522, 54, 534], ⟨areaIndex (1, 7, 9), false, ((mkRat (62979) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [522, 54, 521], ⟨areaIndex (1, 3, 9), false, ((mkRat (3837) 8000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [37, 55, 534], ⟨areaIndex (1, 8, 9), false, ((mkRat (410573) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [31, 525, 38], ⟨areaIndex (3, 4, 5), true, ((mkRat (333453) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [33, 522, 529], ⟨areaIndex (3, 4, 7), true, ((mkRat (389803) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [37, 519, 40], ⟨areaIndex (3, 5, 8), true, ((mkRat (343393) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [522, 524, 500], ⟨areaIndex (3, 6, 7), true, ((mkRat (75607) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [50, 538, 494, 5, 6, 539], ⟨areaIndex (3, 5, 7), true, ((mkRat (54123) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [51, 542, 495, 5, 46, 54], ⟨areaIndex (1, 5, 7), false, ((mkRat (384491) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [51, 522, 16, 501, 511, 514, 39], ⟨areaIndex (4, 8, 9), true, ((mkRat (171421) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [532, 519, 12, 5, 4, 531], ⟨areaIndex (0, 4, 5), true, ((mkRat (27007) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [532, 519, 12, 5, 50, 33], ⟨areaIndex (3, 4, 5), false, ((mkRat (165039) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 7, true⟩, [532, 519, 12, 5, 526, 541, 500], ⟨areaIndex (5, 6, 7), true, ((mkRat (162507) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [53, 505, 13, 506, 16, 529, 43], ⟨areaIndex (6, 7, 9), true, ((mkRat (51587) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 3, 5, true⟩, [55, 37, 508, 534, 523, 540], ⟨areaIndex (3, 5, 9), true, ((mkRat (157431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [536, 524, 26, 20, 0, 530], ⟨areaIndex (0, 1, 6), true, ((mkRat (91241) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [536, 524, 26, 20, 21, 521], ⟨areaIndex (1, 6, 7), true, ((mkRat (16911) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [543, 547, 551, 25, 24, 516, 39], ⟨areaIndex (4, 6, 8), true, ((mkRat (160233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [546, 38, 525, 31, 4, 545], ⟨areaIndex (0, 4, 6), true, ((mkRat (503) 3125))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 7, true⟩, [533, 548, 522, 524, 21, 551], ⟨areaIndex (1, 7, 9), true, ((mkRat (7129) 40000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [551, 550, 526], ⟨areaIndex (0, 1, 7), true, ((mkRat (3207) 6250))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [26, 550, 527], ⟨areaIndex (0, 1, 9), true, ((mkRat (85293) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [552, 553, 13], ⟨areaIndex (0, 4, 8), true, ((mkRat (414193) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [54, 20, 551], ⟨areaIndex (3, 6, 7), false, ((mkRat (102731) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [54, 522, 554], ⟨areaIndex (1, 3, 9), false, ((mkRat (95909) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [33, 37, 544], ⟨areaIndex (3, 4, 8), true, ((mkRat (357421) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [37, 549, 40], ⟨areaIndex (3, 5, 8), true, ((mkRat (343431) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [20, 556, 26, 0, 559], ⟨areaIndex (0, 1, 6), true, ((mkRat (2852) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 9⟩), [21, 26, 20, 554, 559], ⟨areaIndex (1, 6, 7), true, ((mkRat (169153) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 8, 9⟩), [37, 523, 561, 534, 55], ⟨areaIndex (3, 5, 9), true, ((mkRat (78723) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 8, 9⟩), [240, 16, 555, 43, 535], ⟨areaIndex (0, 7, 8), true, ((mkRat (45849) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 9⟩), [522, 563, 21, 548, 558], ⟨areaIndex (1, 7, 9), true, ((mkRat (35651) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [37, 566, 534, 43, 537], ⟨areaIndex (3, 7, 9), true, ((mkRat (59021) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [20, 528, 26, 7, 534, 13, 47], ⟨areaIndex (3, 6, 9), true, ((mkRat (156899) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [565, 534, 43, 0, 16, 22, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (112981) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [7, 26, 37, 562, 569, 20, 532], ⟨areaIndex (1, 6, 8), true, ((mkRat (23087) 125000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [4, 43, 560, 16, 557, 567, 52], ⟨areaIndex (4, 7, 9), true, ((mkRat (178853) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [570, 562, 13], ⟨areaIndex (0, 1, 8), true, ((mkRat (7191) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [567, 51, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (146379) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [54, 20, 563], ⟨areaIndex (3, 6, 7), false, ((mkRat (128403) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [568, 20, 26], ⟨areaIndex (1, 3, 9), true, ((mkRat (342899) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [567, 54, 566], ⟨areaIndex (1, 3, 9), false, ((mkRat (119867) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [567, 568, 548], ⟨areaIndex (3, 6, 7), true, ((mkRat (75623) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [573, 564, 12, 5, 573], ⟨areaIndex (0, 3, 5), false, ((mkRat (33507) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [573, 564, 12, 5, 6, 16], ⟨areaIndex (0, 5, 7), true, ((mkRat (62501) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [53, 552, 13, 553, 16, 571, 43], ⟨areaIndex (6, 7, 9), true, ((mkRat (5159) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [576, 568, 26, 20, 21, 566], ⟨areaIndex (1, 6, 7), true, ((mkRat (84593) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 7, true⟩, [574, 580, 567, 568, 21, 581], ⟨areaIndex (1, 7, 9), true, ((mkRat (178301) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 572 (0, 1, 8) false, [((mkRat (-7191) 15625), []), (1, [0, 10])]⟩,
    ⟨.endpoint 21 (1, 3, 7) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 577 (3, 6, 7) false, [((mkRat (-75623) 200000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 37 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 38 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 578 (0, 3, 5) true, [((mkRat (33507) 100000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 579 (0, 5, 7) true, [((mkRat (-62501) 500000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 16 (0, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 20 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 581 (1, 6, 7) true, [((mkRat (-84593) 500000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 575 (1, 3, 9) true, [((mkRat (-342899) 1000000), []), (-1, [0]), (1, [0, 12]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.endpoint 582 (1, 7, 9) false, [((mkRat (-178301) 1000000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 5 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.relation (.quad (2, 3, 4, 5) [6] false), [((mkRat (551) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 3]), (1, [3, 5]), (-1, [4])]⟩],
    [⟨0, 0, true, ((mkRat (522911) 1000000))⟩,
    ⟨1, 8, true, ((mkRat (100581) 125000))⟩,
    ⟨2, 6, false, ((mkRat (512591) 1000000))⟩,
    ⟨3, 12, false, ((mkRat (26301) 31250))⟩,
    ⟨4, 6, true, ((mkRat (32027) 125000))⟩,
    ⟨5, 5, false, ((mkRat (447441) 1000000))⟩,
    ⟨6, 4, true, ((mkRat (125447) 500000))⟩,
    ⟨7, 12, true, ((mkRat (573553) 1000000))⟩,
    ⟨8, 7, true, ((mkRat (401363) 1000000))⟩,
    ⟨9, 7, false, ((mkRat (719117) 1000000))⟩,
    ⟨10, 13, true, ((mkRat (513541) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (44157) 62500))⟩,
    ⟨3, 12, false, ((mkRat (210349) 250000))⟩,
    ⟨4, 6, true, ((mkRat (256651) 1000000))⟩,
    ⟨12, 5, true, ((mkRat (59591) 500000))⟩,
    ⟨6, 4, true, ((mkRat (250989) 1000000))⟩,
    ⟨7, 12, true, ((mkRat (575169) 1000000))⟩,
    ⟨10, 13, true, ((mkRat (12841) 25000))⟩,
    ⟨11, 13, false, ((mkRat (353247) 500000))⟩,
    ⟨13, 4, false, ((mkRat (301833) 500000))⟩,
    ⟨3, 12, false, ((mkRat (420691) 500000))⟩,
    ⟨4, 6, true, ((mkRat (256699) 1000000))⟩,
    ⟨12, 5, true, ((mkRat (14899) 125000))⟩,
    ⟨5, 5, false, ((mkRat (223713) 500000))⟩,
    ⟨7, 12, true, ((mkRat (28763) 50000))⟩],
    [((mkRat (522911) 1000000), (mkRat (11139) 12500)), ((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (250989) 1000000), (mkRat (301833) 500000)), ((mkRat (14899) 125000), (mkRat (223713) 500000)), ((mkRat (256699) 1000000), (mkRat (512591) 1000000)), ((mkRat (401363) 1000000), (mkRat (719117) 1000000)), ((mkRat (100581) 125000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (28763) 50000), (mkRat (420691) 500000)), ((mkRat (12841) 25000), (mkRat (353247) 500000))]⟩⟩

def bittt_node_rpmpmmpppmmmmpppEnd : WeightedLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-152979268949) 500000000000)),
    .box (0, 3, 9) true ((mkRat (-89260074849) 250000000000)),
    .box (0, 4, 5) false ((mkRat (-9290691057) 125000000000)),
    .box (0, 4, 6) false ((mkRat (6810008187) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-37038135383) 125000000000)),
    .box (1, 2, 9) true ((mkRat (-110153571) 625000000)),
    .box (1, 3, 9) true ((mkRat (-701928737) 25000000000)),
    .box (1, 5, 7) true ((mkRat (-64936385187) 500000000000)),
    .box (1, 5, 8) true ((mkRat (-1108709999) 7812500000)),
    .box (1, 5, 9) true ((mkRat (-684189219) 25000000000)),
    .box (1, 6, 8) true ((mkRat (35602163121) 500000000000)),
    .box (1, 7, 9) false ((mkRat (628248351) 25000000000)),
    .box (1, 8, 9) false ((mkRat (-65841498903) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (380954971) 6250000000)),
    .box (2, 5, 7) false ((mkRat (13794176969) 250000000000)),
    .box (2, 5, 9) false ((mkRat (3223082607) 50000000000)),
    .box (2, 6, 7) false ((mkRat (-11103578617) 100000000000)),
    .box (2, 6, 8) false ((mkRat (-1691152031) 125000000000)),
    .box (2, 6, 9) false ((mkRat (1635633003) 50000000000)),
    .box (3, 4, 5) true ((mkRat (-9541284879) 200000000000)),
    .box (3, 5, 8) false ((mkRat (-8676447839) 50000000000)),
    .box (3, 5, 9) false ((mkRat (-8248820731) 500000000000)),
    .box (3, 6, 8) false ((mkRat (-125290331013) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (33374537719) 500000000000)),
    .box (4, 5, 7) true ((mkRat (-3686790819) 20000000000)),
    .box (4, 5, 9) true ((mkRat (116842321) 62500000000)),
    .box (4, 6, 7) true ((mkRat (-91364118611) 1000000000000)),
    .box (4, 6, 9) true ((mkRat (66280040891) 1000000000000)),
    .box (6, 8, 9) false ((mkRat (19938021031) 250000000000)),
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), false)⟩ 3 7 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), false)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 8), [], 2, ((2, 5, 8), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(3, 5, 6), [], 1, ((1, 5, 6), true)⟩ 4 1 true,
    .support ⟨(5, 7, 8), [], 0, ((0, 5, 8), true)⟩ 0 2 true,
    .support ⟨(7, 8, 9), [], 0, ((0, 8, 9), false)⟩ 0 2 true,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (42706085981) 62500000000))], ⟨[(.floor (0, 1, 3) false, ((mkRat (522911) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (131244908979) 1000000000000))),
    (.floor (0, 1, 6) false, ((mkRat (134230730789) 1000000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (115813855629) 125000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 8) true, ((mkRat (377214745741) 500000000000))),
    (.floor (0, 3, 9) true, ((mkRat (89260074849) 250000000000))),
    (.floor (0, 4, 7) false, ((mkRat (57142138629) 125000000000))),
    (.cost (0, 4, 8) false [6], ((mkRat (279) 1000))),
    (.floor (0, 4, 9) false, ((mkRat (37038135383) 125000000000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (937057247) 6250000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .box, ((mkRat (124077321) 156250000))),
    (.cap (0, 1, 3) false .box, ((mkRat (11139) 12500))),
    (.cap (0, 1, 7) false .box, ((mkRat (11139) 12500))),
    (.cap (0, 1, 8) false .box, ((mkRat (9803645541) 12500000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (4686077049) 6250000000))),
    (.cap (0, 2, 7) true .box, ((mkRat (4901839479) 6250000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989109616551) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (99518918583) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (14702797191) 15625000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (916685858551) 1000000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (784294332677) 1000000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (155153) 200000))),
    (.cap (1, 3, 8) true .box, ((mkRat (422733163963) 500000000000))),
    (.cap (1, 3, 9) true .box, ((mkRat (133936700407) 250000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (83693620081) 125000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (138961698379) 200000000000))),
    (.cap (3, 6, 7) false .box, ((mkRat (115325380053) 200000000000))),
    (.cap (4, 5, 8) true .box, ((mkRat (42706085981) 62500000000)))], #[⟨.relation (.fan (0, 1, 9) 6), [28, 3, 16], ⟨areaIndex (0, 1, 9), true, ((mkRat (32023) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [54, 39, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (76269) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [6, 14, 7, 13, 66], ⟨areaIndex (0, 4, 5), true, ((mkRat (93191) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [8, 14, 7, 18, 66], ⟨areaIndex (0, 5, 7), true, ((mkRat (23991) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 7, 8, 9⟩), [9, 18, 10, 17, 54], ⟨areaIndex (0, 8, 9), true, ((mkRat (16229) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [22, 65, 28, 0, 60], ⟨areaIndex (0, 1, 6), true, ((mkRat (3659) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [21, 29, 23, 26, 59], ⟨areaIndex (1, 4, 7), true, ((mkRat (26757) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 2, 7, 8⟩), [31, 24, 38, 19, 58], ⟨areaIndex (2, 3, 8), true, ((mkRat (101171) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 7, 8, 9⟩), [38, 25, 40, 23, 59], ⟨areaIndex (3, 7, 9), true, ((mkRat (26757) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [34, 67, 41, 6, 61], ⟨areaIndex (0, 4, 6), true, ((mkRat (7729) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [38, 11, 42, 8, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (154079) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [38, 71, 42, 23, 62], ⟨areaIndex (1, 7, 8), true, ((mkRat (107217) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 7 8), [38, 2, 76, 7, 24, 68, 58], ⟨areaIndex (0, 5, 8), true, ((mkRat (135899) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [22, 69, 28, 9, 25, 15, 50], ⟨areaIndex (3, 6, 9), true, ((mkRat (137937) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [33, 15, 41, 9, 34, 77, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (4333) 31250))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [44, 0, 75, 22, 15, 23, 59], ⟨areaIndex (0, 6, 7), true, ((mkRat (75403) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [80, 25, 45, 0, 18, 22, 58], ⟨areaIndex (0, 6, 9), true, ((mkRat (128073) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [75, 25, 46, 0, 18, 24, 58], ⟨areaIndex (0, 8, 9), true, ((mkRat (201299) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 7 9), [8, 28, 73, 70, 18, 22, 66], ⟨areaIndex (1, 6, 7), true, ((mkRat (36407) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [9, 28, 40, 70, 82, 22, 66], ⟨areaIndex (1, 6, 8), true, ((mkRat (167981) 1000000))⟩⟩,
    ⟨.relation (.six 3 7 0 1 6 8), [70, 38, 84, 8, 15, 23, 63], ⟨areaIndex (0, 1, 8), true, ((mkRat (337709) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 0 3 7 9), [73, 12, 18, 35, 10, 42, 54], ⟨areaIndex (4, 8, 9), true, ((mkRat (111803) 1000000))⟩⟩,
    ⟨.relation (.six 4 8 1 3 6 7), [22, 42, 37, 26, 83, 35, 58], ⟨areaIndex (4, 6, 8), true, ((mkRat (9697) 100000))⟩⟩,
    ⟨.relation (.six 6 9 1 3 7 8), [38, 28, 76, 78, 24, 45, 58], ⟨areaIndex (6, 8, 9), true, ((mkRat (11341) 100000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 46, 24, 18, 85, 73, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (79341) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [84, 70, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (407341) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [28, 70, 81], ⟨areaIndex (0, 1, 9), true, ((mkRat (367433) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 6, 66], ⟨areaIndex (0, 4, 9), true, ((mkRat (204679) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [73, 54, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (149031) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [87, 74, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (6891) 20000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [58, 22, 83], ⟨areaIndex (3, 6, 7), false, ((mkRat (537137) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [78, 22, 28], ⟨areaIndex (1, 3, 9), true, ((mkRat (323937) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [73, 58, 89], ⟨areaIndex (1, 3, 9), false, ((mkRat (102011) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [34, 79, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (20291) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [36, 40, 86], ⟨areaIndex (3, 4, 8), true, ((mkRat (297803) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 78, 88], ⟨areaIndex (3, 6, 8), true, ((mkRat (344347) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [47, 20, 5, 2, 10, 96, 32], ⟨areaIndex (3, 5, 9), true, ((mkRat (150969) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 7, 9, true⟩, [50, 84, 15, 70, 18, 89, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (25197) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [51, 28, 81, 70, 75, 76, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (25751) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 1, 8, true⟩, [54, 73, 18, 10, 90, 24, 76], ⟨areaIndex (1, 8, 9), true, ((mkRat (108053) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 73, 18, 10, 94, 99, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (150739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 73, 18, 10, 15, 100, 103], ⟨areaIndex (6, 8, 9), true, ((mkRat (63423) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [93, 101, 14, 7, 6, 92], ⟨areaIndex (0, 4, 5), true, ((mkRat (41681) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [93, 101, 14, 7, 53, 36], ⟨areaIndex (3, 4, 5), false, ((mkRat (10406) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 3, 7, false⟩, [59, 40, 104, 96, 23, 38], ⟨areaIndex (3, 7, 9), true, ((mkRat (111971) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [97, 78, 28, 22, 0, 91], ⟨areaIndex (0, 1, 6), true, ((mkRat (162339) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [97, 78, 28, 22, 23, 89], ⟨areaIndex (1, 6, 7), true, ((mkRat (9717) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 4, 8, true⟩, [97, 78, 28, 22, 26, 99, 105], ⟨areaIndex (4, 6, 8), true, ((mkRat (14087) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [108, 41, 79, 34, 6, 107], ⟨areaIndex (0, 4, 6), true, ((mkRat (158483) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 7, true⟩, [95, 102, 109, 78, 23, 111], ⟨areaIndex (1, 7, 9), true, ((mkRat (162631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 8, true⟩, [95, 102, 109, 78, 24, 84, 76], ⟨areaIndex (1, 8, 9), true, ((mkRat (229987) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [84, 110, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (10583) 25000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [28, 110, 81], ⟨areaIndex (0, 1, 9), true, ((mkRat (95853) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [54, 109, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (591181) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [112, 113, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (392353) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [58, 22, 111], ⟨areaIndex (3, 6, 7), false, ((mkRat (527293) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [58, 109, 114], ⟨areaIndex (1, 3, 9), false, ((mkRat (501163) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 40, 105], ⟨areaIndex (3, 4, 8), true, ((mkRat (336739) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [7, 117, 0, 14, 118], ⟨areaIndex (0, 1, 5), true, ((mkRat (5703) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [6, 14, 7, 92, 118], ⟨areaIndex (0, 4, 5), true, ((mkRat (52537) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [9, 14, 7, 82, 118], ⟨areaIndex (0, 5, 8), true, ((mkRat (150347) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [22, 117, 28, 0, 121], ⟨areaIndex (0, 1, 6), true, ((mkRat (21023) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [21, 76, 23, 26, 59], ⟨areaIndex (1, 4, 7), true, ((mkRat (2793) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 9⟩), [23, 28, 22, 114, 121], ⟨areaIndex (1, 6, 7), true, ((mkRat (158963) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 9⟩), [109, 0, 96, 8, 58], ⟨areaIndex (0, 3, 9), true, ((mkRat (365269) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [34, 124, 41, 6, 108], ⟨areaIndex (0, 4, 6), true, ((mkRat (79363) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [38, 80, 8, 103, 120], ⟨areaIndex (0, 7, 8), true, ((mkRat (162167) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [38, 127, 42, 23, 62], ⟨areaIndex (1, 7, 8), true, ((mkRat (21569) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [22, 82, 28, 9, 96, 15, 50], ⟨areaIndex (3, 6, 9), true, ((mkRat (7587) 50000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [98, 15, 41, 9, 34, 125, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (145783) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [103, 0, 131, 22, 15, 23, 59], ⟨areaIndex (0, 6, 7), true, ((mkRat (157883) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [135, 96, 102, 0, 18, 22, 58], ⟨areaIndex (0, 6, 9), true, ((mkRat (145013) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [131, 96, 46, 0, 18, 24, 58], ⟨areaIndex (0, 8, 9), true, ((mkRat (213601) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [9, 28, 40, 126, 137, 22, 118], ⟨areaIndex (1, 6, 8), true, ((mkRat (8937) 50000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 46, 24, 18, 116, 109, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (170643) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 46, 122, 18, 119, 109, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (85769) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [28, 126, 136], ⟨areaIndex (0, 1, 9), true, ((mkRat (406197) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 6, 118], ⟨areaIndex (0, 4, 9), true, ((mkRat (428329) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [112, 130, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (98149) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [58, 22, 128], ⟨areaIndex (3, 6, 7), false, ((mkRat (261901) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [133, 22, 28], ⟨areaIndex (1, 3, 9), true, ((mkRat (16887) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [109, 58, 139], ⟨areaIndex (1, 3, 9), false, ((mkRat (493151) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 59, 145], ⟨areaIndex (1, 8, 9), false, ((mkRat (414727) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [34, 134, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (331783) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 133, 106], ⟨areaIndex (3, 6, 8), true, ((mkRat (185793) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [47, 20, 5, 123, 129, 145, 32], ⟨areaIndex (3, 5, 9), true, ((mkRat (153549) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 1), 6, 4, 8, true⟩, [49, 128, 135, 126, 143, 26, 42], ⟨areaIndex (4, 6, 8), true, ((mkRat (146443) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [51, 28, 136, 126, 131, 132, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (2089) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 109, 18, 129, 143, 122, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (81803) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 109, 18, 129, 15, 149, 152], ⟨areaIndex (6, 8, 9), true, ((mkRat (26159) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [118, 150, 14, 7, 6, 142], ⟨areaIndex (0, 4, 5), true, ((mkRat (53283) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [118, 150, 14, 7, 53, 36], ⟨areaIndex (3, 4, 5), false, ((mkRat (331641) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [118, 150, 14, 7, 15, 149, 154], ⟨areaIndex (5, 6, 8), true, ((mkRat (14277) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [57, 151, 15, 130, 18, 140, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (12789) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 3, 7, false⟩, [59, 40, 115, 145, 23, 38], ⟨areaIndex (3, 7, 9), true, ((mkRat (113489) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [146, 133, 28, 22, 0, 141], ⟨areaIndex (0, 1, 6), true, ((mkRat (87607) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [146, 133, 28, 22, 23, 139], ⟨areaIndex (1, 6, 7), true, ((mkRat (163057) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 4, 8, true⟩, [146, 133, 28, 22, 26, 122, 153], ⟨areaIndex (4, 6, 8), true, ((mkRat (3807) 25000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [156, 41, 134, 34, 6, 155], ⟨areaIndex (0, 4, 6), true, ((mkRat (159791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 7, true⟩, [144, 158, 159, 133, 23, 161], ⟨areaIndex (1, 7, 9), true, ((mkRat (42721) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [161, 160, 135], ⟨areaIndex (0, 1, 7), true, ((mkRat (248077) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [138, 160, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (223477) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [28, 160, 136], ⟨areaIndex (0, 1, 9), true, ((mkRat (413227) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 7) 9), [54, 159, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (589663) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [162, 163, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (405071) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [58, 22, 161], ⟨areaIndex (3, 6, 7), false, ((mkRat (129927) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [58, 159, 164], ⟨areaIndex (1, 3, 9), false, ((mkRat (7678) 15625))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [58, 159, 145], ⟨areaIndex (1, 7, 9), false, ((mkRat (40567) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 40, 153], ⟨areaIndex (3, 4, 8), true, ((mkRat (174803) 500000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 162, 157], ⟨areaIndex (4, 5, 8), true, ((mkRat (7761) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [7, 167, 0, 14, 168], ⟨areaIndex (0, 1, 5), true, ((mkRat (29529) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [6, 14, 7, 142, 168], ⟨areaIndex (0, 4, 5), true, ((mkRat (213681) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [8, 14, 7, 18, 168], ⟨areaIndex (0, 5, 7), true, ((mkRat (124123) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 8, 9⟩), [9, 14, 7, 137, 168], ⟨areaIndex (0, 5, 8), true, ((mkRat (6107) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [22, 167, 28, 0, 171], ⟨areaIndex (0, 1, 6), true, ((mkRat (177171) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [21, 132, 23, 26, 59], ⟨areaIndex (1, 4, 7), true, ((mkRat (111927) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 9⟩), [23, 28, 22, 164, 171], ⟨areaIndex (1, 6, 7), true, ((mkRat (81843) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 7, 9⟩), [159, 0, 145, 8, 58], ⟨areaIndex (0, 3, 9), true, ((mkRat (4733) 12500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [34, 176, 41, 6, 156], ⟨areaIndex (0, 4, 6), true, ((mkRat (39967) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 8, 9⟩), [132, 18, 165, 46, 172], ⟨areaIndex (0, 7, 8), true, ((mkRat (173083) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [38, 180, 42, 23, 62], ⟨areaIndex (1, 7, 8), true, ((mkRat (107873) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 9⟩), [159, 181, 23, 158, 170], ⟨areaIndex (1, 7, 9), true, ((mkRat (10773) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [40, 186, 145, 46, 147], ⟨areaIndex (3, 7, 9), true, ((mkRat (28597) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [19, 177, 30, 165, 20, 8, 52], ⟨areaIndex (1, 3, 5), true, ((mkRat (164853) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [22, 137, 28, 9, 145, 15, 50], ⟨areaIndex (3, 6, 9), true, ((mkRat (38709) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [148, 15, 41, 9, 34, 178, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (18363) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [152, 0, 184, 22, 15, 23, 59], ⟨areaIndex (0, 6, 7), true, ((mkRat (79989) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [191, 145, 158, 0, 18, 22, 58], ⟨areaIndex (0, 6, 9), true, ((mkRat (149761) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [184, 145, 46, 0, 18, 24, 58], ⟨areaIndex (0, 8, 9), true, ((mkRat (221239) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [9, 28, 40, 179, 193, 22, 168], ⟨areaIndex (1, 6, 8), true, ((mkRat (90911) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 46, 24, 18, 166, 187, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (43651) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 46, 173, 18, 169, 187, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (43841) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [28, 179, 192], ⟨areaIndex (0, 1, 9), true, ((mkRat (104983) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 6, 168], ⟨areaIndex (0, 4, 9), true, ((mkRat (429847) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [187, 54, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (147191) 250000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 8)), [162, 183, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (101287) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [58, 22, 181], ⟨areaIndex (3, 6, 7), false, ((mkRat (519079) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [189, 22, 28], ⟨areaIndex (1, 3, 9), true, ((mkRat (85209) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [187, 58, 202], ⟨areaIndex (1, 7, 9), false, ((mkRat (320541) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [187, 58, 195], ⟨areaIndex (1, 3, 9), false, ((mkRat (486773) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 59, 202], ⟨areaIndex (1, 8, 9), false, ((mkRat (411631) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [34, 190, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (41613) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 187, 196], ⟨areaIndex (3, 4, 7), true, ((mkRat (11961) 31250))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [187, 189, 158], ⟨areaIndex (3, 6, 7), true, ((mkRat (23221) 62500))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 189, 154], ⟨areaIndex (3, 6, 8), true, ((mkRat (378631) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [47, 20, 5, 175, 182, 202, 32], ⟨areaIndex (3, 5, 9), true, ((mkRat (155477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 7, 9, true⟩, [50, 194, 15, 179, 18, 195, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (25669) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [51, 28, 192, 179, 184, 185, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (6619) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [53, 206, 176, 7, 8, 207], ⟨areaIndex (3, 5, 7), true, ((mkRat (134783) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [54, 213, 177, 7, 49, 58], ⟨areaIndex (1, 5, 7), false, ((mkRat (769043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 187, 18, 182, 200, 173, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (83911) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 187, 18, 182, 15, 209, 212], ⟨areaIndex (6, 8, 9), true, ((mkRat (66251) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [199, 210, 14, 7, 6, 198], ⟨areaIndex (0, 4, 5), true, ((mkRat (214247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [199, 210, 14, 7, 8, 18], ⟨areaIndex (0, 5, 7), true, ((mkRat (15539) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [199, 210, 14, 7, 9, 193], ⟨areaIndex (0, 5, 8), true, ((mkRat (77057) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [199, 210, 14, 7, 53, 36], ⟨areaIndex (3, 4, 5), false, ((mkRat (82743) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 7, true⟩, [199, 210, 14, 7, 191, 208, 211], ⟨areaIndex (5, 6, 7), true, ((mkRat (40069) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [199, 210, 14, 7, 15, 209, 216], ⟨areaIndex (5, 6, 8), true, ((mkRat (144357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [57, 162, 15, 183, 18, 196, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (51383) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, false⟩, [58, 187, 195, 202, 0, 8], ⟨areaIndex (0, 3, 9), true, ((mkRat (5969) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [204, 189, 28, 22, 0, 197], ⟨areaIndex (0, 1, 6), true, ((mkRat (90067) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [204, 189, 28, 22, 23, 195], ⟨areaIndex (1, 6, 7), true, ((mkRat (3319) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [214, 221, 226, 27, 26, 174, 42], ⟨areaIndex (4, 6, 8), true, ((mkRat (39167) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [220, 41, 190, 34, 6, 217], ⟨areaIndex (0, 4, 6), true, ((mkRat (160271) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 8, true⟩, [201, 223, 187, 189, 24, 194, 185], ⟨areaIndex (1, 8, 9), true, ((mkRat (15013) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [226, 225, 191], ⟨areaIndex (0, 1, 7), true, ((mkRat (253031) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [194, 225, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (113739) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [28, 225, 192], ⟨areaIndex (0, 1, 9), true, ((mkRat (84579) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [227, 228, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (409939) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [58, 22, 226], ⟨areaIndex (3, 6, 7), false, ((mkRat (103363) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 40, 215], ⟨areaIndex (3, 4, 8), true, ((mkRat (176911) 500000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [40, 210, 43], ⟨areaIndex (3, 5, 8), true, ((mkRat (341477) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 227, 222], ⟨areaIndex (4, 5, 8), true, ((mkRat (15761) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [7, 232, 0, 14, 199], ⟨areaIndex (0, 1, 5), true, ((mkRat (149397) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [22, 232, 28, 0, 204], ⟨areaIndex (0, 1, 6), true, ((mkRat (1807) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [21, 185, 23, 26, 59], ⟨areaIndex (1, 4, 7), true, ((mkRat (1749) 15625))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 8, 9⟩), [40, 188, 236, 202, 59], ⟨areaIndex (3, 5, 9), true, ((mkRat (77897) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 8, 9⟩), [185, 18, 230, 46, 203], ⟨areaIndex (0, 7, 8), true, ((mkRat (178123) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [38, 240, 42, 23, 62], ⟨areaIndex (1, 7, 8), true, ((mkRat (53937) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 9⟩), [187, 226, 23, 223, 234], ⟨areaIndex (1, 7, 9), true, ((mkRat (21841) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [40, 244, 202, 46, 205], ⟨areaIndex (3, 7, 9), true, ((mkRat (116481) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [19, 218, 30, 230, 20, 8, 52], ⟨areaIndex (1, 3, 5), true, ((mkRat (10379) 62500))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [22, 193, 28, 9, 202, 15, 50], ⟨areaIndex (3, 6, 9), true, ((mkRat (39027) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [206, 15, 41, 9, 34, 219, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (18401) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [212, 0, 242, 22, 15, 23, 59], ⟨areaIndex (0, 6, 7), true, ((mkRat (20179) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [249, 202, 223, 0, 18, 22, 58], ⟨areaIndex (0, 6, 9), true, ((mkRat (30269) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [242, 202, 46, 0, 18, 24, 58], ⟨areaIndex (0, 8, 9), true, ((mkRat (14009) 62500))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [9, 28, 40, 239, 251, 22, 199], ⟨areaIndex (1, 6, 8), true, ((mkRat (45779) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 46, 24, 18, 231, 245, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (44147) 250000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 46, 235, 18, 233, 245, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (44321) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [28, 239, 250], ⟨areaIndex (0, 1, 9), true, ((mkRat (85009) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 6, 199], ⟨areaIndex (0, 4, 9), true, ((mkRat (215373) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [245, 54, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (586671) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [247, 22, 28], ⟨areaIndex (1, 3, 9), true, ((mkRat (85527) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [245, 58, 258], ⟨areaIndex (1, 7, 9), false, ((mkRat (39647) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [245, 58, 253], ⟨areaIndex (1, 3, 9), false, ((mkRat (60337) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 59, 258], ⟨areaIndex (1, 8, 9), false, ((mkRat (410359) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [34, 248, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (41651) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 245, 254], ⟨areaIndex (3, 4, 7), true, ((mkRat (77353) 200000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [40, 241, 43], ⟨areaIndex (3, 5, 8), true, ((mkRat (170897) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [245, 247, 223], ⟨areaIndex (3, 6, 7), true, ((mkRat (75071) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 247, 216], ⟨areaIndex (3, 6, 8), true, ((mkRat (38161) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [47, 20, 5, 238, 224, 258, 32], ⟨areaIndex (3, 5, 9), true, ((mkRat (78011) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 7, 9, true⟩, [50, 252, 15, 239, 18, 253, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (102911) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [51, 28, 250, 239, 242, 243, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (333) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [53, 262, 217, 7, 8, 263], ⟨areaIndex (3, 5, 7), true, ((mkRat (270157) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [54, 270, 218, 7, 49, 58], ⟨areaIndex (1, 5, 7), false, ((mkRat (153803) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 245, 18, 224, 233, 235, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (42459) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 245, 18, 224, 15, 266, 269], ⟨areaIndex (6, 8, 9), true, ((mkRat (133219) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [257, 267, 14, 7, 6, 256], ⟨areaIndex (0, 4, 5), true, ((mkRat (107577) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [257, 267, 14, 7, 8, 18], ⟨areaIndex (0, 5, 7), true, ((mkRat (31189) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [257, 267, 14, 7, 9, 251], ⟨areaIndex (0, 5, 8), true, ((mkRat (38781) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [257, 267, 14, 7, 53, 36], ⟨areaIndex (3, 4, 5), false, ((mkRat (660777) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 7, true⟩, [257, 267, 14, 7, 249, 265, 268], ⟨areaIndex (5, 6, 7), true, ((mkRat (80831) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [257, 267, 14, 7, 15, 266, 273], ⟨areaIndex (5, 6, 8), true, ((mkRat (72563) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [57, 227, 15, 228, 18, 254, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (51497) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, false⟩, [58, 245, 253, 258, 0, 8], ⟨areaIndex (0, 3, 9), true, ((mkRat (76913) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 3, 5, true⟩, [59, 40, 229, 258, 246, 264], ⟨areaIndex (3, 5, 9), true, ((mkRat (156569) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [260, 247, 28, 22, 0, 255], ⟨areaIndex (0, 1, 6), true, ((mkRat (2283) 12500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [260, 247, 28, 22, 23, 253], ⟨areaIndex (1, 6, 7), true, ((mkRat (83867) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [271, 278, 284, 27, 26, 237, 42], ⟨areaIndex (4, 6, 8), true, ((mkRat (79329) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [277, 41, 248, 34, 6, 274], ⟨areaIndex (0, 4, 6), true, ((mkRat (160681) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 8, true⟩, [234, 280, 245, 247, 24, 252, 243], ⟨areaIndex (1, 8, 9), true, ((mkRat (120819) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [284, 283, 249], ⟨areaIndex (0, 1, 7), true, ((mkRat (255903) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [252, 283, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (114689) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [28, 283, 250], ⟨areaIndex (0, 1, 9), true, ((mkRat (85397) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [285, 286, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (412339) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [58, 22, 284], ⟨areaIndex (3, 6, 7), false, ((mkRat (515031) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 40, 272], ⟨areaIndex (3, 4, 8), true, ((mkRat (88959) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [40, 282, 43], ⟨areaIndex (3, 5, 8), true, ((mkRat (342569) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 285, 279], ⟨areaIndex (4, 5, 8), true, ((mkRat (24799) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [22, 290, 28, 0, 260], ⟨areaIndex (0, 1, 6), true, ((mkRat (91507) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 8, 9⟩), [40, 246, 294, 258, 59], ⟨areaIndex (3, 5, 9), true, ((mkRat (156883) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 8, 9⟩), [243, 18, 288, 46, 259], ⟨areaIndex (0, 7, 8), true, ((mkRat (181697) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 9⟩), [245, 284, 23, 280, 292], ⟨areaIndex (1, 7, 9), true, ((mkRat (88359) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [40, 299, 258, 46, 261], ⟨areaIndex (3, 7, 9), true, ((mkRat (117581) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [19, 275, 30, 288, 20, 8, 52], ⟨areaIndex (1, 3, 5), true, ((mkRat (16683) 100000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [22, 251, 28, 9, 258, 15, 50], ⟨areaIndex (3, 6, 9), true, ((mkRat (39151) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [262, 15, 41, 9, 34, 276, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (36841) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [269, 0, 298, 22, 15, 23, 59], ⟨areaIndex (0, 6, 7), true, ((mkRat (162231) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [304, 258, 280, 0, 18, 22, 58], ⟨areaIndex (0, 6, 9), true, ((mkRat (30423) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [298, 258, 46, 0, 18, 24, 58], ⟨areaIndex (0, 8, 9), true, ((mkRat (56503) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [9, 28, 40, 296, 306, 22, 257], ⟨areaIndex (1, 6, 8), true, ((mkRat (11527) 62500))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 46, 24, 18, 289, 300, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (35519) 200000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 46, 293, 18, 291, 300, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (89131) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [28, 296, 305], ⟨areaIndex (0, 1, 9), true, ((mkRat (428129) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 6, 257], ⟨areaIndex (0, 4, 9), true, ((mkRat (432839) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [300, 54, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (585571) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [302, 22, 28], ⟨areaIndex (1, 3, 9), true, ((mkRat (85651) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [300, 58, 313], ⟨areaIndex (1, 7, 9), false, ((mkRat (15779) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [300, 58, 308], ⟨areaIndex (1, 3, 9), false, ((mkRat (480589) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 59, 313], ⟨areaIndex (1, 8, 9), false, ((mkRat (409863) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [34, 303, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (83341) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 300, 309], ⟨areaIndex (3, 4, 7), true, ((mkRat (388843) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [40, 297, 43], ⟨areaIndex (3, 5, 8), true, ((mkRat (342883) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [300, 302, 280], ⟨areaIndex (3, 6, 7), true, ((mkRat (377179) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 302, 273], ⟨areaIndex (3, 6, 8), true, ((mkRat (382823) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 7, 9, true⟩, [50, 307, 15, 296, 18, 308, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (103031) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [51, 28, 305, 296, 298, 243, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (107019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [53, 317, 274, 7, 8, 318], ⟨areaIndex (3, 5, 7), true, ((mkRat (135231) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [54, 324, 275, 7, 49, 58], ⟨areaIndex (1, 5, 7), false, ((mkRat (768951) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 300, 18, 281, 291, 293, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (10679) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 300, 18, 281, 15, 321, 323], ⟨areaIndex (6, 8, 9), true, ((mkRat (66813) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [312, 297, 14, 7, 6, 311], ⟨areaIndex (0, 4, 5), true, ((mkRat (215891) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [312, 297, 14, 7, 8, 18], ⟨areaIndex (0, 5, 7), true, ((mkRat (12499) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [312, 297, 14, 7, 9, 306], ⟨areaIndex (0, 5, 8), true, ((mkRat (155713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [312, 297, 14, 7, 53, 36], ⟨areaIndex (3, 4, 5), false, ((mkRat (2063) 3125))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 7, true⟩, [312, 297, 14, 7, 304, 320, 322], ⟨areaIndex (5, 6, 7), true, ((mkRat (162431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [312, 297, 14, 7, 15, 321, 327], ⟨areaIndex (5, 6, 8), true, ((mkRat (145481) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [57, 285, 15, 286, 18, 309, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (10311) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, false⟩, [58, 300, 308, 313, 0, 8], ⟨areaIndex (0, 3, 9), true, ((mkRat (1543) 4000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 3, 5, true⟩, [59, 40, 287, 313, 301, 319], ⟨areaIndex (3, 5, 9), true, ((mkRat (31459) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [315, 302, 28, 22, 0, 310], ⟨areaIndex (0, 1, 6), true, ((mkRat (92019) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [315, 302, 28, 22, 23, 308], ⟨areaIndex (1, 6, 7), true, ((mkRat (21083) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [325, 332, 338, 27, 26, 295, 42], ⟨areaIndex (4, 6, 8), true, ((mkRat (9977) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [331, 41, 303, 34, 6, 328], ⟨areaIndex (0, 4, 6), true, ((mkRat (32187) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 8, true⟩, [292, 334, 300, 302, 24, 307, 243], ⟨areaIndex (1, 8, 9), true, ((mkRat (48539) 200000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [338, 337, 304], ⟨areaIndex (0, 1, 7), true, ((mkRat (514933) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [307, 337, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (46147) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [28, 337, 305], ⟨areaIndex (0, 1, 9), true, ((mkRat (429153) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [339, 340, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (413567) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [58, 22, 338], ⟨areaIndex (3, 6, 7), false, ((mkRat (514101) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 40, 326], ⟨areaIndex (3, 4, 8), true, ((mkRat (5576) 15625))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [40, 336, 43], ⟨areaIndex (3, 5, 8), true, ((mkRat (68659) 200000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 339, 333], ⟨areaIndex (4, 5, 8), true, ((mkRat (398113) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [22, 344, 28, 0, 315], ⟨areaIndex (0, 1, 6), true, ((mkRat (46059) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 8, 9⟩), [40, 301, 348, 313, 59], ⟨areaIndex (3, 5, 9), true, ((mkRat (78731) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 8, 9⟩), [243, 18, 342, 46, 314], ⟨areaIndex (0, 7, 8), true, ((mkRat (91769) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 9⟩), [300, 338, 23, 334, 346], ⟨areaIndex (1, 7, 9), true, ((mkRat (88883) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [40, 353, 313, 46, 316], ⟨areaIndex (3, 7, 9), true, ((mkRat (59037) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [19, 329, 30, 342, 20, 8, 52], ⟨areaIndex (1, 3, 5), true, ((mkRat (83623) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [22, 306, 28, 9, 313, 15, 50], ⟨areaIndex (3, 6, 9), true, ((mkRat (39221) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [317, 15, 41, 9, 34, 330, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (36863) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [323, 0, 352, 22, 15, 23, 59], ⟨areaIndex (0, 6, 7), true, ((mkRat (162717) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [358, 313, 334, 0, 18, 22, 58], ⟨areaIndex (0, 6, 9), true, ((mkRat (2383) 15625))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [352, 313, 46, 0, 18, 24, 58], ⟨areaIndex (0, 8, 9), true, ((mkRat (226941) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [9, 28, 40, 350, 360, 22, 312], ⟨areaIndex (1, 6, 8), true, ((mkRat (1157) 6250))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 46, 24, 18, 343, 354, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (2784) 15625))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 46, 347, 18, 345, 354, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (89367) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [28, 350, 359], ⟨areaIndex (0, 1, 9), true, ((mkRat (107437) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 6, 312], ⟨areaIndex (0, 4, 9), true, ((mkRat (433939) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [354, 54, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (292539) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [356, 22, 28], ⟨areaIndex (1, 3, 9), true, ((mkRat (85721) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [354, 58, 367], ⟨areaIndex (1, 7, 9), false, ((mkRat (314807) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [354, 58, 362], ⟨areaIndex (1, 3, 9), false, ((mkRat (95903) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 59, 367], ⟨areaIndex (1, 8, 9), false, ((mkRat (409583) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [34, 357, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (83363) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 354, 363], ⟨areaIndex (3, 4, 7), true, ((mkRat (24363) 62500))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [40, 351, 43], ⟨areaIndex (3, 5, 8), true, ((mkRat (171731) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [354, 356, 334], ⟨areaIndex (3, 6, 7), true, ((mkRat (94517) 250000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 356, 327], ⟨areaIndex (3, 6, 8), true, ((mkRat (38351) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [51, 28, 359, 350, 352, 243, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (21451) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [53, 371, 328, 7, 8, 372], ⟨areaIndex (3, 5, 7), true, ((mkRat (135307) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [54, 377, 329, 7, 49, 58], ⟨areaIndex (1, 5, 7), false, ((mkRat (768917) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 354, 18, 335, 345, 347, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (42841) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 354, 18, 335, 15, 375, 376], ⟨areaIndex (6, 8, 9), true, ((mkRat (133841) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [366, 351, 14, 7, 6, 365], ⟨areaIndex (0, 4, 5), true, ((mkRat (216247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [366, 351, 14, 7, 8, 18], ⟨areaIndex (0, 5, 7), true, ((mkRat (15637) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [366, 351, 14, 7, 9, 360], ⟨areaIndex (0, 5, 8), true, ((mkRat (155991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [366, 351, 14, 7, 53, 36], ⟨areaIndex (3, 4, 5), false, ((mkRat (659883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 7, true⟩, [366, 351, 14, 7, 358, 374, 334], ⟨areaIndex (5, 6, 7), true, ((mkRat (162857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [366, 351, 14, 7, 15, 375, 380], ⟨areaIndex (5, 6, 8), true, ((mkRat (145669) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [57, 339, 15, 340, 18, 363, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (51583) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, false⟩, [58, 354, 362, 367, 0, 8], ⟨areaIndex (0, 3, 9), true, ((mkRat (386333) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 3, 5, true⟩, [59, 40, 341, 367, 355, 373], ⟨areaIndex (3, 5, 9), true, ((mkRat (157689) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [369, 356, 28, 22, 0, 364], ⟨areaIndex (0, 1, 6), true, ((mkRat (46191) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [369, 356, 28, 22, 23, 362], ⟨areaIndex (1, 6, 7), true, ((mkRat (33831) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [378, 385, 391, 27, 26, 349, 42], ⟨areaIndex (4, 6, 8), true, ((mkRat (80061) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [384, 41, 357, 34, 6, 381], ⟨areaIndex (0, 4, 6), true, ((mkRat (161053) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 8, true⟩, [346, 387, 354, 356, 24, 361, 243], ⟨areaIndex (1, 8, 9), true, ((mkRat (121617) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [391, 390, 358], ⟨areaIndex (0, 1, 7), true, ((mkRat (129159) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [361, 390, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (115721) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [28, 390, 359], ⟨areaIndex (0, 1, 9), true, ((mkRat (107569) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [392, 393, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (16567) 40000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [58, 22, 391], ⟨areaIndex (3, 6, 7), false, ((mkRat (51361) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 40, 379], ⟨areaIndex (3, 4, 8), true, ((mkRat (89341) 250000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [40, 389, 43], ⟨areaIndex (3, 5, 8), true, ((mkRat (343689) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 392, 386], ⟨areaIndex (4, 5, 8), true, ((mkRat (398791) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [22, 397, 28, 0, 369], ⟨areaIndex (0, 1, 6), true, ((mkRat (92433) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 8, 9⟩), [40, 355, 401, 367, 59], ⟨areaIndex (3, 5, 9), true, ((mkRat (157781) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 8, 9⟩), [243, 18, 395, 46, 368], ⟨areaIndex (0, 7, 8), true, ((mkRat (46123) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 9⟩), [354, 391, 23, 387, 399], ⟨areaIndex (1, 7, 9), true, ((mkRat (178287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [40, 406, 367, 46, 370], ⟨areaIndex (3, 7, 9), true, ((mkRat (118337) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [19, 382, 30, 395, 20, 8, 52], ⟨areaIndex (1, 3, 5), true, ((mkRat (41867) 250000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [22, 360, 28, 9, 367, 15, 50], ⟨areaIndex (3, 6, 9), true, ((mkRat (157027) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [371, 15, 41, 9, 34, 383, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (29499) 200000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [376, 0, 405, 22, 15, 23, 59], ⟨areaIndex (0, 6, 7), true, ((mkRat (20371) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [411, 367, 387, 0, 18, 22, 58], ⟨areaIndex (0, 6, 9), true, ((mkRat (152719) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [405, 367, 46, 0, 18, 24, 58], ⟨areaIndex (0, 8, 9), true, ((mkRat (227429) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [9, 28, 40, 403, 413, 22, 366], ⟨areaIndex (1, 6, 8), true, ((mkRat (92727) 500000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 46, 24, 18, 396, 407, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (178483) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 46, 400, 18, 398, 407, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (7159) 40000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [28, 403, 412], ⟨areaIndex (0, 1, 9), true, ((mkRat (86117) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 6, 366], ⟨areaIndex (0, 4, 9), true, ((mkRat (6788) 15625))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [407, 54, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (116963) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [409, 22, 28], ⟨areaIndex (1, 3, 9), true, ((mkRat (343027) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [407, 58, 420], ⟨areaIndex (1, 7, 9), false, ((mkRat (314401) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [407, 58, 415], ⟨areaIndex (1, 3, 9), false, ((mkRat (95789) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 59, 420], ⟨areaIndex (1, 8, 9), false, ((mkRat (2559) 6250))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [34, 410, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (66699) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 407, 416], ⟨areaIndex (3, 4, 7), true, ((mkRat (48789) 125000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [40, 404, 43], ⟨areaIndex (3, 5, 8), true, ((mkRat (343781) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [407, 409, 387], ⟨areaIndex (3, 6, 7), true, ((mkRat (37853) 100000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 409, 380], ⟨areaIndex (3, 6, 8), true, ((mkRat (95967) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [51, 28, 412, 403, 405, 243, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (53689) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [53, 424, 381, 7, 8, 425], ⟨areaIndex (3, 5, 7), true, ((mkRat (67673) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [54, 430, 382, 7, 49, 58], ⟨areaIndex (1, 5, 7), false, ((mkRat (384451) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 407, 18, 388, 398, 400, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (171619) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 407, 18, 388, 15, 428, 429], ⟨areaIndex (6, 8, 9), true, ((mkRat (133953) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [419, 404, 14, 7, 6, 418], ⟨areaIndex (0, 4, 5), true, ((mkRat (216423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [419, 404, 14, 7, 8, 18], ⟨areaIndex (0, 5, 7), true, ((mkRat (3911) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [419, 404, 14, 7, 9, 413], ⟨areaIndex (0, 5, 8), true, ((mkRat (156139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [419, 404, 14, 7, 53, 36], ⟨areaIndex (3, 4, 5), false, ((mkRat (131947) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 7, true⟩, [419, 404, 14, 7, 411, 427, 387], ⟨areaIndex (5, 6, 7), true, ((mkRat (16309) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [419, 404, 14, 7, 15, 428, 433], ⟨areaIndex (5, 6, 8), true, ((mkRat (145767) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [57, 392, 15, 393, 18, 416, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (51597) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, false⟩, [58, 407, 415, 420, 0, 8], ⟨areaIndex (0, 3, 9), true, ((mkRat (193319) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [59, 40, 394, 420, 48, 50], ⟨areaIndex (0, 1, 9), false, ((mkRat (187439) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 3, 5, true⟩, [59, 40, 394, 420, 408, 426], ⟨areaIndex (3, 5, 9), true, ((mkRat (157901) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [422, 409, 28, 22, 0, 417], ⟨areaIndex (0, 1, 6), true, ((mkRat (92573) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [422, 409, 28, 22, 23, 415], ⟨areaIndex (1, 6, 7), true, ((mkRat (33883) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [431, 438, 445, 27, 26, 402, 42], ⟨areaIndex (4, 6, 8), true, ((mkRat (20047) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [437, 41, 410, 34, 6, 434], ⟨areaIndex (0, 4, 6), true, ((mkRat (80557) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 8, true⟩, [399, 440, 407, 409, 24, 414, 243], ⟨areaIndex (1, 8, 9), true, ((mkRat (30439) 125000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [445, 444, 411], ⟨areaIndex (0, 1, 7), true, ((mkRat (517529) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [414, 444, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (1159) 2500))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [28, 444, 412], ⟨areaIndex (0, 1, 9), true, ((mkRat (86173) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [446, 447, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (41449) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [58, 22, 445], ⟨areaIndex (3, 6, 7), false, ((mkRat (10267) 20000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 40, 432], ⟨areaIndex (3, 4, 8), true, ((mkRat (357619) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [40, 443, 43], ⟨areaIndex (3, 5, 8), true, ((mkRat (343901) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 446, 439], ⟨areaIndex (4, 5, 8), true, ((mkRat (399143) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [22, 451, 28, 0, 422], ⟨areaIndex (0, 1, 6), true, ((mkRat (185201) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 8, 9⟩), [40, 408, 455, 420, 59], ⟨areaIndex (3, 5, 9), true, ((mkRat (3159) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 8, 9⟩), [243, 18, 449, 46, 421], ⟨areaIndex (0, 7, 8), true, ((mkRat (92497) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 9⟩), [407, 445, 23, 440, 453], ⟨areaIndex (1, 7, 9), true, ((mkRat (178561) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [40, 460, 420, 46, 423], ⟨areaIndex (3, 7, 9), true, ((mkRat (118473) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [19, 435, 30, 449, 20, 8, 52], ⟨areaIndex (1, 3, 5), true, ((mkRat (33517) 200000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [22, 413, 28, 9, 420, 15, 50], ⟨areaIndex (3, 6, 9), true, ((mkRat (78551) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [424, 15, 41, 9, 34, 436, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (73759) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [429, 0, 459, 22, 15, 23, 59], ⟨areaIndex (0, 6, 7), true, ((mkRat (1631) 10000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [465, 420, 440, 0, 18, 22, 58], ⟨areaIndex (0, 6, 9), true, ((mkRat (152827) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [459, 420, 46, 0, 18, 24, 58], ⟨areaIndex (0, 8, 9), true, ((mkRat (45537) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [9, 28, 40, 457, 467, 22, 419], ⟨areaIndex (1, 6, 8), true, ((mkRat (185631) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 46, 24, 18, 450, 461, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (2233) 12500))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 46, 454, 18, 452, 461, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (1791) 10000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [28, 457, 466], ⟨areaIndex (0, 1, 9), true, ((mkRat (107757) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 6, 419], ⟨areaIndex (0, 4, 9), true, ((mkRat (86939) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [461, 54, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (584679) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [463, 22, 28], ⟨areaIndex (1, 3, 9), true, ((mkRat (171551) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [461, 58, 474], ⟨areaIndex (1, 7, 9), false, ((mkRat (31419) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [461, 58, 469], ⟨areaIndex (1, 3, 9), false, ((mkRat (119663) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 59, 474], ⟨areaIndex (1, 8, 9), false, ((mkRat (81873) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [34, 464, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (166759) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 461, 470], ⟨areaIndex (3, 4, 7), true, ((mkRat (390573) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [40, 458, 43], ⟨areaIndex (3, 5, 8), true, ((mkRat (6879) 20000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [461, 463, 440], ⟨areaIndex (3, 6, 7), true, ((mkRat (378769) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 463, 433], ⟨areaIndex (3, 6, 8), true, ((mkRat (76811) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [442, 28, 466, 457, 459, 243, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (53721) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [53, 478, 434, 7, 8, 479], ⟨areaIndex (3, 5, 7), true, ((mkRat (270733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [54, 484, 435, 7, 49, 58], ⟨areaIndex (1, 5, 7), false, ((mkRat (384447) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 461, 18, 441, 452, 454, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (687) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 461, 18, 441, 15, 482, 483], ⟨areaIndex (6, 8, 9), true, ((mkRat (33503) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [473, 458, 14, 7, 6, 472], ⟨areaIndex (0, 4, 5), true, ((mkRat (43303) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [473, 458, 14, 7, 8, 18], ⟨areaIndex (0, 5, 7), true, ((mkRat (125181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [473, 458, 14, 7, 9, 467], ⟨areaIndex (0, 5, 8), true, ((mkRat (19527) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [473, 458, 14, 7, 53, 36], ⟨areaIndex (3, 4, 5), false, ((mkRat (659659) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 7, true⟩, [473, 458, 14, 7, 465, 481, 440], ⟨areaIndex (5, 6, 7), true, ((mkRat (16321) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [473, 458, 14, 7, 15, 482, 487], ⟨areaIndex (5, 6, 8), true, ((mkRat (145819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [57, 446, 15, 447, 18, 470, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (103209) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, false⟩, [58, 461, 469, 474, 0, 8], ⟨areaIndex (0, 3, 9), true, ((mkRat (386797) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [59, 40, 448, 474, 48, 50], ⟨areaIndex (0, 1, 9), false, ((mkRat (374873) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 3, 5, true⟩, [59, 40, 448, 474, 462, 480], ⟨areaIndex (3, 5, 9), true, ((mkRat (158013) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [476, 463, 28, 22, 0, 471], ⟨areaIndex (0, 1, 6), true, ((mkRat (92673) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [476, 463, 28, 22, 23, 469], ⟨areaIndex (1, 6, 7), true, ((mkRat (3391) 20000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [485, 492, 499, 27, 26, 456, 42], ⟨areaIndex (4, 6, 8), true, ((mkRat (40127) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [491, 41, 464, 34, 6, 488], ⟨areaIndex (0, 4, 6), true, ((mkRat (32229) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 7, true⟩, [453, 494, 461, 463, 23, 499], ⟨areaIndex (1, 7, 9), true, ((mkRat (89329) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 8, true⟩, [453, 494, 461, 463, 24, 468, 243], ⟨areaIndex (1, 8, 9), true, ((mkRat (243659) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [499, 498, 465], ⟨areaIndex (0, 1, 7), true, ((mkRat (129499) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 8) 6), [468, 498, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (463977) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [28, 498, 466], ⟨areaIndex (0, 1, 9), true, ((mkRat (431173) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [500, 501, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (414653) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [58, 22, 499], ⟨areaIndex (3, 6, 7), false, ((mkRat (102643) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [58, 461, 502], ⟨areaIndex (1, 3, 9), false, ((mkRat (239317) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 40, 486], ⟨areaIndex (3, 4, 8), true, ((mkRat (1431) 4000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [40, 497, 43], ⟨areaIndex (3, 5, 8), true, ((mkRat (344013) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 500, 493], ⟨areaIndex (4, 5, 8), true, ((mkRat (399327) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [22, 506, 28, 0, 509], ⟨areaIndex (0, 1, 6), true, ((mkRat (185381) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 9⟩), [23, 28, 22, 502, 509], ⟨areaIndex (1, 6, 7), true, ((mkRat (4239) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 8, 9⟩), [40, 462, 511, 474, 59], ⟨areaIndex (3, 5, 9), true, ((mkRat (158039) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 8, 9⟩), [243, 18, 504, 46, 475], ⟨areaIndex (0, 7, 8), true, ((mkRat (185257) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 9⟩), [461, 514, 23, 494, 508], ⟨areaIndex (1, 7, 9), true, ((mkRat (178707) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [40, 517, 474, 46, 477], ⟨areaIndex (3, 7, 9), true, ((mkRat (23709) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [19, 489, 30, 504, 20, 8, 52], ⟨areaIndex (1, 3, 5), true, ((mkRat (83823) 500000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [22, 467, 28, 9, 474, 15, 50], ⟨areaIndex (3, 6, 9), true, ((mkRat (157141) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [478, 15, 41, 9, 34, 490, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (14753) 100000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [483, 0, 516, 22, 15, 23, 59], ⟨areaIndex (0, 6, 7), true, ((mkRat (5099) 31250))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [522, 474, 494, 0, 18, 22, 58], ⟨areaIndex (0, 6, 9), true, ((mkRat (152883) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [516, 474, 46, 0, 18, 24, 58], ⟨areaIndex (0, 8, 9), true, ((mkRat (227819) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 1 3 8), [0, 46, 24, 18, 505, 518, 55], ⟨areaIndex (1, 7, 9), true, ((mkRat (178723) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 46, 510, 18, 507, 518, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (35833) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [28, 513, 523], ⟨areaIndex (0, 1, 9), true, ((mkRat (13477) 31250))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 6, 473], ⟨areaIndex (0, 4, 9), true, ((mkRat (434831) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [518, 54, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (584607) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [58, 22, 514], ⟨areaIndex (3, 6, 7), false, ((mkRat (102641) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [520, 22, 28], ⟨areaIndex (1, 3, 9), true, ((mkRat (343141) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [518, 58, 531], ⟨areaIndex (1, 7, 9), false, ((mkRat (314079) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [518, 58, 525], ⟨areaIndex (1, 3, 9), false, ((mkRat (478497) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 8, 9)), [40, 59, 531], ⟨areaIndex (1, 8, 9), false, ((mkRat (204663) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [34, 521, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (33353) 100000))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 518, 526], ⟨areaIndex (3, 4, 7), true, ((mkRat (39071) 100000))⟩⟩,
    ⟨.relation (.affine (3, 5, 8, 9)), [40, 515, 43], ⟨areaIndex (3, 5, 8), true, ((mkRat (344039) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [518, 520, 494], ⟨areaIndex (3, 6, 7), true, ((mkRat (75779) 200000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 520, 487], ⟨areaIndex (3, 6, 8), true, ((mkRat (384153) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [496, 28, 523, 513, 516, 243, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (26869) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [53, 535, 488, 7, 8, 536], ⟨areaIndex (3, 5, 7), true, ((mkRat (135377) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [54, 541, 489, 7, 49, 58], ⟨areaIndex (1, 5, 7), false, ((mkRat (768889) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 4, 8, true⟩, [54, 518, 18, 495, 507, 510, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (171819) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 518, 18, 495, 15, 539, 540], ⟨areaIndex (6, 8, 9), true, ((mkRat (134043) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [529, 515, 14, 7, 6, 528], ⟨areaIndex (0, 4, 5), true, ((mkRat (216563) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 7, true⟩, [529, 515, 14, 7, 8, 18], ⟨areaIndex (0, 5, 7), true, ((mkRat (31299) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 8, true⟩, [529, 515, 14, 7, 9, 524], ⟨areaIndex (0, 5, 8), true, ((mkRat (156257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [529, 515, 14, 7, 53, 36], ⟨areaIndex (3, 4, 5), false, ((mkRat (329809) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 7, true⟩, [529, 515, 14, 7, 522, 538, 494], ⟨areaIndex (5, 6, 7), true, ((mkRat (81637) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [529, 515, 14, 7, 15, 539, 544], ⟨areaIndex (5, 6, 8), true, ((mkRat (72923) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [57, 500, 15, 501, 18, 526, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (103217) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, false⟩, [58, 518, 525, 531, 0, 8], ⟨areaIndex (0, 3, 9), true, ((mkRat (1209) 3125))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 0, 1, false⟩, [59, 40, 503, 531, 48, 50], ⟨areaIndex (0, 1, 9), false, ((mkRat (749741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 8), 9, 3, 5, true⟩, [59, 40, 503, 531, 519, 537], ⟨areaIndex (3, 5, 9), true, ((mkRat (19759) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 0, 1, true⟩, [533, 520, 28, 22, 0, 527], ⟨areaIndex (0, 1, 6), true, ((mkRat (46363) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [533, 520, 28, 22, 23, 525], ⟨areaIndex (1, 6, 7), true, ((mkRat (169621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [542, 549, 556, 27, 26, 512, 42], ⟨areaIndex (4, 6, 8), true, ((mkRat (160577) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [548, 41, 521, 34, 6, 545], ⟨areaIndex (0, 4, 6), true, ((mkRat (80581) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 7, true⟩, [530, 551, 518, 520, 23, 556], ⟨areaIndex (1, 7, 9), true, ((mkRat (178759) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [556, 555, 522], ⟨areaIndex (0, 1, 7), true, ((mkRat (518241) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 6), [28, 555, 523], ⟨areaIndex (0, 1, 9), true, ((mkRat (86267) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [557, 558, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (414739) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [58, 22, 556], ⟨areaIndex (3, 6, 7), false, ((mkRat (64143) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [58, 518, 559], ⟨areaIndex (1, 3, 9), false, ((mkRat (478461) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 40, 543], ⟨areaIndex (3, 4, 8), true, ((mkRat (357819) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 5, 8) 9), [40, 554, 43], ⟨areaIndex (3, 5, 8), true, ((mkRat (43009) 125000))⟩⟩,
    ⟨.relation (.fan (4, 5, 8) 6), [41, 557, 550], ⟨areaIndex (4, 5, 8), true, ((mkRat (399423) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [7, 561, 0, 14, 529], ⟨areaIndex (0, 1, 5), true, ((mkRat (75901) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 6, 9⟩), [22, 561, 28, 0, 564], ⟨areaIndex (0, 1, 6), true, ((mkRat (185479) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 9⟩), [23, 28, 22, 559, 564], ⟨areaIndex (1, 6, 7), true, ((mkRat (4241) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 2, 4, 9⟩), [32, 6, 36, 4, 529], ⟨areaIndex (2, 3, 4), true, ((mkRat (32437) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 5, 8, 9⟩), [40, 519, 566, 531, 59], ⟨areaIndex (3, 5, 9), true, ((mkRat (31617) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 1, 8, 9⟩), [243, 18, 560, 46, 532], ⟨areaIndex (0, 7, 8), true, ((mkRat (37079) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 6, 9⟩), [518, 570, 23, 551, 563], ⟨areaIndex (1, 7, 9), true, ((mkRat (35757) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 7, 8⟩), [40, 574, 531, 46, 534], ⟨areaIndex (3, 7, 9), true, ((mkRat (118583) 1000000))⟩⟩,
    ⟨.relation (.six 0 8 1 3 6 9), [22, 524, 28, 9, 531, 15, 50], ⟨areaIndex (3, 6, 9), true, ((mkRat (78581) 500000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [535, 15, 41, 9, 34, 547, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (9221) 62500))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [540, 0, 573, 22, 15, 23, 59], ⟨areaIndex (0, 6, 7), true, ((mkRat (40801) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 9), [578, 531, 551, 0, 18, 22, 58], ⟨areaIndex (0, 6, 9), true, ((mkRat (9557) 62500))⟩⟩,
    ⟨.relation (.six 1 3 0 7 8 9), [573, 531, 46, 0, 18, 24, 58], ⟨areaIndex (0, 8, 9), true, ((mkRat (22789) 100000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 8 9), [9, 28, 40, 569, 580, 22, 529], ⟨areaIndex (1, 6, 8), true, ((mkRat (92887) 500000))⟩⟩,
    ⟨.relation (.six 6 9 1 3 4 7), [21, 551, 536, 28, 240, 576, 58], ⟨areaIndex (4, 6, 9), true, ((mkRat (106637) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 0 3 4 8), [6, 46, 565, 18, 562, 575, 55], ⟨areaIndex (4, 7, 9), true, ((mkRat (112) 625))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [20, 5, 568], ⟨areaIndex (0, 1, 2), true, ((mkRat (168901) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 9)), [28, 569, 579], ⟨areaIndex (0, 1, 9), true, ((mkRat (431391) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [575, 54, 18], ⟨areaIndex (0, 3, 9), false, ((mkRat (584569) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [58, 22, 570], ⟨areaIndex (3, 6, 7), false, ((mkRat (821) 1600))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 9)), [576, 22, 28], ⟨areaIndex (1, 3, 9), true, ((mkRat (171581) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [575, 58, 574], ⟨areaIndex (1, 3, 9), false, ((mkRat (478397) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [34, 577, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (10423) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 7, 9)), [36, 575, 583], ⟨areaIndex (3, 4, 7), true, ((mkRat (390783) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [575, 576, 551], ⟨areaIndex (3, 6, 7), true, ((mkRat (189481) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 576, 544], ⟨areaIndex (3, 6, 8), true, ((mkRat (76841) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 1), 6, 7, 8, false⟩, [553, 28, 579, 569, 573, 243, 46], ⟨areaIndex (6, 7, 8), true, ((mkRat (53747) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 3, 7, false⟩, [53, 590, 545, 7, 8, 591], ⟨areaIndex (3, 5, 7), true, ((mkRat (54153) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 5, 1, 7, false⟩, [54, 595, 546, 7, 49, 58], ⟨areaIndex (1, 5, 7), false, ((mkRat (768887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [54, 575, 18, 552, 15, 593, 594], ⟨areaIndex (6, 8, 9), true, ((mkRat (134059) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 7, true⟩, [586, 572, 14, 7, 578, 592, 551], ⟨areaIndex (5, 6, 7), true, ((mkRat (163307) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 6, 8, true⟩, [586, 572, 14, 7, 15, 593, 597], ⟨areaIndex (5, 6, 8), true, ((mkRat (7293) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 7, 9, true⟩, [57, 557, 15, 558, 18, 583, 46], ⟨areaIndex (6, 7, 9), true, ((mkRat (103221) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 9), 6, 1, 7, true⟩, [589, 576, 28, 22, 23, 574], ⟨areaIndex (1, 6, 7), true, ((mkRat (42417) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 5, 7), 6, 4, 8, true⟩, [596, 598, 601, 27, 26, 567, 42], ⟨areaIndex (4, 6, 8), true, ((mkRat (160617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 8, true⟩, [587, 600, 575, 576, 24, 581, 243], ⟨areaIndex (1, 8, 9), true, ((mkRat (121891) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 3, 6, false⟩, [587, 600, 575, 576, 587], ⟨areaIndex (3, 6, 9), false, ((mkRat (291321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(4, 5, 8), 6, 2, 3, false⟩, [64, 599, 602, 41, 571, 30, 72], ⟨areaIndex (2, 3, 6), true, ((mkRat (1361) 12500))⟩⟩]⟩, .unit ⟨[.physical ⟨.order, [(1, [0]), (-1, [1])]⟩,
    .endpoint 3 false,
    .endpoint 7 true,
    .endpoint 11 true,
    .physical ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    .endpoint 0 false,
    .endpoint 9 true,
    .endpoint 13 false,
    .physical ⟨.endpoint 584 (0, 1, 2) false, [((mkRat (-168901) 500000), []), (1, [0, 1])]⟩,
    .endpoint 8 false,
    .physical ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    .physical ⟨.endpoint 585 (0, 1, 9) false, [((mkRat (-431391) 1000000), []), (1, [0, 12])]⟩,
    .physical ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    .endpoint 2 false,
    .endpoint 6 false,
    .endpoint 8 true,
    .physical ⟨.endpoint 56 (0, 4, 7) false, [((mkRat (916685858551) 1000000000000), []), (1, [3, 9]), (-1, [8])]⟩,
    .endpoint 9 false,
    .physical ⟨.endpoint 15 (0, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    .endpoint 10 false,
    .physical ⟨.endpoint 579 (0, 6, 9) false, [((mkRat (-9557) 62500), []), (-1, [6, 13]), (1, [7, 12])]⟩,
    .physical ⟨.endpoint 18 (0, 7, 9) false, [((mkRat (-93) 1000), []), (-1, [8, 13]), (1, [9, 12])]⟩,
    .endpoint 6 true,
    .endpoint 7 false,
    .endpoint 10 true,
    .endpoint 12 true,
    .physical ⟨.endpoint 21 (1, 3, 4) true, [((mkRat (721) 1000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    .physical ⟨.endpoint 22 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    .endpoint 1 true,
    .physical ⟨.endpoint 23 (1, 3, 7) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    .endpoint 11 false,
    .physical ⟨.endpoint 24 (1, 3, 8) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 10]), (-1, [2, 10]), (1, [11])]⟩,
    .endpoint 2 true,
    .physical ⟨.endpoint 588 (1, 3, 9) true, [((mkRat (-171581) 500000), []), (-1, [0]), (1, [0, 12]), (-1, [2, 12]), (1, [13])]⟩,
    .physical ⟨.endpoint 26 (1, 4, 8) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 10]), (-1, [3, 11]), (1, [10])]⟩,
    .physical ⟨.endpoint 28 (1, 6, 9) true, [((mkRat (-93) 1000), []), (-1, [0, 6]), (1, [0, 12]), (1, [6, 13]), (-1, [7, 12])]⟩,
    .physical ⟨.endpoint 243 (1, 7, 8) true, [((mkRat (-53937) 500000), []), (-1, [0, 8]), (1, [0, 10]), (1, [8, 11]), (-1, [9, 10])]⟩,
    .physical ⟨.endpoint 603 (1, 8, 9) false, [((mkRat (-121891) 500000), []), (1, [0, 10]), (-1, [0, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    .physical ⟨.endpoint 605 (2, 3, 6) true, [((mkRat (-1361) 12500), []), (1, [1, 2]), (-1, [1, 7]), (-1, [2, 6]), (1, [7])]⟩,
    .physical ⟨.endpoint 32 (2, 3, 9) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 13]), (-1, [2, 12]), (1, [13])]⟩,
    .physical ⟨.endpoint 34 (3, 4, 6) true, [((mkRat (907) 1000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    .physical ⟨.endpoint 576 (3, 6, 9) false, [((mkRat (-78581) 500000), []), (1, [2, 6]), (-1, [2, 12]), (-1, [6, 13]), (-1, [7]), (1, [7, 12]), (1, [13])]⟩,
    .physical ⟨.endpoint 604 (3, 6, 9) false, [((mkRat (291321) 1000000), []), (-1, [2, 6]), (1, [2, 12]), (1, [6, 13]), (1, [7]), (-1, [7, 12]), (-1, [13])]⟩,
    .physical ⟨.endpoint 40 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    .endpoint 0 true,
    .physical ⟨.endpoint 582 (4, 6, 9) true, [((mkRat (-106637) 1000000), []), (1, [3, 7]), (-1, [3, 13]), (-1, [6]), (1, [6, 13]), (-1, [7, 12]), (1, [12])]⟩,
    .physical ⟨.endpoint 42 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    .physical ⟨.endpoint 583 (4, 7, 9) false, [((mkRat (-112) 625), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    .physical ⟨.endpoint 600 (6, 7, 9) false, [((mkRat (-103221) 1000000), []), (-1, [6, 9]), (1, [6, 13]), (1, [7, 8]), (-1, [7, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    .physical ⟨.endpoint 46 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    .endpoint 13 true,
    .physical ⟨.relation (.quad (0, 2, 6, 1) [5] false), [((mkRat (-449) 1000), []), (1, [0, 6]), (1, [1, 7])]⟩,
    .physical ⟨.relation (.quad (0, 2, 9, 1) [5, 6] false), [((mkRat (-93) 125), []), (1, [0, 12]), (1, [1, 13])]⟩,
    .physical ⟨.relation (.quad (0, 3, 7, 6) [5, 9] false), [((mkRat (-93) 125), []), (-1, [2, 8]), (-1, [6, 9]), (1, [7, 8]), (1, [9])]⟩,
    .endpoint 3 true,
    .endpoint 12 false,
    .endpoint 1 false], [(24, [0]), (7, [0, 1]), (2, [0, 2]), (1, [0, 3]), (116, [4]), (41, [4, 5]), (10, [4, 6]), (137, [4, 7]), (2, [8, 9]), (11, [10, 7]), (10, [11, 9]), (164, [12]), (30, [12, 13]), (64, [12, 1]), (8, [12, 14]), (7, [12, 2]), (47, [12, 15]), (7, [12, 3]), (5, [16, 17]), (223, [18]), (41, [18, 5]), (12, [18, 1]), (8, [18, 6]), (11, [18, 19]), (18, [20, 9]), (103, [21]), (58, [21, 5]), (1, [21, 13]), (20, [21, 22]), (7, [21, 23]), (8, [21, 6]), (15, [21, 24]), (90, [21, 3]), (1, [21, 25]), (48, [21, 7]), (8, [26, 14]), (11, [26, 25]), (361, [27]), (2, [27, 28]), (11, [27, 13]), (11, [27, 1]), (54, [27, 15]), (8, [27, 6]), (68, [27, 3]), (273, [27, 25]), (5, [27, 7]), (18, [29, 30]), (2, [31, 32]), (273, [33, 14]), (9, [34, 30]), (1000, [35]), (17, [35, 13]), (20, [35, 1]), (51, [35, 15]), (15, [35, 6]), (63, [35, 3]), (9, [36, 32]), (18, [37, 32]), (2, [38, 32]), (29, [39, 32]), (18, [40, 24]), (26, [41, 5]), (54, [42, 9]), (51, [42, 30]), (165, [43, 44]), (10, [43, 22]), (67, [43, 23]), (11, [43, 15]), (192, [43, 6]), (11, [43, 24]), (121, [43, 7]), (21, [45, 5]), (8, [46, 5]), (9, [46, 3]), (58, [47, 30]), (12, [48, 30]), (862, [49]), (88, [49, 44]), (33, [49, 13]), (67, [49, 2]), (32, [49, 17]), (58, [49, 3]), (9, [49, 25]), (519, [49, 50]), (3, [51, 9]), (3, [52, 9]), (6, [53, 30]), (1, [44, 13, 9]), (1, [5, 32, 25]), (2, [5, 54, 23]), (1, [5, 54, 17]), (1, [5, 54, 55]), (1, [5, 22, 17]), (1, [5, 14, 30]), (1, [5, 14, 25]), (4, [5, 23, 24]), (4, [44, 9, 25]), (1, [44, 9, 7]), (1, [44, 17, 19]), (2, [5, 17, 55]), (14, [44, 19, 50]), (2, [5, 24, 50]), (1, [5, 30, 55]), (2, [56, 32, 15]), (2, [56, 32, 7]), (1, [32, 14, 7]), (2, [32, 23, 24]), (1, [13, 9, 7]), (3, [32, 17, 25]), (1, [13, 17, 55]), (1, [54, 14, 7]), (2, [54, 2, 55]), (1, [54, 17, 3]), (3, [54, 17, 7]), (1, [14, 17, 7]), (1, [22, 19, 50]), (1, [2, 9, 55]), (2, [2, 9, 7]), (1, [2, 17, 19]), (1, [2, 19, 19]), (1, [15, 6, 30]), (2, [9, 17, 3]), (1, [9, 17, 7]), (5, [9, 30, 7]), (18, [9, 50, 7]), (1, [17, 17, 19]), (1, [6, 17, 55]), (1, [6, 24, 30]), (2, [17, 19, 3]), (2, [6, 30, 55]), (10, [17, 55, 7]), (1, [24, 19, 50]), (1, [24, 55, 50]), (24, [19, 50, 50]), (1, [3, 30, 55]), (9, [30, 55, 50])]⟩⟩

def bittt_node_rpmpmmpppmmmmpppStage0Input : Box := [((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (122121) 500000), (mkRat (75527) 125000)), ((mkRat (29621) 250000), (mkRat (24903) 50000)), ((mkRat (2423) 10000), (mkRat (621027) 1000000)), ((mkRat (366619) 1000000), (mkRat (159093) 200000)), ((mkRat (198291) 250000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (491833) 1000000), (mkRat (214997) 250000)), ((mkRat (374679) 1000000), (mkRat (731593) 1000000))]

def bittt_node_rpmpmmpppmmmmpppStage0Facts0 : List SFact := (Bracket.fact (1, 6, 9) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))))

def bittt_node_rpmpmmpppmmmmpppStage0SignData1 : List SignStep := (bittt_node_rpmpmmpppmmmmpppStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmmpppStage0Facts1 : List SFact := bittt_node_rpmpmmpppmmmmpppStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpppStage0Facts0
theorem bittt_node_rpmpmmpppmmmmpppStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts0 bittt_node_rpmpmmpppmmmmpppStage0SignData1 = some bittt_node_rpmpmmpppmmmmpppStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpppStage0SignData2 : List SignStep := (bittt_node_rpmpmmpppmmmmpppStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmmpppStage0Facts2 : List SFact := bittt_node_rpmpmmpppmmmmpppStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpppStage0Facts1
theorem bittt_node_rpmpmmpppmmmmpppStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts1 bittt_node_rpmpmmpppmmmmpppStage0SignData2 = some bittt_node_rpmpmmpppmmmmpppStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpppStage0SignData3 : List SignStep := (bittt_node_rpmpmmpppmmmmpppStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmmpppStage0Facts3 : List SFact := bittt_node_rpmpmmpppmmmmpppStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpppStage0Facts2
theorem bittt_node_rpmpmmpppmmmmpppStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts2 bittt_node_rpmpmmpppmmmmpppStage0SignData3 = some bittt_node_rpmpmmpppmmmmpppStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpppStage0SignData4 : List SignStep := (bittt_node_rpmpmmpppmmmmpppStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmmpppStage0Facts4 : List SFact := bittt_node_rpmpmmpppmmmmpppStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpppStage0Facts3
theorem bittt_node_rpmpmmpppmmmmpppStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts3 bittt_node_rpmpmmpppmmmmpppStage0SignData4 = some bittt_node_rpmpmmpppmmmmpppStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpppStage0SignData5 : List SignStep := (bittt_node_rpmpmmpppmmmmpppStage0.signs.drop 32).take 7
def bittt_node_rpmpmmpppmmmmpppStage0Facts5 : List SFact := bittt_node_rpmpmmpppmmmmpppStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpppStage0Facts4
theorem bittt_node_rpmpmmpppmmmmpppStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts4 bittt_node_rpmpmmpppmmmmpppStage0SignData5 = some bittt_node_rpmpmmpppmmmmpppStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts0 bittt_node_rpmpmmpppmmmmpppStage0.signs = some bittt_node_rpmpmmpppmmmmpppStage0Facts5 := by
  let chunks := bittt_node_rpmpmmpppmmmmpppStage0SignData1 ++ (bittt_node_rpmpmmpppmmmmpppStage0SignData2 ++ (bittt_node_rpmpmmpppmmmmpppStage0SignData3 ++ (bittt_node_rpmpmmpppmmmmpppStage0SignData4 ++ (bittt_node_rpmpmmpppmmmmpppStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmmpppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts0 steps = some bittt_node_rpmpmmpppmmmmpppStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmmpppStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmpppStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmpppStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmpppStage0Signs4_checked (bittt_node_rpmpmmpppmmmmpppStage0Signs5_checked)))))

theorem bittt_node_rpmpmmpppmmmmpppStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Seeds7_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppStage0.area.seeds (56,6)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Seeds_checked : bittt_node_rpmpmmpppmmmmpppStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmpppStage0Seeds0_checked, bittt_node_rpmpmmpppmmmmpppStage0Seeds1_checked, bittt_node_rpmpmmpppmmmmpppStage0Seeds2_checked, bittt_node_rpmpmmpppmmmmpppStage0Seeds3_checked, bittt_node_rpmpmmpppmmmmpppStage0Seeds4_checked, bittt_node_rpmpmmpppmmmmpppStage0Seeds5_checked, bittt_node_rpmpmmpppmmmmpppStage0Seeds6_checked, bittt_node_rpmpmmpppmmmmpppStage0Seeds7_checked]

def bittt_node_rpmpmmpppmmmmpppStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (62459) 125000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨16, true, ((mkRat (151338157) 1250000000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (115813855629) 125000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (377214745741) 500000000000))⟩,
    ⟨47, true, ((mkRat (55706638629) 125000000000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨89, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (368497243) 2500000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨159, true, ((mkRat (279) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (124077321) 156250000))⟩,
    ⟨13, false, ((mkRat (11139) 12500))⟩,
    ⟨17, false, ((mkRat (11139) 12500))⟩,
    ⟨18, false, ((mkRat (9803645541) 12500000000))⟩,
    ⟨19, false, ((mkRat (2394851583) 3125000000))⟩,
    ⟨27, false, ((mkRat (4901839479) 6250000000))⟩,
    ⟨34, false, ((mkRat (989109616551) 1000000000000))⟩,
    ⟨37, false, ((mkRat (199337446113) 250000000000))⟩,
    ⟨38, false, ((mkRat (14702797191) 15625000000))⟩,
    ⟨48, false, ((mkRat (784294332677) 1000000000000))⟩,
    ⟨137, false, ((mkRat (155153) 200000))⟩,
    ⟨138, false, ((mkRat (169650448497) 200000000000))⟩,
    ⟨139, false, ((mkRat (28594357811) 50000000000))⟩,
    ⟨345, false, ((mkRat (337837155379) 500000000000))⟩,
    ⟨347, false, ((mkRat (138961698379) 200000000000))⟩,
    ⟨358, false, ((mkRat (675195803507) 1000000000000))⟩,
    ⟨367, false, ((mkRat (1175594281) 2000000000))⟩,
    ⟨19, true, ((mkRat (30707) 100000))⟩,
    ⟨39, false, ((mkRat (12227) 20000))⟩,
    ⟨15, true, ((mkRat (122723) 1000000))⟩,
    ⟨45, true, ((mkRat (36677) 200000))⟩,
    ⟨57, true, ((mkRat (2993) 25000))⟩,
    ⟨58, true, ((mkRat (8057) 62500))⟩,
    ⟨16, true, ((mkRat (131191) 1000000))⟩,
    ⟨147, true, ((mkRat (26669) 250000))⟩,
    ⟨39, true, ((mkRat (61899) 200000))⟩,
    ⟨379, true, ((mkRat (26669) 250000))⟩,
    ⟨46, true, ((mkRat (76383) 500000))⟩,
    ⟨78, true, ((mkRat (76271) 500000))⟩,
    ⟨178, true, ((mkRat (10717) 100000))⟩,
    ⟨89, true, ((mkRat (121669) 1000000))⟩,
    ⟨58, true, ((mkRat (134661) 1000000))⟩,
    ⟨369, true, ((mkRat (136969) 1000000))⟩,
    ⟨356, true, ((mkRat (138509) 1000000))⟩,
    ⟨67, true, ((mkRat (29519) 200000))⟩,
    ⟨69, true, ((mkRat (31033) 250000))⟩,
    ⟨89, true, ((mkRat (4949) 25000))⟩,
    ⟨167, true, ((mkRat (35653) 250000))⟩,
    ⟨168, true, ((mkRat (41209) 250000))⟩,
    ⟨18, true, ((mkRat (162589) 500000))⟩,
    ⟨489, true, ((mkRat (52983) 500000))⟩,
    ⟨468, true, ((mkRat (19177) 200000))⟩,
    ⟨689, true, ((mkRat (28317) 250000))⟩,
    ⟨179, true, ((mkRat (77419) 500000))⟩,
    ⟨479, true, ((mkRat (150773) 1000000))⟩,
    ⟨18, true, ((mkRat (389027) 1000000))⟩,
    ⟨19, true, ((mkRat (348323) 1000000))⟩,
    ⟨49, true, ((mkRat (2551) 6250))⟩,
    ⟨36, true, ((mkRat (324509) 1000000))⟩,
    ⟨39, false, ((mkRat (298837) 500000))⟩,
    ⟨48, true, ((mkRat (341651) 1000000))⟩,
    ⟨367, false, ((mkRat (540153) 1000000))⟩,
    ⟨139, true, ((mkRat (322969) 1000000))⟩,
    ⟨139, false, ((mkRat (514251) 1000000))⟩,
    ⟨345, true, ((mkRat (324509) 1000000))⟩,
    ⟨348, true, ((mkRat (145983) 500000))⟩,
    ⟨368, true, ((mkRat (343237) 1000000))⟩,
    ⟨359, true, ((mkRat (145287) 1000000))⟩,
    ⟨569, true, ((mkRat (23011) 200000))⟩,
    ⟨679, true, ((mkRat (25083) 250000))⟩,
    ⟨678, true, ((mkRat (2563) 25000))⟩,
    ⟨189, true, ((mkRat (53331) 250000))⟩,
    ⟨489, true, ((mkRat (149473) 1000000))⟩,
    ⟨689, true, ((mkRat (125881) 1000000))⟩,
    ⟨15, true, ((mkRat (2639) 20000))⟩,
    ⟨45, true, ((mkRat (207679) 1000000))⟩,
    ⟨345, false, ((mkRat (333411) 500000))⟩,
    ⟨19, false, ((mkRat (376373) 500000))⟩,
    ⟨379, true, ((mkRat (111497) 1000000))⟩,
    ⟨167, true, ((mkRat (38377) 250000))⟩,
    ⟨468, true, ((mkRat (27839) 200000))⟩,
    ⟨16, true, ((mkRat (155149) 1000000))⟩,
    ⟨46, true, ((mkRat (79091) 500000))⟩,
    ⟨69, true, ((mkRat (124887) 1000000))⟩,
    ⟨179, true, ((mkRat (32119) 200000))⟩,
    ⟨189, true, ((mkRat (9123) 40000))⟩,
    ⟨18, true, ((mkRat (82597) 200000))⟩,
    ⟨19, true, ((mkRat (93259) 250000))⟩,
    ⟨39, false, ((mkRat (592853) 1000000))⟩,
    ⟨48, true, ((mkRat (390377) 1000000))⟩,
    ⟨367, false, ((mkRat (529257) 1000000))⟩,
    ⟨139, false, ((mkRat (503673) 1000000))⟩,
    ⟨347, true, ((mkRat (35527) 100000))⟩,
    ⟨348, true, ((mkRat (335473) 1000000))⟩,
    ⟨15, true, ((mkRat (1369) 10000))⟩,
    ⟨45, true, ((mkRat (209367) 1000000))⟩,
    ⟨58, true, ((mkRat (149399) 1000000))⟩,
    ⟨16, true, ((mkRat (161139) 1000000))⟩,
    ⟨147, true, ((mkRat (111337) 1000000))⟩,
    ⟨167, true, ((mkRat (31559) 200000))⟩,
    ⟨39, true, ((mkRat (360743) 1000000))⟩,
    ⟨46, true, ((mkRat (79209) 500000))⟩,
    ⟨78, true, ((mkRat (80183) 500000))⟩,
    ⟨178, true, ((mkRat (53897) 500000))⟩,
    ⟨369, true, ((mkRat (151229) 1000000))⟩,
    ⟨356, true, ((mkRat (145653) 1000000))⟩,
    ⟨67, true, ((mkRat (7703) 50000))⟩,
    ⟨69, true, ((mkRat (139911) 1000000))⟩,
    ⟨89, true, ((mkRat (209863) 1000000))⟩,
    ⟨168, true, ((mkRat (5517) 31250))⟩,
    ⟨469, true, ((mkRat (50189) 500000))⟩,
    ⟨179, true, ((mkRat (166909) 1000000))⟩,
    ⟨479, true, ((mkRat (170981) 1000000))⟩,
    ⟨19, true, ((mkRat (7881) 20000))⟩,
    ⟨49, true, ((mkRat (426657) 1000000))⟩,
    ⟨48, true, ((mkRat (390613) 1000000))⟩,
    ⟨367, false, ((mkRat (52497) 100000))⟩,
    ⟨139, true, ((mkRat (337229) 1000000))⟩,
    ⟨139, false, ((mkRat (497359) 1000000))⟩,
    ⟨189, false, ((mkRat (52253) 125000))⟩,
    ⟨345, true, ((mkRat (331653) 1000000))⟩,
    ⟨368, true, ((mkRat (37011) 100000))⟩,
    ⟨459, true, ((mkRat (308433) 1000000))⟩,
    ⟨359, true, ((mkRat (152959) 1000000))⟩,
    ⟨468, true, ((mkRat (145699) 1000000))⟩,
    ⟨678, true, ((mkRat (13009) 125000))⟩,
    ⟨489, true, ((mkRat (162897) 1000000))⟩,
    ⟨689, true, ((mkRat (13033) 100000))⟩,
    ⟨45, true, ((mkRat (212269) 1000000))⟩,
    ⟨345, false, ((mkRat (664201) 1000000))⟩,
    ⟨568, true, ((mkRat (5693) 40000))⟩,
    ⟨569, true, ((mkRat (23709) 200000))⟩,
    ⟨679, true, ((mkRat (51123) 500000))⟩,
    ⟨19, false, ((mkRat (15019) 20000))⟩,
    ⟨379, true, ((mkRat (113061) 1000000))⟩,
    ⟨16, true, ((mkRat (83557) 500000))⟩,
    ⟨167, true, ((mkRat (160979) 1000000))⟩,
    ⟨468, true, ((mkRat (151409) 1000000))⟩,
    ⟨46, true, ((mkRat (159449) 1000000))⟩,
    ⟨179, true, ((mkRat (42459) 250000))⟩,
    ⟨189, true, ((mkRat (236773) 1000000))⟩,
    ⟨17, true, ((mkRat (482153) 1000000))⟩,
    ⟨19, true, ((mkRat (16001) 40000))⟩,
    ⟨39, false, ((mkRat (591289) 1000000))⟩,
    ⟨48, true, ((mkRat (201929) 500000))⟩,
    ⟨367, false, ((mkRat (260893) 500000))⟩,
    ⟨139, false, ((mkRat (123217) 250000))⟩,
    ⟨179, false, ((mkRat (13019) 40000))⟩,
    ⟨347, true, ((mkRat (188521) 500000))⟩,
    ⟨348, true, ((mkRat (348897) 1000000))⟩,
    ⟨458, true, ((mkRat (193367) 500000))⟩,
    ⟨15, true, ((mkRat (141507) 1000000))⟩,
    ⟨45, true, ((mkRat (21283) 100000))⟩,
    ⟨57, true, ((mkRat (61891) 500000))⟩,
    ⟨58, true, ((mkRat (151667) 1000000))⟩,
    ⟨16, true, ((mkRat (33953) 200000))⟩,
    ⟨147, true, ((mkRat (55771) 500000))⟩,
    ⟨167, true, ((mkRat (81499) 500000))⟩,
    ⟨39, true, ((mkRat (93627) 250000))⟩,
    ⟨46, true, ((mkRat (19941) 125000))⟩,
    ⟨78, true, ((mkRat (168569) 1000000))⟩,
    ⟨178, true, ((mkRat (107821) 1000000))⟩,
    ⟨179, true, ((mkRat (17131) 100000))⟩,
    ⟨379, true, ((mkRat (113137) 1000000))⟩,
    ⟨369, true, ((mkRat (38583) 250000))⟩,
    ⟨356, true, ((mkRat (146769) 1000000))⟩,
    ⟨67, true, ((mkRat (77937) 500000))⟩,
    ⟨69, true, ((mkRat (28953) 200000))⟩,
    ⟨89, true, ((mkRat (216377) 1000000))⟩,
    ⟨168, true, ((mkRat (179393) 1000000))⟩,
    ⟨469, true, ((mkRat (104163) 1000000))⟩,
    ⟨479, true, ((mkRat (174609) 1000000))⟩,
    ⟨19, true, ((mkRat (40753) 100000))⟩,
    ⟨49, true, ((mkRat (428221) 1000000))⟩,
    ⟨39, false, ((mkRat (591213) 1000000))⟩,
    ⟨48, true, ((mkRat (403937) 1000000))⟩,
    ⟨367, false, ((mkRat (519767) 1000000))⟩,
    ⟨139, true, ((mkRat (85083) 250000))⟩,
    ⟨139, false, ((mkRat (245659) 500000))⟩,
    ⟨189, false, ((mkRat (414921) 1000000))⟩,
    ⟨345, true, ((mkRat (332769) 1000000))⟩,
    ⟨347, true, ((mkRat (190373) 500000))⟩,
    ⟨367, true, ((mkRat (73943) 200000))⟩,
    ⟨368, true, ((mkRat (188831) 500000))⟩,
    ⟨459, true, ((mkRat (78927) 250000))⟩,
    ⟨359, true, ((mkRat (77467) 500000))⟩,
    ⟨679, true, ((mkRat (20457) 200000))⟩,
    ⟨678, true, ((mkRat (21043) 200000))⟩,
    ⟨357, true, ((mkRat (269283) 1000000))⟩,
    ⟨157, false, ((mkRat (192319) 250000))⟩,
    ⟨489, true, ((mkRat (83483) 500000))⟩,
    ⟨689, true, ((mkRat (131939) 1000000))⟩,
    ⟨45, true, ((mkRat (13319) 62500))⟩,
    ⟨345, false, ((mkRat (6633) 10000))⟩,
    ⟨567, true, ((mkRat (39599) 250000))⟩,
    ⟨568, true, ((mkRat (143903) 1000000))⟩,
    ⟨569, true, ((mkRat (7463) 62500))⟩,
    ⟨679, true, ((mkRat (102677) 1000000))⟩,
    ⟨19, false, ((mkRat (750559) 1000000))⟩,
    ⟨379, true, ((mkRat (113401) 1000000))⟩,
    ⟨16, true, ((mkRat (171721) 1000000))⟩,
    ⟨167, true, ((mkRat (163791) 1000000))⟩,
    ⟨468, true, ((mkRat (7777) 50000))⟩,
    ⟨46, true, ((mkRat (159783) 1000000))⟩,
    ⟨179, true, ((mkRat (172831) 1000000))⟩,
    ⟨189, true, ((mkRat (3738) 15625))⟩,
    ⟨17, true, ((mkRat (245693) 500000))⟩,
    ⟨19, true, ((mkRat (204743) 500000))⟩,
    ⟨39, false, ((mkRat (590949) 1000000))⟩,
    ⟨48, true, ((mkRat (408323) 1000000))⟩,
    ⟨367, false, ((mkRat (259487) 500000))⟩,
    ⟨139, false, ((mkRat (489533) 1000000))⟩,
    ⟨179, false, ((mkRat (20127) 62500))⟩,
    ⟨347, true, ((mkRat (38101) 100000))⟩,
    ⟨348, true, ((mkRat (176483) 500000))⟩,
    ⟨458, true, ((mkRat (392443) 1000000))⟩,
    ⟨15, true, ((mkRat (143077) 1000000))⟩,
    ⟨45, true, ((mkRat (213199) 1000000))⟩,
    ⟨57, true, ((mkRat (123853) 1000000))⟩,
    ⟨58, true, ((mkRat (152779) 1000000))⟩,
    ⟨16, true, ((mkRat (172719) 1000000))⟩,
    ⟨147, true, ((mkRat (111551) 1000000))⟩,
    ⟨167, true, ((mkRat (164677) 1000000))⟩,
    ⟨39, true, ((mkRat (377503) 1000000))⟩,
    ⟨46, true, ((mkRat (39949) 250000))⟩,
    ⟨78, true, ((mkRat (34609) 200000))⟩,
    ⟨178, true, ((mkRat (53911) 500000))⟩,
    ⟨179, true, ((mkRat (21661) 125000))⟩,
    ⟨379, true, ((mkRat (57561) 500000))⟩,
    ⟨369, true, ((mkRat (9717) 62500))⟩,
    ⟨356, true, ((mkRat (147033) 1000000))⟩,
    ⟨67, true, ((mkRat (78519) 500000))⟩,
    ⟨69, true, ((mkRat (2284) 15625))⟩,
    ⟨89, true, ((mkRat (43803) 200000))⟩,
    ⟨168, true, ((mkRat (22547) 125000))⟩,
    ⟨469, true, ((mkRat (104959) 1000000))⟩,
    ⟨479, true, ((mkRat (17641) 100000))⟩,
    ⟨19, true, ((mkRat (82379) 200000))⟩,
    ⟨49, true, ((mkRat (428561) 1000000))⟩,
    ⟨39, false, ((mkRat (147307) 250000))⟩,
    ⟨48, true, ((mkRat (25521) 62500))⟩,
    ⟨367, false, ((mkRat (64761) 125000))⟩,
    ⟨139, true, ((mkRat (10671) 31250))⟩,
    ⟨179, false, ((mkRat (319171) 1000000))⟩,
    ⟨139, false, ((mkRat (97471) 200000))⟩,
    ⟨189, false, ((mkRat (413781) 1000000))⟩,
    ⟨345, true, ((mkRat (333033) 1000000))⟩,
    ⟨347, true, ((mkRat (96133) 250000))⟩,
    ⟨367, true, ((mkRat (373271) 1000000))⟩,
    ⟨368, true, ((mkRat (380411) 1000000))⟩,
    ⟨459, true, ((mkRat (317367) 1000000))⟩,
    ⟨359, true, ((mkRat (155419) 1000000))⟩,
    ⟨678, true, ((mkRat (26451) 250000))⟩,
    ⟨357, true, ((mkRat (4216) 15625))⟩,
    ⟨157, false, ((mkRat (153853) 200000))⟩,
    ⟨489, true, ((mkRat (168849) 1000000))⟩,
    ⟨689, true, ((mkRat (16573) 125000))⟩,
    ⟨45, true, ((mkRat (1711) 8000))⟩,
    ⟨57, true, ((mkRat (24843) 200000))⟩,
    ⟨58, true, ((mkRat (76821) 500000))⟩,
    ⟨345, false, ((mkRat (331101) 500000))⟩,
    ⟨567, true, ((mkRat (39931) 250000))⟩,
    ⟨568, true, ((mkRat (14461) 100000))⟩,
    ⟨569, true, ((mkRat (29901) 250000))⟩,
    ⟨679, true, ((mkRat (10289) 100000))⟩,
    ⟨39, true, ((mkRat (379631) 1000000))⟩,
    ⟨19, false, ((mkRat (46901) 62500))⟩,
    ⟨16, true, ((mkRat (3479) 20000))⟩,
    ⟨167, true, ((mkRat (165501) 1000000))⟩,
    ⟨468, true, ((mkRat (78711) 500000))⟩,
    ⟨46, true, ((mkRat (40039) 250000))⟩,
    ⟨179, true, ((mkRat (873) 5000))⟩,
    ⟨189, true, ((mkRat (60089) 250000))⟩,
    ⟨17, true, ((mkRat (496489) 1000000))⟩,
    ⟨19, true, ((mkRat (206563) 500000))⟩,
    ⟨48, true, ((mkRat (205289) 500000))⟩,
    ⟨367, false, ((mkRat (32329) 62500))⟩,
    ⟨139, false, ((mkRat (486043) 1000000))⟩,
    ⟨348, true, ((mkRat (354849) 1000000))⟩,
    ⟨458, true, ((mkRat (49379) 125000))⟩,
    ⟨15, true, ((mkRat (14407) 100000))⟩,
    ⟨16, true, ((mkRat (34931) 200000))⟩,
    ⟨147, true, ((mkRat (1743) 15625))⟩,
    ⟨167, true, ((mkRat (83099) 500000))⟩,
    ⟨78, true, ((mkRat (44021) 250000))⟩,
    ⟨179, true, ((mkRat (175033) 1000000))⟩,
    ⟨379, true, ((mkRat (116087) 1000000))⟩,
    ⟨135, true, ((mkRat (16451) 100000))⟩,
    ⟨369, true, ((mkRat (1949) 12500))⟩,
    ⟨356, true, ((mkRat (147167) 1000000))⟩,
    ⟨67, true, ((mkRat (78859) 500000))⟩,
    ⟨69, true, ((mkRat (36711) 250000))⟩,
    ⟨89, true, ((mkRat (220607) 1000000))⟩,
    ⟨168, true, ((mkRat (181459) 1000000))⟩,
    ⟨469, true, ((mkRat (52761) 500000))⟩,
    ⟨479, true, ((mkRat (177293) 1000000))⟩,
    ⟨19, true, ((mkRat (414499) 1000000))⟩,
    ⟨49, true, ((mkRat (215141) 500000))⟩,
    ⟨39, false, ((mkRat (588263) 1000000))⟩,
    ⟨367, false, ((mkRat (516567) 1000000))⟩,
    ⟨139, true, ((mkRat (2137) 6250))⟩,
    ⟨179, false, ((mkRat (158879) 500000))⟩,
    ⟨139, false, ((mkRat (96929) 200000))⟩,
    ⟨189, false, ((mkRat (413333) 1000000))⟩,
    ⟨345, true, ((mkRat (333167) 1000000))⟩,
    ⟨347, true, ((mkRat (19319) 50000))⟩,
    ⟨367, true, ((mkRat (374897) 1000000))⟩,
    ⟨368, true, ((mkRat (5961) 15625))⟩,
    ⟨459, true, ((mkRat (159063) 500000))⟩,
    ⟨359, true, ((mkRat (3893) 25000))⟩,
    ⟨678, true, ((mkRat (106197) 1000000))⟩,
    ⟨357, true, ((mkRat (67523) 250000))⟩,
    ⟨157, false, ((mkRat (769213) 1000000))⟩,
    ⟨489, true, ((mkRat (169777) 1000000))⟩,
    ⟨689, true, ((mkRat (132933) 1000000))⟩,
    ⟨45, true, ((mkRat (107249) 500000))⟩,
    ⟨57, true, ((mkRat (62209) 500000))⟩,
    ⟨58, true, ((mkRat (77073) 500000))⟩,
    ⟨345, false, ((mkRat (330833) 500000))⟩,
    ⟨567, true, ((mkRat (32081) 200000))⟩,
    ⟨568, true, ((mkRat (144923) 1000000))⟩,
    ⟨569, true, ((mkRat (59847) 500000))⟩,
    ⟨679, true, ((mkRat (20599) 200000))⟩,
    ⟨39, true, ((mkRat (380653) 1000000))⟩,
    ⟨19, false, ((mkRat (750359) 1000000))⟩,
    ⟨16, true, ((mkRat (175423) 1000000))⟩,
    ⟨167, true, ((mkRat (166761) 1000000))⟩,
    ⟨468, true, ((mkRat (79239) 500000))⟩,
    ⟨46, true, ((mkRat (160373) 1000000))⟩,
    ⟨179, true, ((mkRat (21981) 125000))⟩,
    ⟨189, true, ((mkRat (60311) 250000))⟩,
    ⟨17, true, ((mkRat (249951) 500000))⟩,
    ⟨19, true, ((mkRat (415267) 1000000))⟩,
    ⟨48, true, ((mkRat (411851) 1000000))⟩,
    ⟨367, false, ((mkRat (129001) 250000))⟩,
    ⟨139, false, ((mkRat (48383) 100000))⟩,
    ⟨348, true, ((mkRat (355777) 1000000))⟩,
    ⟨358, true, ((mkRat (8543) 25000))⟩,
    ⟨458, true, ((mkRat (396401) 1000000))⟩,
    ⟨15, true, ((mkRat (28929) 200000))⟩,
    ⟨16, true, ((mkRat (87933) 500000))⟩,
    ⟨167, true, ((mkRat (83599) 500000))⟩,
    ⟨359, true, ((mkRat (155779) 1000000))⟩,
    ⟨78, true, ((mkRat (35573) 200000))⟩,
    ⟨179, true, ((mkRat (88069) 500000))⟩,
    ⟨379, true, ((mkRat (116563) 1000000))⟩,
    ⟨135, true, ((mkRat (164953) 1000000))⟩,
    ⟨369, true, ((mkRat (78081) 500000))⟩,
    ⟨356, true, ((mkRat (147243) 1000000))⟩,
    ⟨67, true, ((mkRat (31629) 200000))⟩,
    ⟨69, true, ((mkRat (147191) 1000000))⟩,
    ⟨89, true, ((mkRat (221493) 1000000))⟩,
    ⟨168, true, ((mkRat (182089) 1000000))⟩,
    ⟨469, true, ((mkRat (105817) 1000000))⟩,
    ⟨479, true, ((mkRat (711) 4000))⟩,
    ⟨19, true, ((mkRat (416057) 1000000))⟩,
    ⟨49, true, ((mkRat (431247) 1000000))⟩,
    ⟨39, false, ((mkRat (587787) 1000000))⟩,
    ⟨367, false, ((mkRat (515567) 1000000))⟩,
    ⟨139, true, ((mkRat (171081) 500000))⟩,
    ⟨179, false, ((mkRat (3963) 12500))⟩,
    ⟨139, false, ((mkRat (60383) 125000))⟩,
    ⟨189, false, ((mkRat (413091) 1000000))⟩,
    ⟨345, true, ((mkRat (333243) 1000000))⟩,
    ⟨347, true, ((mkRat (387313) 1000000))⟩,
    ⟨358, true, ((mkRat (341779) 1000000))⟩,
    ⟨367, true, ((mkRat (9393) 25000))⟩,
    ⟨368, true, ((mkRat (76419) 200000))⟩,
    ⟨459, true, ((mkRat (318511) 1000000))⟩,
    ⟨359, true, ((mkRat (38967) 250000))⟩,
    ⟨678, true, ((mkRat (4257) 40000))⟩,
    ⟨357, true, ((mkRat (270233) 1000000))⟩,
    ⟨157, false, ((mkRat (24037) 31250))⟩,
    ⟨489, true, ((mkRat (170261) 1000000))⟩,
    ⟨689, true, ((mkRat (16641) 125000))⟩,
    ⟨45, true, ((mkRat (8593) 40000))⟩,
    ⟨57, true, ((mkRat (124519) 1000000))⟩,
    ⟨58, true, ((mkRat (154411) 1000000))⟩,
    ⟨345, false, ((mkRat (661401) 1000000))⟩,
    ⟨567, true, ((mkRat (16077) 100000))⟩,
    ⟨568, true, ((mkRat (145089) 1000000))⟩,
    ⟨569, true, ((mkRat (5987) 50000))⟩,
    ⟨679, true, ((mkRat (103049) 1000000))⟩,
    ⟨39, true, ((mkRat (47647) 125000))⟩,
    ⟨19, false, ((mkRat (750329) 1000000))⟩,
    ⟨359, true, ((mkRat (155949) 1000000))⟩,
    ⟨16, true, ((mkRat (176297) 1000000))⟩,
    ⟨167, true, ((mkRat (167519) 1000000))⟩,
    ⟨468, true, ((mkRat (159077) 1000000))⟩,
    ⟨46, true, ((mkRat (160483) 1000000))⟩,
    ⟨179, true, ((mkRat (176587) 1000000))⟩,
    ⟨189, true, ((mkRat (9671) 40000))⟩,
    ⟨17, true, ((mkRat (501961) 1000000))⟩,
    ⟨19, true, ((mkRat (52061) 125000))⟩,
    ⟨48, true, ((mkRat (5157) 12500))⟩,
    ⟨367, false, ((mkRat (257623) 500000))⟩,
    ⟨139, false, ((mkRat (96523) 200000))⟩,
    ⟨348, true, ((mkRat (356261) 1000000))⟩,
    ⟨358, true, ((mkRat (341949) 1000000))⟩,
    ⟨458, true, ((mkRat (198583) 500000))⟩,
    ⟨16, true, ((mkRat (5517) 31250))⟩,
    ⟨167, true, ((mkRat (83881) 500000))⟩,
    ⟨359, true, ((mkRat (156017) 1000000))⟩,
    ⟨78, true, ((mkRat (22359) 125000))⟩,
    ⟨179, true, ((mkRat (11047) 62500))⟩,
    ⟨379, true, ((mkRat (14603) 125000))⟩,
    ⟨135, true, ((mkRat (5163) 31250))⟩,
    ⟨369, true, ((mkRat (19537) 125000))⟩,
    ⟨356, true, ((mkRat (147283) 1000000))⟩,
    ⟨67, true, ((mkRat (15839) 100000))⟩,
    ⟨69, true, ((mkRat (147383) 1000000))⟩,
    ⟨89, true, ((mkRat (221993) 1000000))⟩,
    ⟨168, true, ((mkRat (182423) 1000000))⟩,
    ⟨469, true, ((mkRat (105967) 1000000))⟩,
    ⟨479, true, ((mkRat (89) 500))⟩,
    ⟨19, true, ((mkRat (416927) 1000000))⟩,
    ⟨49, true, ((mkRat (431723) 1000000))⟩,
    ⟨39, false, ((mkRat (293763) 500000))⟩,
    ⟨367, false, ((mkRat (515003) 1000000))⟩,
    ⟨139, true, ((mkRat (42787) 125000))⟩,
    ⟨179, false, ((mkRat (63329) 200000))⟩,
    ⟨139, false, ((mkRat (482189) 1000000))⟩,
    ⟨189, false, ((mkRat (412957) 1000000))⟩,
    ⟨345, true, ((mkRat (333283) 1000000))⟩,
    ⟨347, true, ((mkRat (24239) 62500))⟩,
    ⟨358, true, ((mkRat (342017) 1000000))⟩,
    ⟨367, true, ((mkRat (376169) 1000000))⟩,
    ⟨368, true, ((mkRat (47803) 125000))⟩,
    ⟨459, true, ((mkRat (318707) 1000000))⟩,
    ⟨678, true, ((mkRat (53277) 500000))⟩,
    ⟨357, true, ((mkRat (270309) 1000000))⟩,
    ⟨157, false, ((mkRat (769169) 1000000))⟩,
    ⟨489, true, ((mkRat (85263) 500000))⟩,
    ⟨689, true, ((mkRat (33309) 250000))⟩,
    ⟨45, true, ((mkRat (53749) 250000))⟩,
    ⟨57, true, ((mkRat (62287) 500000))⟩,
    ⟨58, true, ((mkRat (77279) 500000))⟩,
    ⟨345, false, ((mkRat (132251) 200000))⟩,
    ⟨567, true, ((mkRat (160977) 1000000))⟩,
    ⟨568, true, ((mkRat (72591) 500000))⟩,
    ⟨569, true, ((mkRat (119763) 1000000))⟩,
    ⟨679, true, ((mkRat (103079) 1000000))⟩,
    ⟨39, true, ((mkRat (47683) 125000))⟩,
    ⟨19, false, ((mkRat (93789) 125000))⟩,
    ⟨359, true, ((mkRat (4879) 31250))⟩,
    ⟨16, true, ((mkRat (11049) 62500))⟩,
    ⟨167, true, ((mkRat (83971) 500000))⟩,
    ⟨468, true, ((mkRat (39853) 250000))⟩,
    ⟨46, true, ((mkRat (160543) 1000000))⟩,
    ⟨179, true, ((mkRat (177001) 1000000))⟩,
    ⟨189, true, ((mkRat (242069) 1000000))⟩,
    ⟨17, true, ((mkRat (125779) 250000))⟩,
    ⟨19, true, ((mkRat (417167) 1000000))⟩,
    ⟨48, true, ((mkRat (82591) 200000))⟩,
    ⟨367, false, ((mkRat (514823) 1000000))⟩,
    ⟨139, false, ((mkRat (24097) 50000))⟩,
    ⟨348, true, ((mkRat (178263) 500000))⟩,
    ⟨358, true, ((mkRat (21383) 62500))⟩,
    ⟨458, true, ((mkRat (198797) 500000))⟩,
    ⟨16, true, ((mkRat (88461) 500000))⟩,
    ⟨167, true, ((mkRat (168077) 1000000))⟩,
    ⟨359, true, ((mkRat (156173) 1000000))⟩,
    ⟨78, true, ((mkRat (35887) 200000))⟩,
    ⟨179, true, ((mkRat (88547) 500000))⟩,
    ⟨379, true, ((mkRat (116969) 1000000))⟩,
    ⟨135, true, ((mkRat (165363) 1000000))⟩,
    ⟨369, true, ((mkRat (156371) 1000000))⟩,
    ⟨356, true, ((mkRat (29461) 200000))⟩,
    ⟨67, true, ((mkRat (158527) 1000000))⟩,
    ⟨69, true, ((mkRat (14749) 100000))⟩,
    ⟨89, true, ((mkRat (3473) 15625))⟩,
    ⟨168, true, ((mkRat (11413) 62500))⟩,
    ⟨469, true, ((mkRat (2121) 20000))⟩,
    ⟨479, true, ((mkRat (178139) 1000000))⟩,
    ⟨19, true, ((mkRat (104353) 250000))⟩,
    ⟨49, true, ((mkRat (26999) 62500))⟩,
    ⟨39, false, ((mkRat (587381) 1000000))⟩,
    ⟨367, false, ((mkRat (8042) 15625))⟩,
    ⟨139, true, ((mkRat (342371) 1000000))⟩,
    ⟨179, false, ((mkRat (12657) 40000))⟩,
    ⟨139, false, ((mkRat (240851) 500000))⟩,
    ⟨189, false, ((mkRat (206441) 500000))⟩,
    ⟨345, true, ((mkRat (66661) 200000))⟩,
    ⟨347, true, ((mkRat (97027) 250000))⟩,
    ⟨358, true, ((mkRat (342173) 1000000))⟩,
    ⟨367, true, ((mkRat (376419) 1000000))⟩,
    ⟨368, true, ((mkRat (382607) 1000000))⟩,
    ⟨459, true, ((mkRat (318813) 1000000))⟩,
    ⟨678, true, ((mkRat (106627) 1000000))⟩,
    ⟨357, true, ((mkRat (270351) 1000000))⟩,
    ⟨157, false, ((mkRat (769161) 1000000))⟩,
    ⟨489, true, ((mkRat (170673) 1000000))⟩,
    ⟨689, true, ((mkRat (66649) 500000))⟩,
    ⟨45, true, ((mkRat (21509) 100000))⟩,
    ⟨57, true, ((mkRat (24921) 200000))⟩,
    ⟨58, true, ((mkRat (154641) 1000000))⟩,
    ⟨345, false, ((mkRat (330587) 500000))⟩,
    ⟨567, true, ((mkRat (161099) 1000000))⟩,
    ⟨568, true, ((mkRat (145233) 1000000))⟩,
    ⟨569, true, ((mkRat (3743) 31250))⟩,
    ⟨679, true, ((mkRat (20619) 200000))⟩,
    ⟨39, true, ((mkRat (3053) 8000))⟩,
    ⟨19, false, ((mkRat (750303) 1000000))⟩,
    ⟨359, true, ((mkRat (156237) 1000000))⟩,
    ⟨16, true, ((mkRat (177057) 1000000))⟩,
    ⟨167, true, ((mkRat (84089) 500000))⟩,
    ⟨468, true, ((mkRat (159599) 1000000))⟩,
    ⟨46, true, ((mkRat (2509) 15625))⟩,
    ⟨179, true, ((mkRat (11077) 62500))⟩,
    ⟨189, true, ((mkRat (30279) 125000))⟩,
    ⟨17, true, ((mkRat (251881) 500000))⟩,
    ⟨19, true, ((mkRat (417547) 1000000))⟩,
    ⟨48, true, ((mkRat (16527) 40000))⟩,
    ⟨367, false, ((mkRat (514587) 1000000))⟩,
    ⟨139, false, ((mkRat (120391) 250000))⟩,
    ⟨348, true, ((mkRat (356673) 1000000))⟩,
    ⟨358, true, ((mkRat (342237) 1000000))⟩,
    ⟨458, true, ((mkRat (49729) 125000))⟩,
    ⟨16, true, ((mkRat (88567) 500000))⟩,
    ⟨167, true, ((mkRat (42063) 250000))⟩,
    ⟨359, true, ((mkRat (156263) 1000000))⟩,
    ⟨78, true, ((mkRat (179749) 1000000))⟩,
    ⟨179, true, ((mkRat (44321) 250000))⟩,
    ⟨379, true, ((mkRat (2341) 20000))⟩,
    ⟨135, true, ((mkRat (82723) 500000))⟩,
    ⟨369, true, ((mkRat (156413) 1000000))⟩,
    ⟨356, true, ((mkRat (73659) 500000))⟩,
    ⟨67, true, ((mkRat (31721) 200000))⟩,
    ⟨69, true, ((mkRat (2951) 20000))⟩,
    ⟨89, true, ((mkRat (55607) 250000))⟩,
    ⟨469, true, ((mkRat (6631) 62500))⟩,
    ⟨479, true, ((mkRat (22277) 125000))⟩,
    ⟨19, true, ((mkRat (104421) 250000))⟩,
    ⟨49, true, ((mkRat (432129) 1000000))⟩,
    ⟨39, false, ((mkRat (5873) 10000))⟩,
    ⟨367, false, ((mkRat (514513) 1000000))⟩,
    ⟨139, true, ((mkRat (342413) 1000000))⟩,
    ⟨179, false, ((mkRat (158151) 500000))⟩,
    ⟨139, false, ((mkRat (481431) 1000000))⟩,
    ⟨189, false, ((mkRat (10321) 25000))⟩,
    ⟨345, true, ((mkRat (166659) 500000))⟩,
    ⟨347, true, ((mkRat (194133) 500000))⟩,
    ⟨358, true, ((mkRat (342263) 1000000))⟩,
    ⟨367, true, ((mkRat (188279) 500000))⟩,
    ⟨368, true, ((mkRat (382711) 1000000))⟩,
    ⟨459, true, ((mkRat (39859) 125000))⟩,
    ⟨678, true, ((mkRat (106667) 1000000))⟩,
    ⟨357, true, ((mkRat (2163) 8000))⟩,
    ⟨157, false, ((mkRat (192289) 250000))⟩,
    ⟨489, true, ((mkRat (34151) 200000))⟩,
    ⟨689, true, ((mkRat (33333) 250000))⟩,
    ⟨45, true, ((mkRat (215143) 1000000))⟩,
    ⟨57, true, ((mkRat (62311) 500000))⟩,
    ⟨58, true, ((mkRat (154687) 1000000))⟩,
    ⟨345, false, ((mkRat (661129) 1000000))⟩,
    ⟨567, true, ((mkRat (161167) 1000000))⟩,
    ⟨568, true, ((mkRat (72631) 500000))⟩,
    ⟨569, true, ((mkRat (119783) 1000000))⟩,
    ⟨679, true, ((mkRat (1611) 15625))⟩,
    ⟨359, true, ((mkRat (156299) 1000000))⟩,
    ⟨16, true, ((mkRat (177209) 1000000))⟩,
    ⟨167, true, ((mkRat (168309) 1000000))⟩,
    ⟨468, true, ((mkRat (19963) 125000))⟩,
    ⟨46, true, ((mkRat (80297) 500000))⟩,
    ⟨179, true, ((mkRat (177361) 1000000))⟩,
    ⟨17, true, ((mkRat (504123) 1000000))⟩,
    ⟨19, true, ((mkRat (417759) 1000000))⟩,
    ⟨48, true, ((mkRat (206649) 500000))⟩,
    ⟨367, false, ((mkRat (64307) 125000))⟩,
    ⟨139, false, ((mkRat (240677) 500000))⟩,
    ⟨348, true, ((mkRat (71351) 200000))⟩,
    ⟨358, true, ((mkRat (342299) 1000000))⟩,
    ⟨458, true, ((mkRat (198983) 500000))⟩,
    ⟨16, true, ((mkRat (44313) 250000))⟩,
    ⟨167, true, ((mkRat (168351) 1000000))⟩,
    ⟨359, true, ((mkRat (78157) 500000))⟩,
    ⟨78, true, ((mkRat (7197) 40000))⟩,
    ⟨179, true, ((mkRat (17739) 100000))⟩,
    ⟨379, true, ((mkRat (23419) 200000))⟩,
    ⟨369, true, ((mkRat (39109) 250000))⟩,
    ⟨356, true, ((mkRat (5893) 40000))⟩,
    ⟨67, true, ((mkRat (19831) 125000))⟩,
    ⟨89, true, ((mkRat (55629) 250000))⟩,
    ⟨168, true, ((mkRat (182769) 1000000))⟩,
    ⟨469, true, ((mkRat (106121) 1000000))⟩,
    ⟨479, true, ((mkRat (178259) 1000000))⟩,
    ⟨17, true, ((mkRat (504251) 1000000))⟩,
    ⟨18, true, ((mkRat (453021) 1000000))⟩,
    ⟨39, false, ((mkRat (117451) 200000))⟩,
    ⟨367, false, ((mkRat (257207) 500000))⟩,
    ⟨139, true, ((mkRat (85609) 250000))⟩,
    ⟨139, false, ((mkRat (1504) 3125))⟩,
    ⟨345, true, ((mkRat (13333) 40000))⟩,
    ⟨347, true, ((mkRat (194177) 500000))⟩,
    ⟨367, true, ((mkRat (75327) 200000))⟩,
    ⟨459, true, ((mkRat (39863) 125000))⟩,
    ⟨357, true, ((mkRat (270389) 1000000))⟩,
    ⟨157, false, ((mkRat (384577) 500000))⟩,
    ⟨35, false, ((mkRat (337941) 1000000))⟩,
    ⟨57, true, ((mkRat (15579) 125000))⟩,
    ⟨567, true, ((mkRat (32241) 200000))⟩,
    ⟨679, true, ((mkRat (103109) 1000000))⟩,
    ⟨39, true, ((mkRat (95441) 250000))⟩,
    ⟨167, true, ((mkRat (84191) 500000))⟩,
    ⟨468, true, ((mkRat (79881) 500000))⟩,
    ⟨179, true, ((mkRat (177433) 1000000))⟩]
theorem bittt_node_rpmpmmpppmmmmpppStage0Records_eq : bittt_node_rpmpmmpppmmmmpppStage0Records = bittt_node_rpmpmmpppmmmmpppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmmpppStage0Area0_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area1_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area2_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area3_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area4_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area5_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area6_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area7_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area8_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area9_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area10_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area11_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area12_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area13_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area14_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area15_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area16_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area17_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area18_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area19_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area20_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area21_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area22_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area23_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area24_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area25_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area26_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area27_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area28_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area29_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area30_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area31_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area32_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area33_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area34_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area35_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area36_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area37_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area38_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area39_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area40_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area41_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area42_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (504,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area43_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (516,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area44_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (528,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area45_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (540,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area46_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (552,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area47_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (564,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area48_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records (576,3) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Area_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.area.check .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmmpppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 12), (552, 12), (564, 12), (576, 3)] bittt_node_rpmpmmpppmmmmpppStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpppmmmmpppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmpppStage0Area0_checked, bittt_node_rpmpmmpppmmmmpppStage0Area1_checked, bittt_node_rpmpmmpppmmmmpppStage0Area2_checked, bittt_node_rpmpmmpppmmmmpppStage0Area3_checked, bittt_node_rpmpmmpppmmmmpppStage0Area4_checked, bittt_node_rpmpmmpppmmmmpppStage0Area5_checked, bittt_node_rpmpmmpppmmmmpppStage0Area6_checked, bittt_node_rpmpmmpppmmmmpppStage0Area7_checked, bittt_node_rpmpmmpppmmmmpppStage0Area8_checked, bittt_node_rpmpmmpppmmmmpppStage0Area9_checked, bittt_node_rpmpmmpppmmmmpppStage0Area10_checked, bittt_node_rpmpmmpppmmmmpppStage0Area11_checked, bittt_node_rpmpmmpppmmmmpppStage0Area12_checked, bittt_node_rpmpmmpppmmmmpppStage0Area13_checked, bittt_node_rpmpmmpppmmmmpppStage0Area14_checked, bittt_node_rpmpmmpppmmmmpppStage0Area15_checked, bittt_node_rpmpmmpppmmmmpppStage0Area16_checked, bittt_node_rpmpmmpppmmmmpppStage0Area17_checked, bittt_node_rpmpmmpppmmmmpppStage0Area18_checked, bittt_node_rpmpmmpppmmmmpppStage0Area19_checked, bittt_node_rpmpmmpppmmmmpppStage0Area20_checked, bittt_node_rpmpmmpppmmmmpppStage0Area21_checked, bittt_node_rpmpmmpppmmmmpppStage0Area22_checked, bittt_node_rpmpmmpppmmmmpppStage0Area23_checked, bittt_node_rpmpmmpppmmmmpppStage0Area24_checked, bittt_node_rpmpmmpppmmmmpppStage0Area25_checked, bittt_node_rpmpmmpppmmmmpppStage0Area26_checked, bittt_node_rpmpmmpppmmmmpppStage0Area27_checked, bittt_node_rpmpmmpppmmmmpppStage0Area28_checked, bittt_node_rpmpmmpppmmmmpppStage0Area29_checked, bittt_node_rpmpmmpppmmmmpppStage0Area30_checked, bittt_node_rpmpmmpppmmmmpppStage0Area31_checked, bittt_node_rpmpmmpppmmmmpppStage0Area32_checked, bittt_node_rpmpmmpppmmmmpppStage0Area33_checked, bittt_node_rpmpmmpppmmmmpppStage0Area34_checked, bittt_node_rpmpmmpppmmmmpppStage0Area35_checked, bittt_node_rpmpmmpppmmmmpppStage0Area36_checked, bittt_node_rpmpmmpppmmmmpppStage0Area37_checked, bittt_node_rpmpmmpppmmmmpppStage0Area38_checked, bittt_node_rpmpmmpppmmmmpppStage0Area39_checked, bittt_node_rpmpmmpppmmmmpppStage0Area40_checked, bittt_node_rpmpmmpppmmmmpppStage0Area41_checked, bittt_node_rpmpmmpppmmmmpppStage0Area42_checked, bittt_node_rpmpmmpppmmmmpppStage0Area43_checked, bittt_node_rpmpmmpppmmmmpppStage0Area44_checked, bittt_node_rpmpmmpppmmmmpppStage0Area45_checked, bittt_node_rpmpmmpppmmmmpppStage0Area46_checked, bittt_node_rpmpmmpppmmmmpppStage0Area47_checked, bittt_node_rpmpmmpppmmmmpppStage0Area48_checked]

theorem bittt_node_rpmpmmpppmmmmpppStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppStage0.coordinate.factors (16,4)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Factors_checked : bittt_node_rpmpmmpppmmmmpppStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmpppStage0Factors0_checked, bittt_node_rpmpmmpppmmmmpppStage0Factors1_checked, bittt_node_rpmpmmpppmmmmpppStage0Factors2_checked]

def bittt_node_rpmpmmpppmmmmpppStage0CutData1 : List Cut := (bittt_node_rpmpmmpppmmmmpppStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmmmmpppStage0CutBox1 : Box := [((mkRat (257363) 500000), (mkRat (11139) 12500)), ((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (122121) 500000), (mkRat (75527) 125000)), ((mkRat (29621) 250000), (mkRat (487) 1000)), ((mkRat (2423) 10000), (mkRat (514499) 1000000)), ((mkRat (366619) 1000000), (mkRat (159093) 200000)), ((mkRat (50047) 62500), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (491833) 1000000), (mkRat (214997) 250000)), ((mkRat (374679) 1000000), (mkRat (731593) 1000000))]
theorem bittt_node_rpmpmmpppmmmmpppStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0CutData1 = some bittt_node_rpmpmmpppmmmmpppStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpppStage0CutData2 : List Cut := (bittt_node_rpmpmmpppmmmmpppStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmmmmpppStage0CutBox2 : Box := [((mkRat (257363) 500000), (mkRat (11139) 12500)), ((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (124703) 500000), (mkRat (75527) 125000)), ((mkRat (29621) 250000), (mkRat (450399) 1000000)), ((mkRat (242537) 1000000), (mkRat (514499) 1000000)), ((mkRat (366619) 1000000), (mkRat (397029) 500000)), ((mkRat (50047) 62500), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (491833) 1000000), (mkRat (849059) 1000000)), ((mkRat (374679) 1000000), (mkRat (731593) 1000000))]
theorem bittt_node_rpmpmmpppmmmmpppStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpppStage0CutBox1 bittt_node_rpmpmmpppmmmmpppStage0CutData2 = some bittt_node_rpmpmmpppmmmmpppStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpppStage0CutData3 : List Cut := (bittt_node_rpmpmmpppmmmmpppStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmmmmpppStage0CutBox3 : Box := [((mkRat (257363) 500000), (mkRat (11139) 12500)), ((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (124703) 500000), (mkRat (75527) 125000)), ((mkRat (29621) 250000), (mkRat (450399) 1000000)), ((mkRat (242537) 1000000), (mkRat (514499) 1000000)), ((mkRat (396591) 1000000), (mkRat (720071) 1000000)), ((mkRat (50047) 62500), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (491833) 1000000), (mkRat (849059) 1000000)), ((mkRat (254367) 500000), (mkRat (354139) 500000))]
theorem bittt_node_rpmpmmpppmmmmpppStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpppStage0CutBox2 bittt_node_rpmpmmpppmmmmpppStage0CutData3 = some bittt_node_rpmpmmpppmmmmpppStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpppStage0CutData4 : List Cut := (bittt_node_rpmpmmpppmmmmpppStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmmmmpppStage0CutBox4 : Box := [((mkRat (257363) 500000), (mkRat (11139) 12500)), ((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (2499) 10000), (mkRat (75527) 125000)), ((mkRat (119027) 1000000), (mkRat (450399) 1000000)), ((mkRat (255917) 1000000), (mkRat (514499) 1000000)), ((mkRat (396591) 1000000), (mkRat (720071) 1000000)), ((mkRat (50047) 62500), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (257063) 500000), (mkRat (842039) 1000000)), ((mkRat (254367) 500000), (mkRat (354139) 500000))]
theorem bittt_node_rpmpmmpppmmmmpppStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpppStage0CutBox3 bittt_node_rpmpmmpppmmmmpppStage0CutData4 = some bittt_node_rpmpmmpppmmmmpppStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpppStage0CutData5 : List Cut := (bittt_node_rpmpmmpppmmmmpppStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpppmmmmpppStage0CutBox5 : Box := [((mkRat (257363) 500000), (mkRat (11139) 12500)), ((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (2499) 10000), (mkRat (150947) 250000)), ((mkRat (119027) 1000000), (mkRat (450399) 1000000)), ((mkRat (255917) 1000000), (mkRat (514499) 1000000)), ((mkRat (396591) 1000000), (mkRat (179981) 250000)), ((mkRat (50047) 62500), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (568523) 1000000), (mkRat (842039) 1000000)), ((mkRat (102323) 200000), (mkRat (141487) 200000))]
theorem bittt_node_rpmpmmpppmmmmpppStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpppStage0CutBox4 bittt_node_rpmpmmpppmmmmpppStage0CutData5 = some bittt_node_rpmpmmpppmmmmpppStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpppStage0CutData6 : List Cut := (bittt_node_rpmpmmpppmmmmpppStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpppmmmmpppStage0CutBox6 : Box := [((mkRat (257363) 500000), (mkRat (11139) 12500)), ((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (249947) 1000000), (mkRat (150947) 250000)), ((mkRat (59539) 500000), (mkRat (5629) 12500)), ((mkRat (4003) 15625), (mkRat (514499) 1000000)), ((mkRat (396591) 1000000), (mkRat (179981) 250000)), ((mkRat (50047) 62500), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (568523) 1000000), (mkRat (841653) 1000000)), ((mkRat (102323) 200000), (mkRat (141487) 200000))]
theorem bittt_node_rpmpmmpppmmmmpppStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpppStage0CutBox5 bittt_node_rpmpmmpppmmmmpppStage0CutData6 = some bittt_node_rpmpmmpppmmmmpppStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpppStage0CutData7 : List Cut := (bittt_node_rpmpmmpppmmmmpppStage0.coordinate.updates.drop 30).take 4
def bittt_node_rpmpmmpppmmmmpppStage0CutBox7 : Box := [((mkRat (257363) 500000), (mkRat (11139) 12500)), ((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (249947) 1000000), (mkRat (150937) 250000)), ((mkRat (59539) 500000), (mkRat (5629) 12500)), ((mkRat (4003) 15625), (mkRat (514499) 1000000)), ((mkRat (396591) 1000000), (mkRat (179981) 250000)), ((mkRat (50047) 62500), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (71393) 125000), (mkRat (841653) 1000000)), ((mkRat (511773) 1000000), (mkRat (353703) 500000))]
theorem bittt_node_rpmpmmpppmmmmpppStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpppStage0CutBox6 bittt_node_rpmpmmpppmmmmpppStage0CutData7 = some bittt_node_rpmpmmpppmmmmpppStage0CutBox7 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0.coordinate.updates = some bittt_node_rpmpmmpppmmmmpppStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmmmmpppStage0CutData1 ++ (bittt_node_rpmpmmpppmmmmpppStage0CutData2 ++ (bittt_node_rpmpmmpppmmmmpppStage0CutData3 ++ (bittt_node_rpmpmmpppmmmmpppStage0CutData4 ++ (bittt_node_rpmpmmpppmmmmpppStage0CutData5 ++ (bittt_node_rpmpmmpppmmmmpppStage0CutData6 ++ (bittt_node_rpmpmmpppmmmmpppStage0CutData7))))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmmmmpppStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmmmmpppStage0CutBox7 = bittt_node_rpmpmmpppmmmmpppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpppStage0Input updates = some bittt_node_rpmpmmpppmmmmpppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmmmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpppStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpppStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpppStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpppStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpppStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpppStage0Cut6_checked (bittt_node_rpmpmmpppmmmmpppStage0Cut7_checked))))))))

theorem bittt_node_rpmpmmpppmmmmpppStage0Coordinate_checked :
    bittt_node_rpmpmmpppmmmmpppStage0.coordinate.check .bittt bittt_node_rpmpmmpppmmmmpppStage0Input bittt_node_rpmpmmpppmmmmpppStage0Facts5 bittt_node_rpmpmmpppmmmmpppStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmmmpppStage0Factors_checked bittt_node_rpmpmmpppmmmmpppStage0Cuts_checked

theorem bittt_node_rpmpmmpppmmmmpppStage0_checked : bittt_node_rpmpmmpppmmmmpppStage0.check .bittt bittt_node_rpmpmmpppmmmmpppStage0Input (Bracket.fact (1, 6, 9) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmmmpppStage0Signs_checked bittt_node_rpmpmmpppmmmmpppStage0Area_checked (bittt_node_rpmpmmpppmmmmpppStage0Records_eq ▸ bittt_node_rpmpmmpppmmmmpppStage0Coordinate_checked)

def bittt_node_rpmpmmpppmmmmpppStage1Input : Box := [((mkRat (257363) 500000), (mkRat (11139) 12500)), ((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (249947) 1000000), (mkRat (150937) 250000)), ((mkRat (59539) 500000), (mkRat (5629) 12500)), ((mkRat (4003) 15625), (mkRat (514499) 1000000)), ((mkRat (396591) 1000000), (mkRat (179981) 250000)), ((mkRat (50047) 62500), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (71393) 125000), (mkRat (841653) 1000000)), ((mkRat (511773) 1000000), (mkRat (353703) 500000))]

def bittt_node_rpmpmmpppmmmmpppStage1Facts0 : List SFact := (Bracket.fact (1, 6, 9) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))))

def bittt_node_rpmpmmpppmmmmpppStage1SignData1 : List SignStep := (bittt_node_rpmpmmpppmmmmpppStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmmpppStage1Facts1 : List SFact := bittt_node_rpmpmmpppmmmmpppStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpppStage1Facts0
theorem bittt_node_rpmpmmpppmmmmpppStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts0 bittt_node_rpmpmmpppmmmmpppStage1SignData1 = some bittt_node_rpmpmmpppmmmmpppStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpppStage1SignData2 : List SignStep := (bittt_node_rpmpmmpppmmmmpppStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmmpppStage1Facts2 : List SFact := bittt_node_rpmpmmpppmmmmpppStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpppStage1Facts1
theorem bittt_node_rpmpmmpppmmmmpppStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts1 bittt_node_rpmpmmpppmmmmpppStage1SignData2 = some bittt_node_rpmpmmpppmmmmpppStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpppStage1SignData3 : List SignStep := (bittt_node_rpmpmmpppmmmmpppStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmmpppStage1Facts3 : List SFact := bittt_node_rpmpmmpppmmmmpppStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpppStage1Facts2
theorem bittt_node_rpmpmmpppmmmmpppStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts2 bittt_node_rpmpmmpppmmmmpppStage1SignData3 = some bittt_node_rpmpmmpppmmmmpppStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpppStage1SignData4 : List SignStep := (bittt_node_rpmpmmpppmmmmpppStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmmpppStage1Facts4 : List SFact := bittt_node_rpmpmmpppmmmmpppStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpppStage1Facts3
theorem bittt_node_rpmpmmpppmmmmpppStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts3 bittt_node_rpmpmmpppmmmmpppStage1SignData4 = some bittt_node_rpmpmmpppmmmmpppStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpppStage1SignData5 : List SignStep := (bittt_node_rpmpmmpppmmmmpppStage1.signs.drop 32).take 7
def bittt_node_rpmpmmpppmmmmpppStage1Facts5 : List SFact := bittt_node_rpmpmmpppmmmmpppStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpppStage1Facts4
theorem bittt_node_rpmpmmpppmmmmpppStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts4 bittt_node_rpmpmmpppmmmmpppStage1SignData5 = some bittt_node_rpmpmmpppmmmmpppStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts0 bittt_node_rpmpmmpppmmmmpppStage1.signs = some bittt_node_rpmpmmpppmmmmpppStage1Facts5 := by
  let chunks := bittt_node_rpmpmmpppmmmmpppStage1SignData1 ++ (bittt_node_rpmpmmpppmmmmpppStage1SignData2 ++ (bittt_node_rpmpmmpppmmmmpppStage1SignData3 ++ (bittt_node_rpmpmmpppmmmmpppStage1SignData4 ++ (bittt_node_rpmpmmpppmmmmpppStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmmpppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts0 steps = some bittt_node_rpmpmmpppmmmmpppStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmmpppStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmpppStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmpppStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmpppStage1Signs4_checked (bittt_node_rpmpmmpppmmmmpppStage1Signs5_checked)))))

theorem bittt_node_rpmpmmpppmmmmpppStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Seeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Seeds7_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppStage1.area.seeds (56,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Seeds_checked : bittt_node_rpmpmmpppmmmmpppStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmpppStage1Seeds0_checked, bittt_node_rpmpmmpppmmmmpppStage1Seeds1_checked, bittt_node_rpmpmmpppmmmmpppStage1Seeds2_checked, bittt_node_rpmpmmpppmmmmpppStage1Seeds3_checked, bittt_node_rpmpmmpppmmmmpppStage1Seeds4_checked, bittt_node_rpmpmmpppmmmmpppStage1Seeds5_checked, bittt_node_rpmpmmpppmmmmpppStage1Seeds6_checked, bittt_node_rpmpmmpppmmmmpppStage1Seeds7_checked]

def bittt_node_rpmpmmpppmmmmpppStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (257363) 500000))⟩,
    ⟨15, true, ((mkRat (64327109761) 500000000000))⟩,
    ⟨16, true, ((mkRat (1030224089) 7812500000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (115813855629) 125000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (377214745741) 500000000000))⟩,
    ⟨39, true, ((mkRat (177561430167) 500000000000))⟩,
    ⟨47, true, ((mkRat (56655138629) 125000000000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (36478623167) 125000000000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (1862974709) 12500000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (124077321) 156250000))⟩,
    ⟨13, false, ((mkRat (11139) 12500))⟩,
    ⟨17, false, ((mkRat (11139) 12500))⟩,
    ⟨18, false, ((mkRat (9803645541) 12500000000))⟩,
    ⟨19, false, ((mkRat (9375172767) 12500000000))⟩,
    ⟨27, false, ((mkRat (4901839479) 6250000000))⟩,
    ⟨34, false, ((mkRat (989109616551) 1000000000000))⟩,
    ⟨37, false, ((mkRat (49784870221) 62500000000))⟩,
    ⟨38, false, ((mkRat (14702797191) 15625000000))⟩,
    ⟨48, false, ((mkRat (784294332677) 1000000000000))⟩,
    ⟨137, false, ((mkRat (155153) 200000))⟩,
    ⟨138, false, ((mkRat (846447553911) 1000000000000))⟩,
    ⟨139, false, ((mkRat (538068299957) 1000000000000))⟩,
    ⟨345, false, ((mkRat (335249562413) 500000000000))⟩,
    ⟨347, false, ((mkRat (138961698379) 200000000000))⟩,
    ⟨367, false, ((mkRat (901594083) 1562500000))⟩,
    ⟨19, true, ((mkRat (79467) 250000))⟩,
    ⟨39, false, ((mkRat (305279) 500000))⟩,
    ⟨45, true, ((mkRat (185577) 1000000))⟩,
    ⟨57, true, ((mkRat (959) 8000))⟩,
    ⟨89, true, ((mkRat (64771) 500000))⟩,
    ⟨16, true, ((mkRat (28781) 200000))⟩,
    ⟨147, true, ((mkRat (13363) 125000))⟩,
    ⟨379, true, ((mkRat (13363) 125000))⟩,
    ⟨46, true, ((mkRat (154249) 1000000))⟩,
    ⟨78, true, ((mkRat (76779) 500000))⟩,
    ⟨178, true, ((mkRat (67) 625))⟩,
    ⟨58, true, ((mkRat (67757) 500000))⟩,
    ⟨369, true, ((mkRat (137903) 1000000))⟩,
    ⟨356, true, ((mkRat (13861) 100000))⟩,
    ⟨67, true, ((mkRat (5987) 40000))⟩,
    ⟨69, true, ((mkRat (25337) 200000))⟩,
    ⟨89, true, ((mkRat (20013) 100000))⟩,
    ⟨167, true, ((mkRat (9067) 62500))⟩,
    ⟨168, true, ((mkRat (167317) 1000000))⟩,
    ⟨18, true, ((mkRat (84071) 250000))⟩,
    ⟨489, true, ((mkRat (111479) 1000000))⟩,
    ⟨468, true, ((mkRat (9677) 100000))⟩,
    ⟨689, true, ((mkRat (113403) 1000000))⟩,
    ⟨179, true, ((mkRat (157667) 1000000))⟩,
    ⟨18, true, ((mkRat (202111) 500000))⟩,
    ⟨19, true, ((mkRat (36359) 100000))⟩,
    ⟨49, true, ((mkRat (51119) 125000))⟩,
    ⟨39, false, ((mkRat (298327) 500000))⟩,
    ⟨48, true, ((mkRat (344019) 1000000))⟩,
    ⟨367, false, ((mkRat (537693) 1000000))⟩,
    ⟨139, true, ((mkRat (323903) 1000000))⟩,
    ⟨139, false, ((mkRat (255597) 500000))⟩,
    ⟨345, true, ((mkRat (32461) 100000))⟩,
    ⟨348, true, ((mkRat (297479) 1000000))⟩,
    ⟨368, true, ((mkRat (172153) 500000))⟩,
    ⟨359, true, ((mkRat (7537) 50000))⟩,
    ⟨679, true, ((mkRat (25167) 250000))⟩,
    ⟨678, true, ((mkRat (102907) 1000000))⟩,
    ⟨189, true, ((mkRat (53893) 250000))⟩,
    ⟨489, true, ((mkRat (75281) 500000))⟩,
    ⟨689, true, ((mkRat (126757) 1000000))⟩,
    ⟨45, true, ((mkRat (208157) 1000000))⟩,
    ⟨345, false, ((mkRat (666271) 1000000))⟩,
    ⟨379, true, ((mkRat (111837) 1000000))⟩,
    ⟨16, true, ((mkRat (159789) 1000000))⟩,
    ⟨167, true, ((mkRat (154941) 1000000))⟩,
    ⟨468, true, ((mkRat (2198) 15625))⟩,
    ⟨46, true, ((mkRat (7919) 50000))⟩,
    ⟨179, true, ((mkRat (81079) 500000))⟩,
    ⟨189, true, ((mkRat (45913) 200000))⟩,
    ⟨18, true, ((mkRat (210053) 500000))⟩,
    ⟨19, true, ((mkRat (189737) 500000))⟩,
    ⟨39, false, ((mkRat (591721) 1000000))⟩,
    ⟨48, true, ((mkRat (98013) 250000))⟩,
    ⟨367, false, ((mkRat (32989) 62500))⟩,
    ⟨139, false, ((mkRat (50177) 100000))⟩,
    ⟨348, true, ((mkRat (168281) 500000))⟩,
    ⟨15, true, ((mkRat (7027) 50000))⟩,
    ⟨45, true, ((mkRat (52473) 250000))⟩,
    ⟨58, true, ((mkRat (75013) 500000))⟩,
    ⟨16, true, ((mkRat (82867) 500000))⟩,
    ⟨147, true, ((mkRat (3487) 31250))⟩,
    ⟨167, true, ((mkRat (158683) 1000000))⟩,
    ⟨39, true, ((mkRat (5687) 15625))⟩,
    ⟨46, true, ((mkRat (79311) 500000))⟩,
    ⟨78, true, ((mkRat (161677) 1000000))⟩,
    ⟨178, true, ((mkRat (107827) 1000000))⟩,
    ⟨369, true, ((mkRat (151597) 1000000))⟩,
    ⟨356, true, ((mkRat (7287) 50000))⟩,
    ⟨67, true, ((mkRat (156591) 1000000))⟩,
    ⟨69, true, ((mkRat (143323) 1000000))⟩,
    ⟨89, true, ((mkRat (26551) 125000))⟩,
    ⟨168, true, ((mkRat (44501) 250000))⟩,
    ⟨179, true, ((mkRat (10587) 62500))⟩,
    ⟨479, true, ((mkRat (171429) 1000000))⟩,
    ⟨19, true, ((mkRat (402057) 1000000))⟩,
    ⟨49, true, ((mkRat (427789) 1000000))⟩,
    ⟨48, true, ((mkRat (196147) 500000))⟩,
    ⟨367, false, ((mkRat (262041) 500000))⟩,
    ⟨139, true, ((mkRat (337597) 1000000))⟩,
    ⟨139, false, ((mkRat (61817) 125000))⟩,
    ⟨189, false, ((mkRat (415851) 1000000))⟩,
    ⟨345, true, ((mkRat (16587) 50000))⟩,
    ⟨368, true, ((mkRat (185677) 500000))⟩,
    ⟨359, true, ((mkRat (7669) 50000))⟩,
    ⟨468, true, ((mkRat (29259) 200000))⟩,
    ⟨678, true, ((mkRat (104349) 1000000))⟩,
    ⟨489, true, ((mkRat (163457) 1000000))⟩,
    ⟨689, true, ((mkRat (32671) 250000))⟩,
    ⟨45, true, ((mkRat (212853) 1000000))⟩,
    ⟨345, false, ((mkRat (663579) 1000000))⟩,
    ⟨568, true, ((mkRat (142671) 1000000))⟩,
    ⟨679, true, ((mkRat (102299) 1000000))⟩,
    ⟨379, true, ((mkRat (56671) 500000))⟩,
    ⟨16, true, ((mkRat (34481) 200000))⟩,
    ⟨167, true, ((mkRat (32473) 200000))⟩,
    ⟨468, true, ((mkRat (38013) 250000))⟩,
    ⟨46, true, ((mkRat (499) 3125))⟩,
    ⟨179, true, ((mkRat (8529) 50000))⟩,
    ⟨17, true, ((mkRat (491361) 1000000))⟩,
    ⟨18, true, ((mkRat (443409) 1000000))⟩,
    ⟨19, true, ((mkRat (51091) 125000))⟩,
    ⟨39, false, ((mkRat (73777) 125000))⟩,
    ⟨48, true, ((mkRat (101183) 250000))⟩,
    ⟨367, false, ((mkRat (1301) 2500))⟩,
    ⟨139, false, ((mkRat (491843) 1000000))⟩,
    ⟨179, false, ((mkRat (162413) 500000))⟩,
    ⟨348, true, ((mkRat (349457) 1000000))⟩,
    ⟨458, true, ((mkRat (387723) 1000000))⟩,
    ⟨15, true, ((mkRat (36377) 250000))⟩,
    ⟨45, true, ((mkRat (53349) 250000))⟩,
    ⟨57, true, ((mkRat (124007) 1000000))⟩,
    ⟨58, true, ((mkRat (19043) 125000))⟩,
    ⟨16, true, ((mkRat (174611) 1000000))⟩,
    ⟨147, true, ((mkRat (111791) 1000000))⟩,
    ⟨167, true, ((mkRat (81739) 500000))⟩,
    ⟨39, true, ((mkRat (377217) 1000000))⟩,
    ⟨46, true, ((mkRat (39939) 250000))⟩,
    ⟨78, true, ((mkRat (171551) 1000000))⟩,
    ⟨178, true, ((mkRat (53927) 500000))⟩,
    ⟨179, true, ((mkRat (17203) 100000))⟩,
    ⟨379, true, ((mkRat (113971) 1000000))⟩,
    ⟨135, true, ((mkRat (82061) 500000))⟩,
    ⟨369, true, ((mkRat (154677) 1000000))⟩,
    ⟨356, true, ((mkRat (7343) 50000))⟩,
    ⟨67, true, ((mkRat (158553) 1000000))⟩,
    ⟨69, true, ((mkRat (18503) 125000))⟩,
    ⟨89, true, ((mkRat (219559) 1000000))⟩,
    ⟨168, true, ((mkRat (22623) 125000))⟩,
    ⟨179, true, ((mkRat (173167) 1000000))⟩,
    ⟨479, true, ((mkRat (175129) 1000000))⟩,
    ⟨19, true, ((mkRat (83127) 200000))⟩,
    ⟨49, true, ((mkRat (214647) 500000))⟩,
    ⟨39, false, ((mkRat (589587) 1000000))⟩,
    ⟨48, true, ((mkRat (50601) 125000))⟩,
    ⟨367, false, ((mkRat (519287) 1000000))⟩,
    ⟨139, true, ((mkRat (340677) 1000000))⟩,
    ⟨179, false, ((mkRat (321117) 1000000))⟩,
    ⟨139, false, ((mkRat (488627) 1000000))⟩,
    ⟨189, false, ((mkRat (412771) 1000000))⟩,
    ⟨345, true, ((mkRat (16643) 50000))⟩,
    ⟨347, true, ((mkRat (3821) 10000))⟩,
    ⟨367, true, ((mkRat (370947) 1000000))⟩,
    ⟨368, true, ((mkRat (378361) 1000000))⟩,
    ⟨359, true, ((mkRat (38823) 250000))⟩,
    ⟨679, true, ((mkRat (51253) 500000))⟩,
    ⟨678, true, ((mkRat (105671) 1000000))⟩,
    ⟨357, true, ((mkRat (134737) 500000))⟩,
    ⟨157, false, ((mkRat (384561) 500000))⟩,
    ⟨489, true, ((mkRat (33511) 200000))⟩,
    ⟨689, true, ((mkRat (132317) 1000000))⟩,
    ⟨45, true, ((mkRat (213861) 1000000))⟩,
    ⟨57, true, ((mkRat (124139) 1000000))⟩,
    ⟨58, true, ((mkRat (76817) 500000))⟩,
    ⟨345, false, ((mkRat (662401) 1000000))⟩,
    ⟨567, true, ((mkRat (159611) 1000000))⟩,
    ⟨568, true, ((mkRat (144213) 1000000))⟩,
    ⟨679, true, ((mkRat (51369) 500000))⟩,
    ⟨39, true, ((mkRat (38039) 100000))⟩,
    ⟨16, true, ((mkRat (88537) 500000))⟩,
    ⟨167, true, ((mkRat (165047) 1000000))⟩,
    ⟨468, true, ((mkRat (31249) 200000))⟩,
    ⟨46, true, ((mkRat (80053) 500000))⟩,
    ⟨179, true, ((mkRat (173527) 1000000))⟩,
    ⟨189, true, ((mkRat (239869) 1000000))⟩,
    ⟨17, true, ((mkRat (250337) 500000))⟩,
    ⟨18, true, ((mkRat (225529) 500000))⟩,
    ⟨19, true, ((mkRat (209049) 500000))⟩,
    ⟨48, true, ((mkRat (409351) 1000000))⟩,
    ⟨367, false, ((mkRat (258859) 500000))⟩,
    ⟨139, false, ((mkRat (488267) 1000000))⟩,
    ⟨348, true, ((mkRat (70711) 200000))⟩,
    ⟨358, true, ((mkRat (85323) 250000))⟩,
    ⟨458, true, ((mkRat (196729) 500000))⟩,
    ⟨15, true, ((mkRat (147141) 1000000))⟩,
    ⟨16, true, ((mkRat (88837) 500000))⟩,
    ⟨147, true, ((mkRat (559) 5000))⟩,
    ⟨167, true, ((mkRat (165237) 1000000))⟩,
    ⟨359, true, ((mkRat (77697) 500000))⟩,
    ⟨78, true, ((mkRat (88119) 500000))⟩,
    ⟨178, true, ((mkRat (6741) 62500))⟩,
    ⟨179, true, ((mkRat (34819) 200000))⟩,
    ⟨379, true, ((mkRat (115981) 1000000))⟩,
    ⟨135, true, ((mkRat (165251) 1000000))⟩,
    ⟨369, true, ((mkRat (15589) 100000))⟩,
    ⟨356, true, ((mkRat (73573) 500000))⟩,
    ⟨67, true, ((mkRat (2498) 15625))⟩,
    ⟨69, true, ((mkRat (37381) 250000))⟩,
    ⟨89, true, ((mkRat (111149) 500000))⟩,
    ⟨168, true, ((mkRat (45523) 250000))⟩,
    ⟨179, true, ((mkRat (175057) 1000000))⟩,
    ⟨479, true, ((mkRat (176967) 1000000))⟩,
    ⟨19, true, ((mkRat (210099) 500000))⟩,
    ⟨49, true, ((mkRat (429923) 1000000))⟩,
    ⟨39, false, ((mkRat (587577) 1000000))⟩,
    ⟨367, false, ((mkRat (64691) 125000))⟩,
    ⟨139, true, ((mkRat (34189) 100000))⟩,
    ⟨179, false, ((mkRat (158947) 500000))⟩,
    ⟨139, false, ((mkRat (484727) 1000000))⟩,
    ⟨189, false, ((mkRat (205779) 500000))⟩,
    ⟨345, true, ((mkRat (166573) 500000))⟩,
    ⟨347, true, ((mkRat (96487) 250000))⟩,
    ⟨358, true, ((mkRat (170697) 500000))⟩,
    ⟨367, true, ((mkRat (374609) 1000000))⟩,
    ⟨368, true, ((mkRat (381207) 1000000))⟩,
    ⟨359, true, ((mkRat (77903) 500000))⟩,
    ⟨678, true, ((mkRat (106283) 1000000))⟩,
    ⟨357, true, ((mkRat (270037) 1000000))⟩,
    ⟨157, false, ((mkRat (769103) 1000000))⟩,
    ⟨489, true, ((mkRat (169481) 1000000))⟩,
    ⟨689, true, ((mkRat (2078) 15625))⟩,
    ⟨45, true, ((mkRat (53673) 250000))⟩,
    ⟨57, true, ((mkRat (31141) 250000))⟩,
    ⟨58, true, ((mkRat (154593) 1000000))⟩,
    ⟨345, false, ((mkRat (661283) 1000000))⟩,
    ⟨567, true, ((mkRat (160919) 1000000))⟩,
    ⟨568, true, ((mkRat (72473) 500000))⟩,
    ⟨679, true, ((mkRat (25739) 250000))⟩,
    ⟨39, true, ((mkRat (382809) 1000000))⟩,
    ⟨359, true, ((mkRat (156049) 1000000))⟩,
    ⟨16, true, ((mkRat (287) 1600))⟩,
    ⟨167, true, ((mkRat (166737) 1000000))⟩,
    ⟨468, true, ((mkRat (158137) 1000000))⟩,
    ⟨46, true, ((mkRat (160493) 1000000))⟩,
    ⟨179, true, ((mkRat (175429) 1000000))⟩,
    ⟨189, true, ((mkRat (241099) 1000000))⟩,
    ⟨17, true, ((mkRat (7906) 15625))⟩,
    ⟨19, true, ((mkRat (421899) 1000000))⟩,
    ⟨48, true, ((mkRat (41163) 100000))⟩,
    ⟨367, false, ((mkRat (129007) 250000))⟩,
    ⟨139, false, ((mkRat (96871) 200000))⟩,
    ⟨348, true, ((mkRat (355481) 1000000))⟩,
    ⟨358, true, ((mkRat (342049) 1000000))⟩,
    ⟨458, true, ((mkRat (396083) 1000000))⟩,
    ⟨16, true, ((mkRat (179839) 1000000))⟩,
    ⟨167, true, ((mkRat (166937) 1000000))⟩,
    ⟨359, true, ((mkRat (156313) 1000000))⟩,
    ⟨78, true, ((mkRat (179579) 1000000))⟩,
    ⟨179, true, ((mkRat (10999) 62500))⟩,
    ⟨379, true, ((mkRat (3657) 31250))⟩,
    ⟨135, true, ((mkRat (82981) 500000))⟩,
    ⟨369, true, ((mkRat (156359) 1000000))⟩,
    ⟨356, true, ((mkRat (147293) 1000000))⟩,
    ⟨67, true, ((mkRat (160611) 1000000))⟩,
    ⟨69, true, ((mkRat (37561) 250000))⟩,
    ⟨89, true, ((mkRat (112023) 500000))⟩,
    ⟨168, true, ((mkRat (91667) 500000))⟩,
    ⟨479, true, ((mkRat (35579) 200000))⟩,
    ⟨19, true, ((mkRat (423083) 1000000))⟩,
    ⟨49, true, ((mkRat (431933) 1000000))⟩,
    ⟨39, false, ((mkRat (293267) 500000))⟩,
    ⟨367, false, ((mkRat (128957) 250000))⟩,
    ⟨139, true, ((mkRat (342359) 1000000))⟩,
    ⟨179, false, ((mkRat (158191) 500000))⟩,
    ⟨139, false, ((mkRat (482757) 1000000))⟩,
    ⟨189, false, ((mkRat (411089) 1000000))⟩,
    ⟨345, true, ((mkRat (333293) 1000000))⟩,
    ⟨347, true, ((mkRat (387919) 1000000))⟩,
    ⟨358, true, ((mkRat (342313) 1000000))⟩,
    ⟨367, true, ((mkRat (376339) 1000000))⟩,
    ⟨368, true, ((mkRat (382351) 1000000))⟩,
    ⟨678, true, ((mkRat (106711) 1000000))⟩,
    ⟨357, true, ((mkRat (10813) 40000))⟩,
    ⟨157, false, ((mkRat (769041) 1000000))⟩,
    ⟨489, true, ((mkRat (34091) 200000))⟩,
    ⟨689, true, ((mkRat (133371) 1000000))⟩,
    ⟨45, true, ((mkRat (6731) 31250))⟩,
    ⟨57, true, ((mkRat (24957) 200000))⟩,
    ⟨58, true, ((mkRat (31029) 200000))⟩,
    ⟨345, false, ((mkRat (660701) 1000000))⟩,
    ⟨567, true, ((mkRat (40417) 250000))⟩,
    ⟨568, true, ((mkRat (454) 3125))⟩,
    ⟨679, true, ((mkRat (51533) 500000))⟩,
    ⟨39, true, ((mkRat (4799) 12500))⟩,
    ⟨19, false, ((mkRat (187501) 250000))⟩,
    ⟨359, true, ((mkRat (9793) 62500))⟩,
    ⟨16, true, ((mkRat (90331) 500000))⟩,
    ⟨167, true, ((mkRat (41899) 250000))⟩,
    ⟨468, true, ((mkRat (3181) 20000))⟩,
    ⟨46, true, ((mkRat (160733) 1000000))⟩,
    ⟨179, true, ((mkRat (176687) 1000000))⟩,
    ⟨189, true, ((mkRat (48419) 200000))⟩,
    ⟨17, true, ((mkRat (508869) 1000000))⟩,
    ⟨19, true, ((mkRat (211953) 500000))⟩,
    ⟨48, true, ((mkRat (412783) 1000000))⟩,
    ⟨367, false, ((mkRat (515169) 1000000))⟩,
    ⟨139, false, ((mkRat (241027) 500000))⟩,
    ⟨348, true, ((mkRat (71291) 200000))⟩,
    ⟨358, true, ((mkRat (10709) 31250))⟩,
    ⟨458, true, ((mkRat (39733) 100000))⟩,
    ⟨16, true, ((mkRat (36217) 200000))⟩,
    ⟨167, true, ((mkRat (20997) 125000))⟩,
    ⟨359, true, ((mkRat (156839) 1000000))⟩,
    ⟨78, true, ((mkRat (36257) 200000))⟩,
    ⟨179, true, ((mkRat (177) 1000))⟩,
    ⟨379, true, ((mkRat (117493) 1000000))⟩,
    ⟨135, true, ((mkRat (83173) 500000))⟩,
    ⟨369, true, ((mkRat (78311) 500000))⟩,
    ⟨356, true, ((mkRat (9211) 62500))⟩,
    ⟨67, true, ((mkRat (161059) 1000000))⟩,
    ⟨69, true, ((mkRat (37653) 250000))⟩,
    ⟨89, true, ((mkRat (56227) 250000))⟩,
    ⟨168, true, ((mkRat (91997) 500000))⟩,
    ⟨479, true, ((mkRat (8917) 50000))⟩,
    ⟨19, true, ((mkRat (424697) 1000000))⟩,
    ⟨49, true, ((mkRat (27061) 62500))⟩,
    ⟨39, false, ((mkRat (117213) 200000))⟩,
    ⟨367, false, ((mkRat (514789) 1000000))⟩,
    ⟨139, true, ((mkRat (171311) 500000))⟩,
    ⟨179, false, ((mkRat (6313) 20000))⟩,
    ⟨139, false, ((mkRat (60159) 125000))⟩,
    ⟨189, false, ((mkRat (205413) 500000))⟩,
    ⟨345, true, ((mkRat (5209) 15625))⟩,
    ⟨347, true, ((mkRat (388833) 1000000))⟩,
    ⟨358, true, ((mkRat (342839) 1000000))⟩,
    ⟨367, true, ((mkRat (377181) 1000000))⟩,
    ⟨368, true, ((mkRat (382993) 1000000))⟩,
    ⟨678, true, ((mkRat (10693) 100000))⟩,
    ⟨357, true, ((mkRat (270469) 1000000))⟩,
    ⟨157, false, ((mkRat (769009) 1000000))⟩,
    ⟨489, true, ((mkRat (170927) 1000000))⟩,
    ⟨689, true, ((mkRat (133571) 1000000))⟩,
    ⟨45, true, ((mkRat (21573) 100000))⟩,
    ⟨57, true, ((mkRat (24977) 200000))⟩,
    ⟨58, true, ((mkRat (77703) 500000))⟩,
    ⟨345, false, ((mkRat (330219) 500000))⟩,
    ⟨567, true, ((mkRat (162083) 1000000))⟩,
    ⟨568, true, ((mkRat (29091) 200000))⟩,
    ⟨679, true, ((mkRat (103119) 1000000))⟩,
    ⟨39, true, ((mkRat (384467) 1000000))⟩,
    ⟨19, false, ((mkRat (749971) 1000000))⟩,
    ⟨359, true, ((mkRat (157049) 1000000))⟩,
    ⟨16, true, ((mkRat (45383) 250000))⟩,
    ⟨167, true, ((mkRat (16831) 100000))⟩,
    ⟨468, true, ((mkRat (159607) 1000000))⟩,
    ⟨46, true, ((mkRat (32169) 200000))⟩,
    ⟨179, true, ((mkRat (177431) 1000000))⟩,
    ⟨189, true, ((mkRat (48529) 200000))⟩,
    ⟨17, true, ((mkRat (510901) 1000000))⟩,
    ⟨19, true, ((mkRat (53143) 125000))⟩,
    ⟨48, true, ((mkRat (103363) 250000))⟩,
    ⟨367, false, ((mkRat (102891) 200000))⟩,
    ⟨139, false, ((mkRat (480841) 1000000))⟩,
    ⟨348, true, ((mkRat (356927) 1000000))⟩,
    ⟨358, true, ((mkRat (343049) 1000000))⟩,
    ⟨458, true, ((mkRat (199031) 500000))⟩,
    ⟨16, true, ((mkRat (181781) 1000000))⟩,
    ⟨167, true, ((mkRat (5267) 31250))⟩,
    ⟨359, true, ((mkRat (78567) 500000))⟩,
    ⟨78, true, ((mkRat (5697) 31250))⟩,
    ⟨179, true, ((mkRat (111) 625))⟩,
    ⟨379, true, ((mkRat (29441) 250000))⟩,
    ⟨135, true, ((mkRat (83303) 500000))⟩,
    ⟨369, true, ((mkRat (31351) 200000))⟩,
    ⟨356, true, ((mkRat (147417) 1000000))⟩,
    ⟨67, true, ((mkRat (20163) 125000))⟩,
    ⟨69, true, ((mkRat (15081) 100000))⟩,
    ⟨89, true, ((mkRat (225419) 1000000))⟩,
    ⟨168, true, ((mkRat (184333) 1000000))⟩,
    ⟨479, true, ((mkRat (17859) 100000))⟩,
    ⟨19, true, ((mkRat (425591) 1000000))⟩,
    ⟨49, true, ((mkRat (86689) 200000))⟩,
    ⟨39, false, ((mkRat (292897) 500000))⟩,
    ⟨367, false, ((mkRat (514221) 1000000))⟩,
    ⟨139, true, ((mkRat (68551) 200000))⟩,
    ⟨179, false, ((mkRat (157623) 500000))⟩,
    ⟨139, false, ((mkRat (480401) 1000000))⟩,
    ⟨189, false, ((mkRat (410693) 1000000))⟩,
    ⟨345, true, ((mkRat (333417) 1000000))⟩,
    ⟨347, true, ((mkRat (194677) 500000))⟩,
    ⟨358, true, ((mkRat (171567) 500000))⟩,
    ⟨367, true, ((mkRat (188819) 500000))⟩,
    ⟨368, true, ((mkRat (191663) 500000))⟩,
    ⟨678, true, ((mkRat (107061) 1000000))⟩,
    ⟨357, true, ((mkRat (270547) 1000000))⟩,
    ⟨157, false, ((mkRat (153799) 200000))⟩,
    ⟨489, true, ((mkRat (17119) 100000))⟩,
    ⟨689, true, ((mkRat (66841) 500000))⟩,
    ⟨45, true, ((mkRat (43181) 200000))⟩,
    ⟨57, true, ((mkRat (124943) 1000000))⟩,
    ⟨58, true, ((mkRat (155559) 1000000))⟩,
    ⟨345, false, ((mkRat (330143) 500000))⟩,
    ⟨567, true, ((mkRat (40577) 250000))⟩,
    ⟨568, true, ((mkRat (2911) 20000))⟩,
    ⟨679, true, ((mkRat (103149) 1000000))⟩,
    ⟨39, true, ((mkRat (192383) 500000))⟩,
    ⟨19, false, ((mkRat (374977) 500000))⟩,
    ⟨359, true, ((mkRat (157251) 1000000))⟩,
    ⟨16, true, ((mkRat (91017) 500000))⟩,
    ⟨167, true, ((mkRat (168731) 1000000))⟩,
    ⟨468, true, ((mkRat (31987) 200000))⟩,
    ⟨46, true, ((mkRat (160907) 1000000))⟩,
    ⟨179, true, ((mkRat (177853) 1000000))⟩,
    ⟨189, true, ((mkRat (121473) 500000))⟩,
    ⟨17, true, ((mkRat (512069) 1000000))⟩,
    ⟨19, true, ((mkRat (106461) 250000))⟩,
    ⟨48, true, ((mkRat (206921) 500000))⟩,
    ⟨367, false, ((mkRat (257017) 500000))⟩,
    ⟨139, false, ((mkRat (120037) 250000))⟩,
    ⟨348, true, ((mkRat (35719) 100000))⟩,
    ⟨358, true, ((mkRat (343251) 1000000))⟩,
    ⟨458, true, ((mkRat (79697) 200000))⟩,
    ⟨16, true, ((mkRat (182179) 1000000))⟩,
    ⟨167, true, ((mkRat (168869) 1000000))⟩,
    ⟨359, true, ((mkRat (157299) 1000000))⟩,
    ⟨78, true, ((mkRat (91441) 500000))⟩,
    ⟨179, true, ((mkRat (177949) 1000000))⟩,
    ⟨379, true, ((mkRat (117911) 1000000))⟩,
    ⟨135, true, ((mkRat (33351) 200000))⟩,
    ⟨369, true, ((mkRat (4901) 31250))⟩,
    ⟨356, true, ((mkRat (1843) 12500))⟩,
    ⟨67, true, ((mkRat (161447) 1000000))⟩,
    ⟨69, true, ((mkRat (150921) 1000000))⟩,
    ⟨89, true, ((mkRat (112853) 500000))⟩,
    ⟨168, true, ((mkRat (184527) 1000000))⟩,
    ⟨479, true, ((mkRat (178729) 1000000))⟩,
    ⟨19, true, ((mkRat (4261) 10000))⟩,
    ⟨49, true, ((mkRat (108429) 250000))⟩,
    ⟨39, false, ((mkRat (585647) 1000000))⟩,
    ⟨367, false, ((mkRat (64237) 125000))⟩,
    ⟨139, true, ((mkRat (21427) 62500))⟩,
    ⟨179, false, ((mkRat (157511) 500000))⟩,
    ⟨139, false, ((mkRat (95981) 200000))⟩,
    ⟨189, false, ((mkRat (51327) 125000))⟩,
    ⟨345, true, ((mkRat (1042) 3125))⟩,
    ⟨347, true, ((mkRat (9741) 25000))⟩,
    ⟨358, true, ((mkRat (343299) 1000000))⟩,
    ⟨367, true, ((mkRat (94473) 250000))⟩,
    ⟨368, true, ((mkRat (191757) 500000))⟩,
    ⟨678, true, ((mkRat (21427) 200000))⟩,
    ⟨357, true, ((mkRat (27059) 100000))⟩,
    ⟨157, false, ((mkRat (384493) 500000))⟩,
    ⟨489, true, ((mkRat (171337) 1000000))⟩,
    ⟨689, true, ((mkRat (26749) 200000))⟩,
    ⟨45, true, ((mkRat (108001) 500000))⟩,
    ⟨57, true, ((mkRat (62487) 500000))⟩,
    ⟨58, true, ((mkRat (38911) 250000))⟩,
    ⟨345, false, ((mkRat (660203) 1000000))⟩,
    ⟨567, true, ((mkRat (40609) 250000))⟩,
    ⟨568, true, ((mkRat (145603) 1000000))⟩,
    ⟨679, true, ((mkRat (20633) 200000))⟩,
    ⟨39, true, ((mkRat (96233) 250000))⟩,
    ⟨359, true, ((mkRat (78683) 500000))⟩,
    ⟨16, true, ((mkRat (182321) 1000000))⟩,
    ⟨167, true, ((mkRat (168973) 1000000))⟩,
    ⟨468, true, ((mkRat (1281) 8000))⟩,
    ⟨46, true, ((mkRat (8047) 50000))⟩,
    ⟨179, true, ((mkRat (178091) 1000000))⟩,
    ⟨189, true, ((mkRat (60779) 250000))⟩,
    ⟨17, true, ((mkRat (512741) 1000000))⟩,
    ⟨19, true, ((mkRat (213121) 500000))⟩,
    ⟨48, true, ((mkRat (82813) 200000))⟩,
    ⟨367, false, ((mkRat (8028) 15625))⟩,
    ⟨139, false, ((mkRat (479763) 1000000))⟩,
    ⟨348, true, ((mkRat (357337) 1000000))⟩,
    ⟨358, true, ((mkRat (171683) 500000))⟩,
    ⟨458, true, ((mkRat (49841) 125000))⟩,
    ⟨16, true, ((mkRat (91201) 500000))⟩,
    ⟨167, true, ((mkRat (169051) 1000000))⟩,
    ⟨359, true, ((mkRat (157393) 1000000))⟩,
    ⟨78, true, ((mkRat (183211) 1000000))⟩,
    ⟨179, true, ((mkRat (35629) 200000))⟩,
    ⟨379, true, ((mkRat (23599) 200000))⟩,
    ⟨135, true, ((mkRat (166841) 1000000))⟩,
    ⟨369, true, ((mkRat (251) 1600))⟩,
    ⟨356, true, ((mkRat (147453) 1000000))⟩,
    ⟨67, true, ((mkRat (20191) 125000))⟩,
    ⟨69, true, ((mkRat (150983) 1000000))⟩,
    ⟨89, true, ((mkRat (22587) 100000))⟩,
    ⟨479, true, ((mkRat (22351) 125000))⟩,
    ⟨19, true, ((mkRat (85277) 200000))⟩,
    ⟨49, true, ((mkRat (433863) 1000000))⟩,
    ⟨39, false, ((mkRat (585563) 1000000))⟩,
    ⟨367, false, ((mkRat (256857) 500000))⟩,
    ⟨139, true, ((mkRat (2743) 8000))⟩,
    ⟨179, false, ((mkRat (62979) 200000))⟩,
    ⟨139, false, ((mkRat (3837) 8000))⟩,
    ⟨189, false, ((mkRat (410573) 1000000))⟩,
    ⟨345, true, ((mkRat (333453) 1000000))⟩,
    ⟨347, true, ((mkRat (389803) 1000000))⟩,
    ⟨358, true, ((mkRat (343393) 1000000))⟩,
    ⟨367, true, ((mkRat (75607) 200000))⟩,
    ⟨357, true, ((mkRat (54123) 200000))⟩,
    ⟨157, false, ((mkRat (384491) 500000))⟩,
    ⟨489, true, ((mkRat (171421) 1000000))⟩,
    ⟨45, true, ((mkRat (27007) 125000))⟩,
    ⟨345, false, ((mkRat (165039) 250000))⟩,
    ⟨567, true, ((mkRat (162507) 1000000))⟩,
    ⟨679, true, ((mkRat (51587) 500000))⟩,
    ⟨359, true, ((mkRat (157431) 1000000))⟩,
    ⟨16, true, ((mkRat (91241) 500000))⟩,
    ⟨167, true, ((mkRat (16911) 100000))⟩,
    ⟨468, true, ((mkRat (160233) 1000000))⟩,
    ⟨46, true, ((mkRat (503) 3125))⟩,
    ⟨179, true, ((mkRat (7129) 40000))⟩,
    ⟨17, true, ((mkRat (3207) 6250))⟩,
    ⟨19, true, ((mkRat (85293) 200000))⟩,
    ⟨48, true, ((mkRat (414193) 1000000))⟩,
    ⟨367, false, ((mkRat (102731) 200000))⟩,
    ⟨139, false, ((mkRat (95909) 200000))⟩,
    ⟨348, true, ((mkRat (357421) 1000000))⟩,
    ⟨358, true, ((mkRat (343431) 1000000))⟩,
    ⟨16, true, ((mkRat (2852) 15625))⟩,
    ⟨167, true, ((mkRat (169153) 1000000))⟩,
    ⟨359, true, ((mkRat (78723) 500000))⟩,
    ⟨78, true, ((mkRat (45849) 250000))⟩,
    ⟨179, true, ((mkRat (35651) 200000))⟩,
    ⟨379, true, ((mkRat (59021) 500000))⟩,
    ⟨369, true, ((mkRat (156899) 1000000))⟩,
    ⟨89, true, ((mkRat (112981) 500000))⟩,
    ⟨168, true, ((mkRat (23087) 125000))⟩,
    ⟨479, true, ((mkRat (178853) 1000000))⟩,
    ⟨18, true, ((mkRat (7191) 15625))⟩,
    ⟨39, false, ((mkRat (146379) 250000))⟩,
    ⟨367, false, ((mkRat (128403) 250000))⟩,
    ⟨139, true, ((mkRat (342899) 1000000))⟩,
    ⟨139, false, ((mkRat (119867) 250000))⟩,
    ⟨367, true, ((mkRat (75623) 200000))⟩,
    ⟨35, false, ((mkRat (33507) 100000))⟩,
    ⟨57, true, ((mkRat (62501) 500000))⟩,
    ⟨679, true, ((mkRat (5159) 50000))⟩,
    ⟨167, true, ((mkRat (84593) 500000))⟩,
    ⟨179, true, ((mkRat (178301) 1000000))⟩]
theorem bittt_node_rpmpmmpppmmmmpppStage1Records_eq : bittt_node_rpmpmmpppmmmmpppStage1Records = bittt_node_rpmpmmpppmmmmpppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmmpppStage1Area0_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area1_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area2_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area3_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area4_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area5_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area6_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area7_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area8_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area9_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area10_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area11_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area12_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area13_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area14_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area15_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area16_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area17_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area18_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area19_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area20_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area21_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area22_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area23_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area24_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area25_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area26_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area27_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area28_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area29_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area30_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area31_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area32_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area33_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area34_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area35_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area36_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area37_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (444,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area38_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (456,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area39_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (468,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area40_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (480,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area41_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (492,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area42_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (504,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area43_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records (516,7) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Area_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.area.check .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmmpppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 7)] bittt_node_rpmpmmpppmmmmpppStage1Records_eq (by decide +kernel) bittt_node_rpmpmmpppmmmmpppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmpppStage1Area0_checked, bittt_node_rpmpmmpppmmmmpppStage1Area1_checked, bittt_node_rpmpmmpppmmmmpppStage1Area2_checked, bittt_node_rpmpmmpppmmmmpppStage1Area3_checked, bittt_node_rpmpmmpppmmmmpppStage1Area4_checked, bittt_node_rpmpmmpppmmmmpppStage1Area5_checked, bittt_node_rpmpmmpppmmmmpppStage1Area6_checked, bittt_node_rpmpmmpppmmmmpppStage1Area7_checked, bittt_node_rpmpmmpppmmmmpppStage1Area8_checked, bittt_node_rpmpmmpppmmmmpppStage1Area9_checked, bittt_node_rpmpmmpppmmmmpppStage1Area10_checked, bittt_node_rpmpmmpppmmmmpppStage1Area11_checked, bittt_node_rpmpmmpppmmmmpppStage1Area12_checked, bittt_node_rpmpmmpppmmmmpppStage1Area13_checked, bittt_node_rpmpmmpppmmmmpppStage1Area14_checked, bittt_node_rpmpmmpppmmmmpppStage1Area15_checked, bittt_node_rpmpmmpppmmmmpppStage1Area16_checked, bittt_node_rpmpmmpppmmmmpppStage1Area17_checked, bittt_node_rpmpmmpppmmmmpppStage1Area18_checked, bittt_node_rpmpmmpppmmmmpppStage1Area19_checked, bittt_node_rpmpmmpppmmmmpppStage1Area20_checked, bittt_node_rpmpmmpppmmmmpppStage1Area21_checked, bittt_node_rpmpmmpppmmmmpppStage1Area22_checked, bittt_node_rpmpmmpppmmmmpppStage1Area23_checked, bittt_node_rpmpmmpppmmmmpppStage1Area24_checked, bittt_node_rpmpmmpppmmmmpppStage1Area25_checked, bittt_node_rpmpmmpppmmmmpppStage1Area26_checked, bittt_node_rpmpmmpppmmmmpppStage1Area27_checked, bittt_node_rpmpmmpppmmmmpppStage1Area28_checked, bittt_node_rpmpmmpppmmmmpppStage1Area29_checked, bittt_node_rpmpmmpppmmmmpppStage1Area30_checked, bittt_node_rpmpmmpppmmmmpppStage1Area31_checked, bittt_node_rpmpmmpppmmmmpppStage1Area32_checked, bittt_node_rpmpmmpppmmmmpppStage1Area33_checked, bittt_node_rpmpmmpppmmmmpppStage1Area34_checked, bittt_node_rpmpmmpppmmmmpppStage1Area35_checked, bittt_node_rpmpmmpppmmmmpppStage1Area36_checked, bittt_node_rpmpmmpppmmmmpppStage1Area37_checked, bittt_node_rpmpmmpppmmmmpppStage1Area38_checked, bittt_node_rpmpmmpppmmmmpppStage1Area39_checked, bittt_node_rpmpmmpppmmmmpppStage1Area40_checked, bittt_node_rpmpmmpppmmmmpppStage1Area41_checked, bittt_node_rpmpmmpppmmmmpppStage1Area42_checked, bittt_node_rpmpmmpppmmmmpppStage1Area43_checked]

theorem bittt_node_rpmpmmpppmmmmpppStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppStage1.coordinate.factors (8,6)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Factors_checked : bittt_node_rpmpmmpppmmmmpppStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmpppStage1Factors0_checked, bittt_node_rpmpmmpppmmmmpppStage1Factors1_checked]

def bittt_node_rpmpmmpppmmmmpppStage1CutData1 : List Cut := (bittt_node_rpmpmmpppmmmmpppStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmmmmpppStage1CutBox1 : Box := [((mkRat (522911) 1000000), (mkRat (11139) 12500)), ((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (249947) 1000000), (mkRat (150937) 250000)), ((mkRat (59539) 500000), (mkRat (5629) 12500)), ((mkRat (32027) 125000), (mkRat (512591) 1000000)), ((mkRat (396591) 1000000), (mkRat (179981) 250000)), ((mkRat (100581) 125000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (71393) 125000), (mkRat (26301) 31250)), ((mkRat (511773) 1000000), (mkRat (353703) 500000))]
theorem bittt_node_rpmpmmpppmmmmpppStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1CutData1 = some bittt_node_rpmpmmpppmmmmpppStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpppStage1CutData2 : List Cut := (bittt_node_rpmpmmpppmmmmpppStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmmmmpppStage1CutBox2 : Box := [((mkRat (522911) 1000000), (mkRat (11139) 12500)), ((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (125447) 500000), (mkRat (150937) 250000)), ((mkRat (59539) 500000), (mkRat (447441) 1000000)), ((mkRat (32027) 125000), (mkRat (512591) 1000000)), ((mkRat (401363) 1000000), (mkRat (719117) 1000000)), ((mkRat (100581) 125000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (573553) 1000000), (mkRat (26301) 31250)), ((mkRat (511773) 1000000), (mkRat (353703) 500000))]
theorem bittt_node_rpmpmmpppmmmmpppStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpppStage1CutBox1 bittt_node_rpmpmmpppmmmmpppStage1CutData2 = some bittt_node_rpmpmmpppmmmmpppStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpppStage1CutData3 : List Cut := (bittt_node_rpmpmmpppmmmmpppStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmmmmpppStage1CutBox3 : Box := [((mkRat (522911) 1000000), (mkRat (11139) 12500)), ((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (125447) 500000), (mkRat (150937) 250000)), ((mkRat (59591) 500000), (mkRat (447441) 1000000)), ((mkRat (256651) 1000000), (mkRat (512591) 1000000)), ((mkRat (401363) 1000000), (mkRat (719117) 1000000)), ((mkRat (100581) 125000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (573553) 1000000), (mkRat (210349) 250000)), ((mkRat (513541) 1000000), (mkRat (44157) 62500))]
theorem bittt_node_rpmpmmpppmmmmpppStage1Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpppStage1CutBox2 bittt_node_rpmpmmpppmmmmpppStage1CutData3 = some bittt_node_rpmpmmpppmmmmpppStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpppStage1CutData4 : List Cut := (bittt_node_rpmpmmpppmmmmpppStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmmmmpppStage1CutBox4 : Box := [((mkRat (522911) 1000000), (mkRat (11139) 12500)), ((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (250989) 1000000), (mkRat (301833) 500000)), ((mkRat (59591) 500000), (mkRat (447441) 1000000)), ((mkRat (256651) 1000000), (mkRat (512591) 1000000)), ((mkRat (401363) 1000000), (mkRat (719117) 1000000)), ((mkRat (100581) 125000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (575169) 1000000), (mkRat (210349) 250000)), ((mkRat (12841) 25000), (mkRat (353247) 500000))]
theorem bittt_node_rpmpmmpppmmmmpppStage1Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpppStage1CutBox3 bittt_node_rpmpmmpppmmmmpppStage1CutData4 = some bittt_node_rpmpmmpppmmmmpppStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpppStage1CutData5 : List Cut := (bittt_node_rpmpmmpppmmmmpppStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpppmmmmpppStage1CutBox5 : Box := [((mkRat (522911) 1000000), (mkRat (11139) 12500)), ((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (250989) 1000000), (mkRat (301833) 500000)), ((mkRat (14899) 125000), (mkRat (223713) 500000)), ((mkRat (256699) 1000000), (mkRat (512591) 1000000)), ((mkRat (401363) 1000000), (mkRat (719117) 1000000)), ((mkRat (100581) 125000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (28763) 50000), (mkRat (420691) 500000)), ((mkRat (12841) 25000), (mkRat (353247) 500000))]
theorem bittt_node_rpmpmmpppmmmmpppStage1Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpppStage1CutBox4 bittt_node_rpmpmmpppmmmmpppStage1CutData5 = some bittt_node_rpmpmmpppmmmmpppStage1CutBox5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1.coordinate.updates = some bittt_node_rpmpmmpppmmmmpppStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmmmmpppStage1CutData1 ++ (bittt_node_rpmpmmpppmmmmpppStage1CutData2 ++ (bittt_node_rpmpmmpppmmmmpppStage1CutData3 ++ (bittt_node_rpmpmmpppmmmmpppStage1CutData4 ++ (bittt_node_rpmpmmpppmmmmpppStage1CutData5))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmmmmpppStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmmmmpppStage1CutBox5 = bittt_node_rpmpmmpppmmmmpppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpppStage1Input updates = some bittt_node_rpmpmmpppmmmmpppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmmmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmpppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpppStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpppStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpppStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmpppStage1Cut4_checked (bittt_node_rpmpmmpppmmmmpppStage1Cut5_checked))))))

theorem bittt_node_rpmpmmpppmmmmpppStage1Coordinate_checked :
    bittt_node_rpmpmmpppmmmmpppStage1.coordinate.check .bittt bittt_node_rpmpmmpppmmmmpppStage1Input bittt_node_rpmpmmpppmmmmpppStage1Facts5 bittt_node_rpmpmmpppmmmmpppStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmmmpppStage1Factors_checked bittt_node_rpmpmmpppmmmmpppStage1Cuts_checked

theorem bittt_node_rpmpmmpppmmmmpppStage1_checked : bittt_node_rpmpmmpppmmmmpppStage1.check .bittt bittt_node_rpmpmmpppmmmmpppStage1Input (Bracket.fact (1, 6, 9) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmmmpppStage1Signs_checked bittt_node_rpmpmmpppmmmmpppStage1Area_checked (bittt_node_rpmpmmpppmmmmpppStage1Records_eq ▸ bittt_node_rpmpmmpppmmmmpppStage1Coordinate_checked)

def bittt_node_rpmpmmpppmmmmpppEndInput : Box := [((mkRat (522911) 1000000), (mkRat (11139) 12500)), ((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (250989) 1000000), (mkRat (301833) 500000)), ((mkRat (14899) 125000), (mkRat (223713) 500000)), ((mkRat (256699) 1000000), (mkRat (512591) 1000000)), ((mkRat (401363) 1000000), (mkRat (719117) 1000000)), ((mkRat (100581) 125000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (28763) 50000), (mkRat (420691) 500000)), ((mkRat (12841) 25000), (mkRat (353247) 500000))]

def bittt_node_rpmpmmpppmmmmpppEndFacts0 : List SFact := (Bracket.fact (1, 6, 9) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))))

def bittt_node_rpmpmmpppmmmmpppEndSignData1 : List SignStep := (bittt_node_rpmpmmpppmmmmpppEnd.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmmpppEndFacts1 : List SFact := bittt_node_rpmpmmpppmmmmpppEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpppEndFacts0
theorem bittt_node_rpmpmmpppmmmmpppEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts0 bittt_node_rpmpmmpppmmmmpppEndSignData1 = some bittt_node_rpmpmmpppmmmmpppEndFacts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpppEndSignData2 : List SignStep := (bittt_node_rpmpmmpppmmmmpppEnd.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmmpppEndFacts2 : List SFact := bittt_node_rpmpmmpppmmmmpppEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpppEndFacts1
theorem bittt_node_rpmpmmpppmmmmpppEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts1 bittt_node_rpmpmmpppmmmmpppEndSignData2 = some bittt_node_rpmpmmpppmmmmpppEndFacts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpppEndSignData3 : List SignStep := (bittt_node_rpmpmmpppmmmmpppEnd.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmmpppEndFacts3 : List SFact := bittt_node_rpmpmmpppmmmmpppEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpppEndFacts2
theorem bittt_node_rpmpmmpppmmmmpppEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts2 bittt_node_rpmpmmpppmmmmpppEndSignData3 = some bittt_node_rpmpmmpppmmmmpppEndFacts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpppEndSignData4 : List SignStep := (bittt_node_rpmpmmpppmmmmpppEnd.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmmpppEndFacts4 : List SFact := bittt_node_rpmpmmpppmmmmpppEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpppEndFacts3
theorem bittt_node_rpmpmmpppmmmmpppEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts3 bittt_node_rpmpmmpppmmmmpppEndSignData4 = some bittt_node_rpmpmmpppmmmmpppEndFacts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmpppEndSignData5 : List SignStep := (bittt_node_rpmpmmpppmmmmpppEnd.signs.drop 32).take 7
def bittt_node_rpmpmmpppmmmmpppEndFacts5 : List SFact := bittt_node_rpmpmmpppmmmmpppEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmpppEndFacts4
theorem bittt_node_rpmpmmpppmmmmpppEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts4 bittt_node_rpmpmmpppmmmmpppEndSignData5 = some bittt_node_rpmpmmpppmmmmpppEndFacts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts0 bittt_node_rpmpmmpppmmmmpppEnd.signs = some bittt_node_rpmpmmpppmmmmpppEndFacts5 := by
  let chunks := bittt_node_rpmpmmpppmmmmpppEndSignData1 ++ (bittt_node_rpmpmmpppmmmmpppEndSignData2 ++ (bittt_node_rpmpmmpppmmmmpppEndSignData3 ++ (bittt_node_rpmpmmpppmmmmpppEndSignData4 ++ (bittt_node_rpmpmmpppmmmmpppEndSignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmmpppEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts0 steps = some bittt_node_rpmpmmpppmmmmpppEndFacts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmmpppEndSigns1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmpppEndSigns2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmpppEndSigns3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmpppEndSigns4_checked (bittt_node_rpmpmmpppmmmmpppEndSigns5_checked)))))

theorem bittt_node_rpmpmmpppmmmmpppEndSeeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndSeeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndSeeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndSeeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndSeeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndSeeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndSeeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndSeeds7_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndSeeds8_checked :
    (listSlice bittt_node_rpmpmmpppmmmmpppEnd.area.seeds (64,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndSeeds_checked : bittt_node_rpmpmmpppmmmmpppEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmpppEndSeeds0_checked, bittt_node_rpmpmmpppmmmmpppEndSeeds1_checked, bittt_node_rpmpmmpppmmmmpppEndSeeds2_checked, bittt_node_rpmpmmpppmmmmpppEndSeeds3_checked, bittt_node_rpmpmmpppmmmmpppEndSeeds4_checked, bittt_node_rpmpmmpppmmmmpppEndSeeds5_checked, bittt_node_rpmpmmpppmmmmpppEndSeeds6_checked, bittt_node_rpmpmmpppmmmmpppEndSeeds7_checked, bittt_node_rpmpmmpppmmmmpppEndSeeds8_checked]

def bittt_node_rpmpmmpppmmmmpppEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (522911) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (131244908979) 1000000000000))⟩,
    ⟨16, true, ((mkRat (134230730789) 1000000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (115813855629) 125000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (377214745741) 500000000000))⟩,
    ⟨39, true, ((mkRat (89260074849) 250000000000))⟩,
    ⟨47, true, ((mkRat (57142138629) 125000000000))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (37038135383) 125000000000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (937057247) 6250000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (279) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨367, true, ((mkRat (279) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, ((mkRat (124077321) 156250000))⟩,
    ⟨13, false, ((mkRat (11139) 12500))⟩,
    ⟨17, false, ((mkRat (11139) 12500))⟩,
    ⟨18, false, ((mkRat (9803645541) 12500000000))⟩,
    ⟨19, false, ((mkRat (4686077049) 6250000000))⟩,
    ⟨27, false, ((mkRat (4901839479) 6250000000))⟩,
    ⟨34, false, ((mkRat (989109616551) 1000000000000))⟩,
    ⟨37, false, ((mkRat (99518918583) 125000000000))⟩,
    ⟨38, false, ((mkRat (14702797191) 15625000000))⟩,
    ⟨47, false, ((mkRat (916685858551) 1000000000000))⟩,
    ⟨48, false, ((mkRat (784294332677) 1000000000000))⟩,
    ⟨137, false, ((mkRat (155153) 200000))⟩,
    ⟨138, false, ((mkRat (422733163963) 500000000000))⟩,
    ⟨139, false, ((mkRat (133936700407) 250000000000))⟩,
    ⟨345, false, ((mkRat (83693620081) 125000000000))⟩,
    ⟨347, false, ((mkRat (138961698379) 200000000000))⟩,
    ⟨367, false, ((mkRat (115325380053) 200000000000))⟩,
    ⟨458, false, ((mkRat (42706085981) 62500000000))⟩,
    ⟨19, true, ((mkRat (32023) 100000))⟩,
    ⟨39, false, ((mkRat (76269) 125000))⟩,
    ⟨45, true, ((mkRat (93191) 500000))⟩,
    ⟨57, true, ((mkRat (23991) 200000))⟩,
    ⟨89, true, ((mkRat (16229) 125000))⟩,
    ⟨16, true, ((mkRat (3659) 25000))⟩,
    ⟨147, true, ((mkRat (26757) 250000))⟩,
    ⟨238, true, ((mkRat (101171) 1000000))⟩,
    ⟨379, true, ((mkRat (26757) 250000))⟩,
    ⟨46, true, ((mkRat (7729) 50000))⟩,
    ⟨78, true, ((mkRat (154079) 1000000))⟩,
    ⟨178, true, ((mkRat (107217) 1000000))⟩,
    ⟨58, true, ((mkRat (135899) 1000000))⟩,
    ⟨369, true, ((mkRat (137937) 1000000))⟩,
    ⟨356, true, ((mkRat (4333) 31250))⟩,
    ⟨67, true, ((mkRat (75403) 500000))⟩,
    ⟨69, true, ((mkRat (128073) 1000000))⟩,
    ⟨89, true, ((mkRat (201299) 1000000))⟩,
    ⟨167, true, ((mkRat (36407) 250000))⟩,
    ⟨168, true, ((mkRat (167981) 1000000))⟩,
    ⟨18, true, ((mkRat (337709) 1000000))⟩,
    ⟨489, true, ((mkRat (111803) 1000000))⟩,
    ⟨468, true, ((mkRat (9697) 100000))⟩,
    ⟨689, true, ((mkRat (11341) 100000))⟩,
    ⟨179, true, ((mkRat (79341) 500000))⟩,
    ⟨18, true, ((mkRat (407341) 1000000))⟩,
    ⟨19, true, ((mkRat (367433) 1000000))⟩,
    ⟨49, true, ((mkRat (204679) 500000))⟩,
    ⟨39, false, ((mkRat (149031) 250000))⟩,
    ⟨48, true, ((mkRat (6891) 20000))⟩,
    ⟨367, false, ((mkRat (537137) 1000000))⟩,
    ⟨139, true, ((mkRat (323937) 1000000))⟩,
    ⟨139, false, ((mkRat (102011) 200000))⟩,
    ⟨345, true, ((mkRat (20291) 62500))⟩,
    ⟨348, true, ((mkRat (297803) 1000000))⟩,
    ⟨368, true, ((mkRat (344347) 1000000))⟩,
    ⟨359, true, ((mkRat (150969) 1000000))⟩,
    ⟨679, true, ((mkRat (25197) 250000))⟩,
    ⟨678, true, ((mkRat (25751) 250000))⟩,
    ⟨189, true, ((mkRat (108053) 500000))⟩,
    ⟨489, true, ((mkRat (150739) 1000000))⟩,
    ⟨689, true, ((mkRat (63423) 500000))⟩,
    ⟨45, true, ((mkRat (41681) 200000))⟩,
    ⟨345, false, ((mkRat (10406) 15625))⟩,
    ⟨379, true, ((mkRat (111971) 1000000))⟩,
    ⟨16, true, ((mkRat (162339) 1000000))⟩,
    ⟨167, true, ((mkRat (9717) 62500))⟩,
    ⟨468, true, ((mkRat (14087) 100000))⟩,
    ⟨46, true, ((mkRat (158483) 1000000))⟩,
    ⟨179, true, ((mkRat (162631) 1000000))⟩,
    ⟨189, true, ((mkRat (229987) 1000000))⟩,
    ⟨18, true, ((mkRat (10583) 25000))⟩,
    ⟨19, true, ((mkRat (95853) 250000))⟩,
    ⟨39, false, ((mkRat (591181) 1000000))⟩,
    ⟨48, true, ((mkRat (392353) 1000000))⟩,
    ⟨367, false, ((mkRat (527293) 1000000))⟩,
    ⟨139, false, ((mkRat (501163) 1000000))⟩,
    ⟨348, true, ((mkRat (336739) 1000000))⟩,
    ⟨15, true, ((mkRat (5703) 40000))⟩,
    ⟨45, true, ((mkRat (52537) 250000))⟩,
    ⟨58, true, ((mkRat (150347) 1000000))⟩,
    ⟨16, true, ((mkRat (21023) 125000))⟩,
    ⟨147, true, ((mkRat (2793) 25000))⟩,
    ⟨167, true, ((mkRat (158963) 1000000))⟩,
    ⟨39, true, ((mkRat (365269) 1000000))⟩,
    ⟨46, true, ((mkRat (79363) 500000))⟩,
    ⟨78, true, ((mkRat (162167) 1000000))⟩,
    ⟨178, true, ((mkRat (21569) 200000))⟩,
    ⟨369, true, ((mkRat (7587) 50000))⟩,
    ⟨356, true, ((mkRat (145783) 1000000))⟩,
    ⟨67, true, ((mkRat (157883) 1000000))⟩,
    ⟨69, true, ((mkRat (145013) 1000000))⟩,
    ⟨89, true, ((mkRat (213601) 1000000))⟩,
    ⟨168, true, ((mkRat (8937) 50000))⟩,
    ⟨179, true, ((mkRat (170643) 1000000))⟩,
    ⟨479, true, ((mkRat (85769) 500000))⟩,
    ⟨19, true, ((mkRat (406197) 1000000))⟩,
    ⟨49, true, ((mkRat (428329) 1000000))⟩,
    ⟨48, true, ((mkRat (98149) 250000))⟩,
    ⟨367, false, ((mkRat (261901) 500000))⟩,
    ⟨139, true, ((mkRat (16887) 50000))⟩,
    ⟨139, false, ((mkRat (493151) 1000000))⟩,
    ⟨189, false, ((mkRat (414727) 1000000))⟩,
    ⟨345, true, ((mkRat (331783) 1000000))⟩,
    ⟨368, true, ((mkRat (185793) 500000))⟩,
    ⟨359, true, ((mkRat (153549) 1000000))⟩,
    ⟨468, true, ((mkRat (146443) 1000000))⟩,
    ⟨678, true, ((mkRat (2089) 20000))⟩,
    ⟨489, true, ((mkRat (81803) 500000))⟩,
    ⟨689, true, ((mkRat (26159) 200000))⟩,
    ⟨45, true, ((mkRat (53283) 250000))⟩,
    ⟨345, false, ((mkRat (331641) 500000))⟩,
    ⟨568, true, ((mkRat (14277) 100000))⟩,
    ⟨679, true, ((mkRat (12789) 125000))⟩,
    ⟨379, true, ((mkRat (113489) 1000000))⟩,
    ⟨16, true, ((mkRat (87607) 500000))⟩,
    ⟨167, true, ((mkRat (163057) 1000000))⟩,
    ⟨468, true, ((mkRat (3807) 25000))⟩,
    ⟨46, true, ((mkRat (159791) 1000000))⟩,
    ⟨179, true, ((mkRat (42721) 250000))⟩,
    ⟨17, true, ((mkRat (248077) 500000))⟩,
    ⟨18, true, ((mkRat (223477) 500000))⟩,
    ⟨19, true, ((mkRat (413227) 1000000))⟩,
    ⟨39, false, ((mkRat (589663) 1000000))⟩,
    ⟨48, true, ((mkRat (405071) 1000000))⟩,
    ⟨367, false, ((mkRat (129927) 250000))⟩,
    ⟨139, false, ((mkRat (7678) 15625))⟩,
    ⟨179, false, ((mkRat (40567) 125000))⟩,
    ⟨348, true, ((mkRat (174803) 500000))⟩,
    ⟨458, true, ((mkRat (7761) 20000))⟩,
    ⟨15, true, ((mkRat (29529) 200000))⟩,
    ⟨45, true, ((mkRat (213681) 1000000))⟩,
    ⟨57, true, ((mkRat (124123) 1000000))⟩,
    ⟨58, true, ((mkRat (6107) 40000))⟩,
    ⟨16, true, ((mkRat (177171) 1000000))⟩,
    ⟨147, true, ((mkRat (111927) 1000000))⟩,
    ⟨167, true, ((mkRat (81843) 500000))⟩,
    ⟨39, true, ((mkRat (4733) 12500))⟩,
    ⟨46, true, ((mkRat (39967) 250000))⟩,
    ⟨78, true, ((mkRat (173083) 1000000))⟩,
    ⟨178, true, ((mkRat (107873) 1000000))⟩,
    ⟨179, true, ((mkRat (10773) 62500))⟩,
    ⟨379, true, ((mkRat (28597) 250000))⟩,
    ⟨135, true, ((mkRat (164853) 1000000))⟩,
    ⟨369, true, ((mkRat (38709) 250000))⟩,
    ⟨356, true, ((mkRat (18363) 125000))⟩,
    ⟨67, true, ((mkRat (79989) 500000))⟩,
    ⟨69, true, ((mkRat (149761) 1000000))⟩,
    ⟨89, true, ((mkRat (221239) 1000000))⟩,
    ⟨168, true, ((mkRat (90911) 500000))⟩,
    ⟨179, true, ((mkRat (43651) 250000))⟩,
    ⟨479, true, ((mkRat (43841) 250000))⟩,
    ⟨19, true, ((mkRat (104983) 250000))⟩,
    ⟨49, true, ((mkRat (429847) 1000000))⟩,
    ⟨39, false, ((mkRat (147191) 250000))⟩,
    ⟨48, true, ((mkRat (101287) 250000))⟩,
    ⟨367, false, ((mkRat (519079) 1000000))⟩,
    ⟨139, true, ((mkRat (85209) 250000))⟩,
    ⟨179, false, ((mkRat (320541) 1000000))⟩,
    ⟨139, false, ((mkRat (486773) 1000000))⟩,
    ⟨189, false, ((mkRat (411631) 1000000))⟩,
    ⟨345, true, ((mkRat (41613) 125000))⟩,
    ⟨347, true, ((mkRat (11961) 31250))⟩,
    ⟨367, true, ((mkRat (23221) 62500))⟩,
    ⟨368, true, ((mkRat (378631) 1000000))⟩,
    ⟨359, true, ((mkRat (155477) 1000000))⟩,
    ⟨679, true, ((mkRat (25669) 250000))⟩,
    ⟨678, true, ((mkRat (6619) 62500))⟩,
    ⟨357, true, ((mkRat (134783) 500000))⟩,
    ⟨157, false, ((mkRat (769043) 1000000))⟩,
    ⟨489, true, ((mkRat (83911) 500000))⟩,
    ⟨689, true, ((mkRat (66251) 500000))⟩,
    ⟨45, true, ((mkRat (214247) 1000000))⟩,
    ⟨57, true, ((mkRat (15539) 125000))⟩,
    ⟨58, true, ((mkRat (77057) 500000))⟩,
    ⟨345, false, ((mkRat (82743) 125000))⟩,
    ⟨567, true, ((mkRat (40069) 250000))⟩,
    ⟨568, true, ((mkRat (144357) 1000000))⟩,
    ⟨679, true, ((mkRat (51383) 500000))⟩,
    ⟨39, true, ((mkRat (5969) 15625))⟩,
    ⟨16, true, ((mkRat (90067) 500000))⟩,
    ⟨167, true, ((mkRat (3319) 20000))⟩,
    ⟨468, true, ((mkRat (39167) 250000))⟩,
    ⟨46, true, ((mkRat (160271) 1000000))⟩,
    ⟨189, true, ((mkRat (15013) 62500))⟩,
    ⟨17, true, ((mkRat (253031) 500000))⟩,
    ⟨18, true, ((mkRat (113739) 250000))⟩,
    ⟨19, true, ((mkRat (84579) 200000))⟩,
    ⟨48, true, ((mkRat (409939) 1000000))⟩,
    ⟨367, false, ((mkRat (103363) 200000))⟩,
    ⟨348, true, ((mkRat (176911) 500000))⟩,
    ⟨358, true, ((mkRat (341477) 1000000))⟩,
    ⟨458, true, ((mkRat (15761) 40000))⟩,
    ⟨15, true, ((mkRat (149397) 1000000))⟩,
    ⟨16, true, ((mkRat (1807) 10000))⟩,
    ⟨147, true, ((mkRat (1749) 15625))⟩,
    ⟨359, true, ((mkRat (77897) 500000))⟩,
    ⟨78, true, ((mkRat (178123) 1000000))⟩,
    ⟨178, true, ((mkRat (53937) 500000))⟩,
    ⟨179, true, ((mkRat (21841) 125000))⟩,
    ⟨379, true, ((mkRat (116481) 1000000))⟩,
    ⟨135, true, ((mkRat (10379) 62500))⟩,
    ⟨369, true, ((mkRat (39027) 250000))⟩,
    ⟨356, true, ((mkRat (18401) 125000))⟩,
    ⟨67, true, ((mkRat (20179) 125000))⟩,
    ⟨69, true, ((mkRat (30269) 200000))⟩,
    ⟨89, true, ((mkRat (14009) 62500))⟩,
    ⟨168, true, ((mkRat (45779) 250000))⟩,
    ⟨179, true, ((mkRat (44147) 250000))⟩,
    ⟨479, true, ((mkRat (44321) 250000))⟩,
    ⟨19, true, ((mkRat (85009) 200000))⟩,
    ⟨49, true, ((mkRat (215373) 500000))⟩,
    ⟨39, false, ((mkRat (586671) 1000000))⟩,
    ⟨139, true, ((mkRat (85527) 250000))⟩,
    ⟨179, false, ((mkRat (39647) 125000))⟩,
    ⟨139, false, ((mkRat (60337) 125000))⟩,
    ⟨189, false, ((mkRat (410359) 1000000))⟩,
    ⟨345, true, ((mkRat (41651) 125000))⟩,
    ⟨347, true, ((mkRat (77353) 200000))⟩,
    ⟨358, true, ((mkRat (170897) 500000))⟩,
    ⟨367, true, ((mkRat (75071) 200000))⟩,
    ⟨368, true, ((mkRat (38161) 100000))⟩,
    ⟨359, true, ((mkRat (78011) 500000))⟩,
    ⟨679, true, ((mkRat (102911) 1000000))⟩,
    ⟨678, true, ((mkRat (333) 3125))⟩,
    ⟨357, true, ((mkRat (270157) 1000000))⟩,
    ⟨157, false, ((mkRat (153803) 200000))⟩,
    ⟨489, true, ((mkRat (42459) 250000))⟩,
    ⟨689, true, ((mkRat (133219) 1000000))⟩,
    ⟨45, true, ((mkRat (107577) 500000))⟩,
    ⟨57, true, ((mkRat (31189) 250000))⟩,
    ⟨58, true, ((mkRat (38781) 250000))⟩,
    ⟨345, false, ((mkRat (660777) 1000000))⟩,
    ⟨567, true, ((mkRat (80831) 500000))⟩,
    ⟨568, true, ((mkRat (72563) 500000))⟩,
    ⟨679, true, ((mkRat (51497) 500000))⟩,
    ⟨39, true, ((mkRat (76913) 200000))⟩,
    ⟨359, true, ((mkRat (156569) 1000000))⟩,
    ⟨16, true, ((mkRat (2283) 12500))⟩,
    ⟨167, true, ((mkRat (83867) 500000))⟩,
    ⟨468, true, ((mkRat (79329) 500000))⟩,
    ⟨46, true, ((mkRat (160681) 1000000))⟩,
    ⟨189, true, ((mkRat (120819) 500000))⟩,
    ⟨17, true, ((mkRat (255903) 500000))⟩,
    ⟨18, true, ((mkRat (114689) 250000))⟩,
    ⟨19, true, ((mkRat (85397) 200000))⟩,
    ⟨48, true, ((mkRat (412339) 1000000))⟩,
    ⟨367, false, ((mkRat (515031) 1000000))⟩,
    ⟨348, true, ((mkRat (88959) 250000))⟩,
    ⟨358, true, ((mkRat (342569) 1000000))⟩,
    ⟨458, true, ((mkRat (24799) 62500))⟩,
    ⟨16, true, ((mkRat (91507) 500000))⟩,
    ⟨359, true, ((mkRat (156883) 1000000))⟩,
    ⟨78, true, ((mkRat (181697) 1000000))⟩,
    ⟨179, true, ((mkRat (88359) 500000))⟩,
    ⟨379, true, ((mkRat (117581) 1000000))⟩,
    ⟨135, true, ((mkRat (16683) 100000))⟩,
    ⟨369, true, ((mkRat (39151) 250000))⟩,
    ⟨356, true, ((mkRat (36841) 250000))⟩,
    ⟨67, true, ((mkRat (162231) 1000000))⟩,
    ⟨69, true, ((mkRat (30423) 200000))⟩,
    ⟨89, true, ((mkRat (56503) 250000))⟩,
    ⟨168, true, ((mkRat (11527) 62500))⟩,
    ⟨179, true, ((mkRat (35519) 200000))⟩,
    ⟨479, true, ((mkRat (89131) 500000))⟩,
    ⟨19, true, ((mkRat (428129) 1000000))⟩,
    ⟨49, true, ((mkRat (432839) 1000000))⟩,
    ⟨39, false, ((mkRat (585571) 1000000))⟩,
    ⟨139, true, ((mkRat (85651) 250000))⟩,
    ⟨179, false, ((mkRat (15779) 50000))⟩,
    ⟨139, false, ((mkRat (480589) 1000000))⟩,
    ⟨189, false, ((mkRat (409863) 1000000))⟩,
    ⟨345, true, ((mkRat (83341) 250000))⟩,
    ⟨347, true, ((mkRat (388843) 1000000))⟩,
    ⟨358, true, ((mkRat (342883) 1000000))⟩,
    ⟨367, true, ((mkRat (377179) 1000000))⟩,
    ⟨368, true, ((mkRat (382823) 1000000))⟩,
    ⟨679, true, ((mkRat (103031) 1000000))⟩,
    ⟨678, true, ((mkRat (107019) 1000000))⟩,
    ⟨357, true, ((mkRat (135231) 500000))⟩,
    ⟨157, false, ((mkRat (768951) 1000000))⟩,
    ⟨489, true, ((mkRat (10679) 62500))⟩,
    ⟨689, true, ((mkRat (66813) 500000))⟩,
    ⟨45, true, ((mkRat (215891) 1000000))⟩,
    ⟨57, true, ((mkRat (12499) 100000))⟩,
    ⟨58, true, ((mkRat (155713) 1000000))⟩,
    ⟨345, false, ((mkRat (2063) 3125))⟩,
    ⟨567, true, ((mkRat (162431) 1000000))⟩,
    ⟨568, true, ((mkRat (145481) 1000000))⟩,
    ⟨679, true, ((mkRat (10311) 100000))⟩,
    ⟨39, true, ((mkRat (1543) 4000))⟩,
    ⟨359, true, ((mkRat (31459) 200000))⟩,
    ⟨16, true, ((mkRat (92019) 500000))⟩,
    ⟨167, true, ((mkRat (21083) 125000))⟩,
    ⟨468, true, ((mkRat (9977) 62500))⟩,
    ⟨46, true, ((mkRat (32187) 200000))⟩,
    ⟨189, true, ((mkRat (48539) 200000))⟩,
    ⟨17, true, ((mkRat (514933) 1000000))⟩,
    ⟨18, true, ((mkRat (46147) 100000))⟩,
    ⟨19, true, ((mkRat (429153) 1000000))⟩,
    ⟨48, true, ((mkRat (413567) 1000000))⟩,
    ⟨367, false, ((mkRat (514101) 1000000))⟩,
    ⟨348, true, ((mkRat (5576) 15625))⟩,
    ⟨358, true, ((mkRat (68659) 200000))⟩,
    ⟨458, true, ((mkRat (398113) 1000000))⟩,
    ⟨16, true, ((mkRat (46059) 250000))⟩,
    ⟨359, true, ((mkRat (78731) 500000))⟩,
    ⟨78, true, ((mkRat (91769) 500000))⟩,
    ⟨179, true, ((mkRat (88883) 500000))⟩,
    ⟨379, true, ((mkRat (59037) 500000))⟩,
    ⟨135, true, ((mkRat (83623) 500000))⟩,
    ⟨369, true, ((mkRat (39221) 250000))⟩,
    ⟨356, true, ((mkRat (36863) 250000))⟩,
    ⟨67, true, ((mkRat (162717) 1000000))⟩,
    ⟨69, true, ((mkRat (2383) 15625))⟩,
    ⟨89, true, ((mkRat (226941) 1000000))⟩,
    ⟨168, true, ((mkRat (1157) 6250))⟩,
    ⟨179, true, ((mkRat (2784) 15625))⟩,
    ⟨479, true, ((mkRat (89367) 500000))⟩,
    ⟨19, true, ((mkRat (107437) 250000))⟩,
    ⟨49, true, ((mkRat (433939) 1000000))⟩,
    ⟨39, false, ((mkRat (292539) 500000))⟩,
    ⟨139, true, ((mkRat (85721) 250000))⟩,
    ⟨179, false, ((mkRat (314807) 1000000))⟩,
    ⟨139, false, ((mkRat (95903) 200000))⟩,
    ⟨189, false, ((mkRat (409583) 1000000))⟩,
    ⟨345, true, ((mkRat (83363) 250000))⟩,
    ⟨347, true, ((mkRat (24363) 62500))⟩,
    ⟨358, true, ((mkRat (171731) 500000))⟩,
    ⟨367, true, ((mkRat (94517) 250000))⟩,
    ⟨368, true, ((mkRat (38351) 100000))⟩,
    ⟨678, true, ((mkRat (21451) 200000))⟩,
    ⟨357, true, ((mkRat (135307) 500000))⟩,
    ⟨157, false, ((mkRat (768917) 1000000))⟩,
    ⟨489, true, ((mkRat (42841) 250000))⟩,
    ⟨689, true, ((mkRat (133841) 1000000))⟩,
    ⟨45, true, ((mkRat (216247) 1000000))⟩,
    ⟨57, true, ((mkRat (15637) 125000))⟩,
    ⟨58, true, ((mkRat (155991) 1000000))⟩,
    ⟨345, false, ((mkRat (659883) 1000000))⟩,
    ⟨567, true, ((mkRat (162857) 1000000))⟩,
    ⟨568, true, ((mkRat (145669) 1000000))⟩,
    ⟨679, true, ((mkRat (51583) 500000))⟩,
    ⟨39, true, ((mkRat (386333) 1000000))⟩,
    ⟨359, true, ((mkRat (157689) 1000000))⟩,
    ⟨16, true, ((mkRat (46191) 250000))⟩,
    ⟨167, true, ((mkRat (33831) 200000))⟩,
    ⟨468, true, ((mkRat (80061) 500000))⟩,
    ⟨46, true, ((mkRat (161053) 1000000))⟩,
    ⟨189, true, ((mkRat (121617) 500000))⟩,
    ⟨17, true, ((mkRat (129159) 250000))⟩,
    ⟨18, true, ((mkRat (115721) 250000))⟩,
    ⟨19, true, ((mkRat (107569) 250000))⟩,
    ⟨48, true, ((mkRat (16567) 40000))⟩,
    ⟨367, false, ((mkRat (51361) 100000))⟩,
    ⟨348, true, ((mkRat (89341) 250000))⟩,
    ⟨358, true, ((mkRat (343689) 1000000))⟩,
    ⟨458, true, ((mkRat (398791) 1000000))⟩,
    ⟨16, true, ((mkRat (92433) 500000))⟩,
    ⟨359, true, ((mkRat (157781) 1000000))⟩,
    ⟨78, true, ((mkRat (46123) 250000))⟩,
    ⟨179, true, ((mkRat (178287) 1000000))⟩,
    ⟨379, true, ((mkRat (118337) 1000000))⟩,
    ⟨135, true, ((mkRat (41867) 250000))⟩,
    ⟨369, true, ((mkRat (157027) 1000000))⟩,
    ⟨356, true, ((mkRat (29499) 200000))⟩,
    ⟨67, true, ((mkRat (20371) 125000))⟩,
    ⟨69, true, ((mkRat (152719) 1000000))⟩,
    ⟨89, true, ((mkRat (227429) 1000000))⟩,
    ⟨168, true, ((mkRat (92727) 500000))⟩,
    ⟨179, true, ((mkRat (178483) 1000000))⟩,
    ⟨479, true, ((mkRat (7159) 40000))⟩,
    ⟨19, true, ((mkRat (86117) 200000))⟩,
    ⟨49, true, ((mkRat (6788) 15625))⟩,
    ⟨39, false, ((mkRat (116963) 200000))⟩,
    ⟨139, true, ((mkRat (343027) 1000000))⟩,
    ⟨179, false, ((mkRat (314401) 1000000))⟩,
    ⟨139, false, ((mkRat (95789) 200000))⟩,
    ⟨189, false, ((mkRat (2559) 6250))⟩,
    ⟨345, true, ((mkRat (66699) 200000))⟩,
    ⟨347, true, ((mkRat (48789) 125000))⟩,
    ⟨358, true, ((mkRat (343781) 1000000))⟩,
    ⟨367, true, ((mkRat (37853) 100000))⟩,
    ⟨368, true, ((mkRat (95967) 250000))⟩,
    ⟨678, true, ((mkRat (53689) 500000))⟩,
    ⟨357, true, ((mkRat (67673) 250000))⟩,
    ⟨157, false, ((mkRat (384451) 500000))⟩,
    ⟨489, true, ((mkRat (171619) 1000000))⟩,
    ⟨689, true, ((mkRat (133953) 1000000))⟩,
    ⟨45, true, ((mkRat (216423) 1000000))⟩,
    ⟨57, true, ((mkRat (3911) 31250))⟩,
    ⟨58, true, ((mkRat (156139) 1000000))⟩,
    ⟨345, false, ((mkRat (131947) 200000))⟩,
    ⟨567, true, ((mkRat (16309) 100000))⟩,
    ⟨568, true, ((mkRat (145767) 1000000))⟩,
    ⟨679, true, ((mkRat (51597) 500000))⟩,
    ⟨39, true, ((mkRat (193319) 500000))⟩,
    ⟨19, false, ((mkRat (187439) 250000))⟩,
    ⟨359, true, ((mkRat (157901) 1000000))⟩,
    ⟨16, true, ((mkRat (92573) 500000))⟩,
    ⟨167, true, ((mkRat (33883) 200000))⟩,
    ⟨468, true, ((mkRat (20047) 125000))⟩,
    ⟨46, true, ((mkRat (80557) 500000))⟩,
    ⟨189, true, ((mkRat (30439) 125000))⟩,
    ⟨17, true, ((mkRat (517529) 1000000))⟩,
    ⟨18, true, ((mkRat (1159) 2500))⟩,
    ⟨19, true, ((mkRat (86173) 200000))⟩,
    ⟨48, true, ((mkRat (41449) 100000))⟩,
    ⟨367, false, ((mkRat (10267) 20000))⟩,
    ⟨348, true, ((mkRat (357619) 1000000))⟩,
    ⟨358, true, ((mkRat (343901) 1000000))⟩,
    ⟨458, true, ((mkRat (399143) 1000000))⟩,
    ⟨16, true, ((mkRat (185201) 1000000))⟩,
    ⟨359, true, ((mkRat (3159) 20000))⟩,
    ⟨78, true, ((mkRat (92497) 500000))⟩,
    ⟨179, true, ((mkRat (178561) 1000000))⟩,
    ⟨379, true, ((mkRat (118473) 1000000))⟩,
    ⟨135, true, ((mkRat (33517) 200000))⟩,
    ⟨369, true, ((mkRat (78551) 500000))⟩,
    ⟨356, true, ((mkRat (73759) 500000))⟩,
    ⟨67, true, ((mkRat (1631) 10000))⟩,
    ⟨69, true, ((mkRat (152827) 1000000))⟩,
    ⟨89, true, ((mkRat (45537) 200000))⟩,
    ⟨168, true, ((mkRat (185631) 1000000))⟩,
    ⟨179, true, ((mkRat (2233) 12500))⟩,
    ⟨479, true, ((mkRat (1791) 10000))⟩,
    ⟨19, true, ((mkRat (107757) 250000))⟩,
    ⟨49, true, ((mkRat (86939) 200000))⟩,
    ⟨39, false, ((mkRat (584679) 1000000))⟩,
    ⟨139, true, ((mkRat (171551) 500000))⟩,
    ⟨179, false, ((mkRat (31419) 100000))⟩,
    ⟨139, false, ((mkRat (119663) 250000))⟩,
    ⟨189, false, ((mkRat (81873) 200000))⟩,
    ⟨345, true, ((mkRat (166759) 500000))⟩,
    ⟨347, true, ((mkRat (390573) 1000000))⟩,
    ⟨358, true, ((mkRat (6879) 20000))⟩,
    ⟨367, true, ((mkRat (378769) 1000000))⟩,
    ⟨368, true, ((mkRat (76811) 200000))⟩,
    ⟨678, true, ((mkRat (53721) 500000))⟩,
    ⟨357, true, ((mkRat (270733) 1000000))⟩,
    ⟨157, false, ((mkRat (384447) 500000))⟩,
    ⟨489, true, ((mkRat (687) 4000))⟩,
    ⟨689, true, ((mkRat (33503) 250000))⟩,
    ⟨45, true, ((mkRat (43303) 200000))⟩,
    ⟨57, true, ((mkRat (125181) 1000000))⟩,
    ⟨58, true, ((mkRat (19527) 125000))⟩,
    ⟨345, false, ((mkRat (659659) 1000000))⟩,
    ⟨567, true, ((mkRat (16321) 100000))⟩,
    ⟨568, true, ((mkRat (145819) 1000000))⟩,
    ⟨679, true, ((mkRat (103209) 1000000))⟩,
    ⟨39, true, ((mkRat (386797) 1000000))⟩,
    ⟨19, false, ((mkRat (374873) 500000))⟩,
    ⟨359, true, ((mkRat (158013) 1000000))⟩,
    ⟨16, true, ((mkRat (92673) 500000))⟩,
    ⟨167, true, ((mkRat (3391) 20000))⟩,
    ⟨468, true, ((mkRat (40127) 250000))⟩,
    ⟨46, true, ((mkRat (32229) 200000))⟩,
    ⟨179, true, ((mkRat (89329) 500000))⟩,
    ⟨189, true, ((mkRat (243659) 1000000))⟩,
    ⟨17, true, ((mkRat (129499) 250000))⟩,
    ⟨18, true, ((mkRat (463977) 1000000))⟩,
    ⟨19, true, ((mkRat (431173) 1000000))⟩,
    ⟨48, true, ((mkRat (414653) 1000000))⟩,
    ⟨367, false, ((mkRat (102643) 200000))⟩,
    ⟨139, false, ((mkRat (239317) 500000))⟩,
    ⟨348, true, ((mkRat (1431) 4000))⟩,
    ⟨358, true, ((mkRat (344013) 1000000))⟩,
    ⟨458, true, ((mkRat (399327) 1000000))⟩,
    ⟨16, true, ((mkRat (185381) 1000000))⟩,
    ⟨167, true, ((mkRat (4239) 25000))⟩,
    ⟨359, true, ((mkRat (158039) 1000000))⟩,
    ⟨78, true, ((mkRat (185257) 1000000))⟩,
    ⟨179, true, ((mkRat (178707) 1000000))⟩,
    ⟨379, true, ((mkRat (23709) 200000))⟩,
    ⟨135, true, ((mkRat (83823) 500000))⟩,
    ⟨369, true, ((mkRat (157141) 1000000))⟩,
    ⟨356, true, ((mkRat (14753) 100000))⟩,
    ⟨67, true, ((mkRat (5099) 31250))⟩,
    ⟨69, true, ((mkRat (152883) 1000000))⟩,
    ⟨89, true, ((mkRat (227819) 1000000))⟩,
    ⟨179, true, ((mkRat (178723) 1000000))⟩,
    ⟨479, true, ((mkRat (35833) 200000))⟩,
    ⟨19, true, ((mkRat (13477) 31250))⟩,
    ⟨49, true, ((mkRat (434831) 1000000))⟩,
    ⟨39, false, ((mkRat (584607) 1000000))⟩,
    ⟨367, false, ((mkRat (102641) 200000))⟩,
    ⟨139, true, ((mkRat (343141) 1000000))⟩,
    ⟨179, false, ((mkRat (314079) 1000000))⟩,
    ⟨139, false, ((mkRat (478497) 1000000))⟩,
    ⟨189, false, ((mkRat (204663) 500000))⟩,
    ⟨345, true, ((mkRat (33353) 100000))⟩,
    ⟨347, true, ((mkRat (39071) 100000))⟩,
    ⟨358, true, ((mkRat (344039) 1000000))⟩,
    ⟨367, true, ((mkRat (75779) 200000))⟩,
    ⟨368, true, ((mkRat (384153) 1000000))⟩,
    ⟨678, true, ((mkRat (26869) 250000))⟩,
    ⟨357, true, ((mkRat (135377) 500000))⟩,
    ⟨157, false, ((mkRat (768889) 1000000))⟩,
    ⟨489, true, ((mkRat (171819) 1000000))⟩,
    ⟨689, true, ((mkRat (134043) 1000000))⟩,
    ⟨45, true, ((mkRat (216563) 1000000))⟩,
    ⟨57, true, ((mkRat (31299) 250000))⟩,
    ⟨58, true, ((mkRat (156257) 1000000))⟩,
    ⟨345, false, ((mkRat (329809) 500000))⟩,
    ⟨567, true, ((mkRat (81637) 500000))⟩,
    ⟨568, true, ((mkRat (72923) 500000))⟩,
    ⟨679, true, ((mkRat (103217) 1000000))⟩,
    ⟨39, true, ((mkRat (1209) 3125))⟩,
    ⟨19, false, ((mkRat (749741) 1000000))⟩,
    ⟨359, true, ((mkRat (19759) 125000))⟩,
    ⟨16, true, ((mkRat (46363) 250000))⟩,
    ⟨167, true, ((mkRat (169621) 1000000))⟩,
    ⟨468, true, ((mkRat (160577) 1000000))⟩,
    ⟨46, true, ((mkRat (80581) 500000))⟩,
    ⟨179, true, ((mkRat (178759) 1000000))⟩,
    ⟨17, true, ((mkRat (518241) 1000000))⟩,
    ⟨19, true, ((mkRat (86267) 200000))⟩,
    ⟨48, true, ((mkRat (414739) 1000000))⟩,
    ⟨367, false, ((mkRat (64143) 125000))⟩,
    ⟨139, false, ((mkRat (478461) 1000000))⟩,
    ⟨348, true, ((mkRat (357819) 1000000))⟩,
    ⟨358, true, ((mkRat (43009) 125000))⟩,
    ⟨458, true, ((mkRat (399423) 1000000))⟩,
    ⟨15, true, ((mkRat (75901) 500000))⟩,
    ⟨16, true, ((mkRat (185479) 1000000))⟩,
    ⟨167, true, ((mkRat (4241) 25000))⟩,
    ⟨234, true, ((mkRat (32437) 200000))⟩,
    ⟨359, true, ((mkRat (31617) 200000))⟩,
    ⟨78, true, ((mkRat (37079) 200000))⟩,
    ⟨179, true, ((mkRat (35757) 200000))⟩,
    ⟨379, true, ((mkRat (118583) 1000000))⟩,
    ⟨369, true, ((mkRat (78581) 500000))⟩,
    ⟨356, true, ((mkRat (9221) 62500))⟩,
    ⟨67, true, ((mkRat (40801) 250000))⟩,
    ⟨69, true, ((mkRat (9557) 62500))⟩,
    ⟨89, true, ((mkRat (22789) 100000))⟩,
    ⟨168, true, ((mkRat (92887) 500000))⟩,
    ⟨469, true, ((mkRat (106637) 1000000))⟩,
    ⟨479, true, ((mkRat (112) 625))⟩,
    ⟨12, true, ((mkRat (168901) 500000))⟩,
    ⟨19, true, ((mkRat (431391) 1000000))⟩,
    ⟨39, false, ((mkRat (584569) 1000000))⟩,
    ⟨367, false, ((mkRat (821) 1600))⟩,
    ⟨139, true, ((mkRat (171581) 500000))⟩,
    ⟨139, false, ((mkRat (478397) 1000000))⟩,
    ⟨345, true, ((mkRat (10423) 31250))⟩,
    ⟨347, true, ((mkRat (390783) 1000000))⟩,
    ⟨367, true, ((mkRat (189481) 500000))⟩,
    ⟨368, true, ((mkRat (76841) 200000))⟩,
    ⟨678, true, ((mkRat (53747) 500000))⟩,
    ⟨357, true, ((mkRat (54153) 200000))⟩,
    ⟨157, false, ((mkRat (768887) 1000000))⟩,
    ⟨689, true, ((mkRat (134059) 1000000))⟩,
    ⟨567, true, ((mkRat (163307) 1000000))⟩,
    ⟨568, true, ((mkRat (7293) 50000))⟩,
    ⟨679, true, ((mkRat (103221) 1000000))⟩,
    ⟨167, true, ((mkRat (42417) 250000))⟩,
    ⟨468, true, ((mkRat (160617) 1000000))⟩,
    ⟨189, true, ((mkRat (121891) 500000))⟩,
    ⟨369, false, ((mkRat (291321) 1000000))⟩,
    ⟨236, true, ((mkRat (1361) 12500))⟩]
theorem bittt_node_rpmpmmpppmmmmpppEndRecords_eq : bittt_node_rpmpmmpppmmmmpppEndRecords = bittt_node_rpmpmmpppmmmmpppEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmmpppEndArea0_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea1_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea2_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea3_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea4_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea5_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea6_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea7_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea8_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea9_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea10_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea11_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea12_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea13_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea14_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea15_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea16_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea17_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea18_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea19_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea20_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea21_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea22_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea23_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea24_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea25_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea26_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea27_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea28_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (336,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea29_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (348,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea30_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (360,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea31_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (372,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea32_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (384,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea33_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (396,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea34_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (408,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea35_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (420,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea36_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (432,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea37_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (444,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea38_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (456,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea39_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (468,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea40_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (480,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea41_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (492,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea42_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (504,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea43_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (516,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea44_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (528,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea45_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 bittt_node_rpmpmmpppmmmmpppEndRecords (540,1) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmpppEndArea_checked :
    bittt_node_rpmpmmpppmmmmpppEnd.area.check .bittt bittt_node_rpmpmmpppmmmmpppEndInput bittt_node_rpmpmmpppmmmmpppEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmmpppEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 12), (348, 12), (360, 12), (372, 12), (384, 12), (396, 12), (408, 12), (420, 12), (432, 12), (444, 12), (456, 12), (468, 12), (480, 12), (492, 12), (504, 12), (516, 12), (528, 12), (540, 1)] bittt_node_rpmpmmpppmmmmpppEndRecords_eq (by decide +kernel) bittt_node_rpmpmmpppmmmmpppEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmpppEndArea0_checked, bittt_node_rpmpmmpppmmmmpppEndArea1_checked, bittt_node_rpmpmmpppmmmmpppEndArea2_checked, bittt_node_rpmpmmpppmmmmpppEndArea3_checked, bittt_node_rpmpmmpppmmmmpppEndArea4_checked, bittt_node_rpmpmmpppmmmmpppEndArea5_checked, bittt_node_rpmpmmpppmmmmpppEndArea6_checked, bittt_node_rpmpmmpppmmmmpppEndArea7_checked, bittt_node_rpmpmmpppmmmmpppEndArea8_checked, bittt_node_rpmpmmpppmmmmpppEndArea9_checked, bittt_node_rpmpmmpppmmmmpppEndArea10_checked, bittt_node_rpmpmmpppmmmmpppEndArea11_checked, bittt_node_rpmpmmpppmmmmpppEndArea12_checked, bittt_node_rpmpmmpppmmmmpppEndArea13_checked, bittt_node_rpmpmmpppmmmmpppEndArea14_checked, bittt_node_rpmpmmpppmmmmpppEndArea15_checked, bittt_node_rpmpmmpppmmmmpppEndArea16_checked, bittt_node_rpmpmmpppmmmmpppEndArea17_checked, bittt_node_rpmpmmpppmmmmpppEndArea18_checked, bittt_node_rpmpmmpppmmmmpppEndArea19_checked, bittt_node_rpmpmmpppmmmmpppEndArea20_checked, bittt_node_rpmpmmpppmmmmpppEndArea21_checked, bittt_node_rpmpmmpppmmmmpppEndArea22_checked, bittt_node_rpmpmmpppmmmmpppEndArea23_checked, bittt_node_rpmpmmpppmmmmpppEndArea24_checked, bittt_node_rpmpmmpppmmmmpppEndArea25_checked, bittt_node_rpmpmmpppmmmmpppEndArea26_checked, bittt_node_rpmpmmpppmmmmpppEndArea27_checked, bittt_node_rpmpmmpppmmmmpppEndArea28_checked, bittt_node_rpmpmmpppmmmmpppEndArea29_checked, bittt_node_rpmpmmpppmmmmpppEndArea30_checked, bittt_node_rpmpmmpppmmmmpppEndArea31_checked, bittt_node_rpmpmmpppmmmmpppEndArea32_checked, bittt_node_rpmpmmpppmmmmpppEndArea33_checked, bittt_node_rpmpmmpppmmmmpppEndArea34_checked, bittt_node_rpmpmmpppmmmmpppEndArea35_checked, bittt_node_rpmpmmpppmmmmpppEndArea36_checked, bittt_node_rpmpmmpppmmmmpppEndArea37_checked, bittt_node_rpmpmmpppmmmmpppEndArea38_checked, bittt_node_rpmpmmpppmmmmpppEndArea39_checked, bittt_node_rpmpmmpppmmmmpppEndArea40_checked, bittt_node_rpmpmmpppmmmmpppEndArea41_checked, bittt_node_rpmpmmpppmmmmpppEndArea42_checked, bittt_node_rpmpmmpppmmmmpppEndArea43_checked, bittt_node_rpmpmmpppmmmmpppEndArea44_checked, bittt_node_rpmpmmpppmmmmpppEndArea45_checked]

theorem bittt_node_rpmpmmpppmmmmpppEnd_checked : bittt_node_rpmpmmpppmmmmpppEnd.check .bittt bittt_node_rpmpmmpppmmmmpppEndInput (Bracket.fact (1, 6, 9) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))) = true := by
  apply WeightedLeaf.check_of_parts bittt_node_rpmpmmpppmmmmpppEndSigns_checked bittt_node_rpmpmmpppmmmmpppEndArea_checked
  rw [← bittt_node_rpmpmmpppmmmmpppEndRecords_eq]
  decide +kernel

def bittt_node_rpmpmmpppmmmmppp : Branch :=
  .refine bittt_node_rpmpmmpppmmmmpppStage0 (.refine bittt_node_rpmpmmpppmmmmpppStage1 (.weighted bittt_node_rpmpmmpppmmmmpppEnd))

theorem bittt_node_rpmpmmpppmmmmppp_checked : bittt_node_rpmpmmpppmmmmppp.check .bittt [((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (122121) 500000), (mkRat (75527) 125000)), ((mkRat (29621) 250000), (mkRat (24903) 50000)), ((mkRat (2423) 10000), (mkRat (621027) 1000000)), ((mkRat (366619) 1000000), (mkRat (159093) 200000)), ((mkRat (198291) 250000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (491833) 1000000), (mkRat (214997) 250000)), ((mkRat (374679) 1000000), (mkRat (731593) 1000000))] (Bracket.fact (1, 6, 9) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))) = true := by
  change bittt_node_rpmpmmpppmmmmpppStage0.check .bittt bittt_node_rpmpmmpppmmmmpppStage0Input (Bracket.fact (1, 6, 9) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))) && (bittt_node_rpmpmmpppmmmmpppStage1.check .bittt bittt_node_rpmpmmpppmmmmpppStage1Input (Bracket.fact (1, 6, 9) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))) && (bittt_node_rpmpmmpppmmmmpppEnd.check .bittt bittt_node_rpmpmmpppmmmmpppEndInput (Bracket.fact (1, 6, 9) true :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))))) = true
  rw [bittt_node_rpmpmmpppmmmmpppStage0_checked, bittt_node_rpmpmmpppmmmmpppStage1_checked, bittt_node_rpmpmmpppmmmmpppEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
