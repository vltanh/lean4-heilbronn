module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Checked leaf rpmpmmpppmmmmppm of the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rpmpmmpppmmmmppmStage0 : Stage :=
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
    .plucker ⟨6, 0, 1, 8, 9⟩ ((6, 8, 9), false),
    .plucker ⟨6, 0, 2, 3, 9⟩ ((2, 6, 9), false)],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (62459) 125000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 5) false, ((mkRat (7627555539) 62500000000))),
    (.floor (0, 1, 6) false, ((mkRat (151338157) 1250000000))),
    (.floor (0, 1, 7) false, ((mkRat (12385057569) 31250000000))),
    (.floor (0, 2, 4) true, ((mkRat (62459) 125000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (115813855629) 125000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 8) true, ((mkRat (377214745741) 500000000000))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (55706638629) 125000000000))),
    (.cost (0, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (368497243) 2500000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 8, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (11139) 12500))),
    (.cap (0, 1, 8) false .box, ((mkRat (9803645541) 12500000000))),
    (.cap (0, 1, 9) false .box, ((mkRat (2394851583) 3125000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (1036606479) 6250000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (11139) 12500))),
    (.cap (0, 2, 7) true .box, ((mkRat (4901839479) 6250000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989109616551) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (199337446113) 250000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (14702797191) 15625000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (784294332677) 1000000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (820887623597) 1000000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (32820787793) 50000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (155153) 200000))),
    (.cap (1, 3, 8) true .box, ((mkRat (169650448497) 200000000000))),
    (.cap (1, 4, 9) false .box, ((mkRat (119907203039) 250000000000))),
    (.cap (1, 7, 9) false .box, ((mkRat (255515910333) 500000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (337837155379) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (138961698379) 200000000000))),
    (.cap (3, 6, 7) false .box, ((mkRat (1175594281) 2000000000)))], #[⟨.relation (.fan (0, 3, 7) 9), [55, 41, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (12227) 20000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 9), [60, 41, 30], ⟨areaIndex (1, 3, 9), false, ((mkRat (80753) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 14, 8, 13, 67], ⟨areaIndex (0, 4, 5), true, ((mkRat (36677) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [9, 14, 8, 16, 67], ⟨areaIndex (0, 5, 7), true, ((mkRat (2993) 25000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [19, 29, 21, 25, 61], ⟨areaIndex (1, 4, 7), true, ((mkRat (26669) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [22, 27, 20, 29, 60], ⟨areaIndex (1, 6, 8), true, ((mkRat (47173) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 9⟩), [21, 28, 23, 27, 63], ⟨areaIndex (1, 3, 6), true, ((mkRat (71611) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [36, 9, 40, 7, 56], ⟨areaIndex (3, 4, 7), true, ((mkRat (14867) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [40, 11, 42, 9, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (24041) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 7, 9⟩), [75, 73, 39, 21, 66], ⟨areaIndex (1, 3, 9), true, ((mkRat (66617) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [37, 1, 26, 7, 58], ⟨areaIndex (1, 3, 4), true, ((mkRat (162717) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [35, 69, 43, 7, 64], ⟨areaIndex (0, 4, 6), true, ((mkRat (76383) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [40, 12, 45, 9, 65], ⟨areaIndex (0, 7, 8), true, ((mkRat (76271) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [40, 71, 45, 21, 65], ⟨areaIndex (1, 7, 8), true, ((mkRat (10717) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨9, 1, 3, 4, 8⟩), [37, 31, 42, 26, 68], ⟨areaIndex (4, 8, 9), true, ((mkRat (5141) 40000))⟩⟩,
    ⟨.relation (.six 0 3 1 4 6 9), [24, 11, 44, 0, 28, 7, 62], ⟨areaIndex (0, 3, 6), true, ((mkRat (165317) 500000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 7 8), [40, 2, 80, 8, 22, 70, 60], ⟨areaIndex (0, 5, 8), true, ((mkRat (134579) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [17, 70, 32, 4, 18, 9, 53], ⟨areaIndex (1, 3, 5), true, ((mkRat (37947) 250000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [34, 15, 43, 10, 35, 83, 57], ⟨areaIndex (3, 5, 6), true, ((mkRat (277) 2000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [46, 0, 79, 73, 15, 21, 61], ⟨areaIndex (0, 6, 7), true, ((mkRat (78313) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [7, 28, 37, 3, 11, 24, 58], ⟨areaIndex (1, 3, 6), true, ((mkRat (150291) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [77, 6, 7, 18, 1, 32, 48], ⟨areaIndex (2, 4, 5), true, ((mkRat (70181) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 6, 9, 18, 4, 32, 48], ⟨areaIndex (2, 5, 7), true, ((mkRat (186217) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [79, 37, 47, 7, 16, 36, 65], ⟨areaIndex (0, 8, 9), true, ((mkRat (7271) 40000))⟩⟩,
    ⟨.relation (.six 3 4 1 6 7 9), [27, 37, 30, 35, 28, 74, 59], ⟨areaIndex (6, 7, 9), true, ((mkRat (94831) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [0, 44, 7, 28, 1, 39, 59], ⟨areaIndex (0, 6, 9), true, ((mkRat (43047) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 7, 9)), [75, 55, 16], ⟨areaIndex (0, 3, 9), false, ((mkRat (304093) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [44, 78, 92], ⟨areaIndex (0, 4, 9), true, ((mkRat (461001) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [60, 87, 27], ⟨areaIndex (3, 6, 7), false, ((mkRat (266237) 500000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [27, 28, 91], ⟨areaIndex (1, 7, 9), true, ((mkRat (280831) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [35, 85, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (649) 2000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [37, 42, 81], ⟨areaIndex (3, 4, 8), true, ((mkRat (12581) 40000))⟩⟩,
    ⟨.relation (.quad (0, 2, 3, 9) [5] false), [51], ⟨areaIndex (0, 3, 9), true, ((mkRat (141571) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (1, 4, 8, 7, 9) false)) ⟨areaIndex (1, 4, 9), areaIndex (1, 7, 9), areaIndex (1, 4, 7), (mkRat (1023) 1000)⟩, [26, 63], ⟨areaIndex (1, 4, 7), true, ((mkRat (139627) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 7, 9, true⟩, [49, 72, 15, 3, 16, 96, 47], ⟨areaIndex (6, 7, 9), true, ((mkRat (14409) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [52, 88, 69, 6, 99, 33, 37], ⟨areaIndex (3, 5, 9), true, ((mkRat (122949) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [54, 35, 78, 82, 51, 52], ⟨areaIndex (0, 2, 6), false, ((mkRat (347659) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [54, 35, 78, 82, 79, 40, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (49299) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [55, 75, 16, 99, 15, 38, 104], ⟨areaIndex (6, 8, 9), true, ((mkRat (58341) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [56, 42, 90, 99, 9, 40], ⟨areaIndex (3, 7, 9), true, ((mkRat (48287) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [93, 102, 14, 8, 7, 94], ⟨areaIndex (0, 4, 5), true, ((mkRat (212169) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [93, 102, 14, 8, 54, 37], ⟨areaIndex (3, 4, 5), false, ((mkRat (84049) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [58, 44, 92, 78, 79, 45, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (19949) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [60, 106, 96, 76, 48, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (276213) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 5, true⟩, [60, 106, 96, 76, 18, 32, 89], ⟨areaIndex (2, 5, 9), true, ((mkRat (109009) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [60, 106, 96, 76, 25, 98, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (173193) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 0, 3, false⟩, [62, 44, 28, 24, 0, 7, 99], ⟨areaIndex (0, 3, 6), true, ((mkRat (112469) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 0, 5, false⟩, [62, 44, 28, 24, 2, 107, 14], ⟨areaIndex (0, 5, 6), true, ((mkRat (121737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 3, 5, true⟩, [62, 44, 28, 24, 84, 97, 102], ⟨areaIndex (3, 5, 6), true, ((mkRat (167621) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 1, 3, false⟩, [63, 101, 28, 27, 21, 76], ⟨areaIndex (1, 3, 6), true, ((mkRat (150543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 2, 5, true⟩, [63, 101, 28, 27, 18, 89, 111], ⟨areaIndex (2, 5, 6), true, ((mkRat (112877) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [108, 43, 115, 35, 0, 1, 2], ⟨areaIndex (0, 1, 6), true, ((mkRat (9579) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [108, 43, 115, 35, 7, 107], ⟨areaIndex (0, 4, 6), true, ((mkRat (157493) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 3, false⟩, [95, 101, 106, 39, 116, 21], ⟨areaIndex (1, 3, 9), true, ((mkRat (29703) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [95, 101, 106, 39, 32, 117, 89], ⟨areaIndex (2, 5, 9), true, ((mkRat (56443) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 1, 4, 9, 3), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 9) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 4, 9) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 1, 3) false), ((mkRat (62459) 125000))⟩, ⟨.seed (.cap (0, 1, 9) false .box), ((mkRat (2394851583) 3125000000))⟩, ⟨.seed (.cost (0, 3, 9) true [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 9) true .box), ((mkRat (28594357811) 50000000000))⟩⟩) ⟨areaIndex (0, 1, 3), areaIndex (0, 3, 9), areaIndex (0, 1, 9), (mkRat (20164) 15625)⟩, [0, 110], ⟨areaIndex (0, 1, 9), true, ((mkRat (17861) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [27, 118, 86], ⟨areaIndex (0, 1, 7), true, ((mkRat (40289) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [102, 8, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (308949) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [44, 119, 92], ⟨areaIndex (0, 4, 9), true, ((mkRat (7277) 15625))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [35, 116, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (336543) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [60, 116, 27], ⟨areaIndex (3, 6, 7), false, ((mkRat (266111) 500000))⟩⟩,
    ⟨.relation (.fan (1, 7, 9) 6), [27, 28, 101], ⟨areaIndex (1, 7, 9), true, ((mkRat (37659) 125000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [35, 115, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (353621) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 42, 112], ⟨areaIndex (3, 4, 8), true, ((mkRat (359193) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [42, 39, 105], ⟨areaIndex (3, 6, 8), true, ((mkRat (151341) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [8, 122, 0, 14, 110], ⟨areaIndex (0, 1, 5), true, ((mkRat (33057) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 14, 8, 125, 110], ⟨areaIndex (0, 4, 5), true, ((mkRat (234381) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [9, 14, 8, 16, 110], ⟨areaIndex (0, 5, 7), true, ((mkRat (13249) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [22, 27, 116, 80, 60], ⟨areaIndex (1, 6, 8), true, ((mkRat (20799) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 9⟩), [21, 28, 120, 27, 63], ⟨areaIndex (1, 3, 6), true, ((mkRat (38331) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [37, 0, 126, 124, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (1521) 10000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [40, 124, 42, 9, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (24781) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [35, 133, 43, 7, 108], ⟨areaIndex (0, 4, 6), true, ((mkRat (32113) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [40, 86, 9, 109, 127], ⟨areaIndex (0, 7, 8), true, ((mkRat (19679) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [40, 100, 45, 21, 65], ⟨areaIndex (1, 7, 8), true, ((mkRat (5579) 50000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [17, 134, 32, 123, 18, 9, 53], ⟨areaIndex (1, 3, 5), true, ((mkRat (77483) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [109, 0, 140, 136, 15, 21, 61], ⟨areaIndex (0, 6, 7), true, ((mkRat (1633) 10000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [7, 28, 37, 118, 124, 24, 58], ⟨areaIndex (1, 3, 6), true, ((mkRat (157331) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 6, 9, 18, 123, 32, 48], ⟨areaIndex (2, 5, 7), true, ((mkRat (93451) 500000))⟩⟩,
    ⟨.relation (.affine (0, 4, 6, 9)), [44, 139, 92], ⟨areaIndex (0, 4, 9), true, ((mkRat (293) 625))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [35, 144, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (343331) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [60, 144, 27], ⟨areaIndex (3, 6, 7), false, ((mkRat (262717) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [138, 39, 101], ⟨areaIndex (3, 6, 7), true, ((mkRat (76849) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 7, 9, true⟩, [49, 135, 15, 118, 16, 128, 47], ⟨areaIndex (6, 7, 9), true, ((mkRat (1839) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [103, 117, 114, 6, 124, 33, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (16007) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [54, 35, 139, 113, 51, 52], ⟨areaIndex (0, 2, 6), false, ((mkRat (431) 625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [55, 138, 16, 124, 15, 131, 109], ⟨areaIndex (6, 8, 9), true, ((mkRat (12007) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [110, 151, 14, 8, 7, 146], ⟨areaIndex (0, 4, 5), true, ((mkRat (117449) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [110, 151, 14, 8, 54, 37], ⟨areaIndex (3, 4, 5), false, ((mkRat (80053) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [58, 44, 92, 139, 140, 45, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (100299) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 8, true⟩, [60, 149, 27, 144, 22, 141], ⟨areaIndex (1, 6, 8), true, ((mkRat (105827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [60, 138, 128, 137, 48, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (105333) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [60, 138, 128, 137, 25, 130, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (196377) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 0, 3, false⟩, [62, 44, 28, 24, 0, 7, 124], ⟨areaIndex (0, 3, 6), true, ((mkRat (18627) 40000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 0, 5, false⟩, [62, 44, 28, 24, 132, 154, 14], ⟨areaIndex (0, 5, 6), true, ((mkRat (3203) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 3, 5, true⟩, [62, 44, 28, 24, 142, 129, 151], ⟨areaIndex (3, 5, 6), true, ((mkRat (17701) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 2, 5, true⟩, [63, 150, 28, 27, 18, 145, 121], ⟨areaIndex (2, 5, 6), true, ((mkRat (113707) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [155, 43, 162, 35, 0, 1, 132], ⟨areaIndex (0, 1, 6), true, ((mkRat (157751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [155, 43, 162, 35, 7, 154], ⟨areaIndex (0, 4, 6), true, ((mkRat (33731) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [148, 150, 138, 39, 32, 163, 145], ⟨areaIndex (2, 5, 9), true, ((mkRat (56763) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 1, 4, 9, 3), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 9) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 4, 9) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 1, 3) false), ((mkRat (62459) 125000))⟩, ⟨.seed (.cap (0, 1, 9) false .box), ((mkRat (2394851583) 3125000000))⟩, ⟨.seed (.cost (0, 3, 9) true [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 9) true .box), ((mkRat (28594357811) 50000000000))⟩⟩) ⟨areaIndex (0, 1, 3), areaIndex (0, 3, 9), areaIndex (0, 1, 9), (mkRat (20164) 15625)⟩, [0, 158], ⟨areaIndex (0, 1, 9), true, ((mkRat (1183) 4000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [27, 164, 143], ⟨areaIndex (0, 1, 7), true, ((mkRat (414051) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [151, 8, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (39257) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 6), [44, 165, 92], ⟨areaIndex (0, 4, 9), true, ((mkRat (47689) 100000))⟩⟩,
    ⟨.relation (.fan (1, 7, 9) 6), [27, 28, 150], ⟨areaIndex (1, 7, 9), true, ((mkRat (18981) 62500))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [35, 162, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (36301) 100000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 42, 159], ⟨areaIndex (3, 4, 8), true, ((mkRat (382377) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [42, 39, 153], ⟨areaIndex (3, 6, 8), true, ((mkRat (30607) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [8, 167, 0, 14, 158], ⟨areaIndex (0, 1, 5), true, ((mkRat (140457) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 14, 8, 170, 158], ⟨areaIndex (0, 4, 5), true, ((mkRat (30977) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [9, 14, 8, 16, 158], ⟨areaIndex (0, 5, 7), true, ((mkRat (13897) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [37, 0, 147, 169, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (155993) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [40, 169, 42, 9, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (99629) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [35, 176, 43, 7, 155], ⟨areaIndex (0, 4, 6), true, ((mkRat (170531) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [40, 143, 9, 156, 148], ⟨areaIndex (0, 7, 8), true, ((mkRat (161379) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [17, 177, 32, 168, 18, 9, 53], ⟨areaIndex (1, 3, 5), true, ((mkRat (39377) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [156, 0, 181, 144, 15, 21, 61], ⟨areaIndex (0, 6, 7), true, ((mkRat (82551) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [7, 28, 37, 164, 169, 24, 58], ⟨areaIndex (1, 3, 6), true, ((mkRat (79209) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 6, 9, 18, 168, 32, 48], ⟨areaIndex (2, 5, 7), true, ((mkRat (188067) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [37, 7, 158], ⟨areaIndex (0, 4, 9), true, ((mkRat (98569) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [35, 184, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (172209) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [60, 184, 27], ⟨areaIndex (3, 6, 7), false, ((mkRat (524347) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [179, 39, 150], ⟨areaIndex (3, 6, 7), true, ((mkRat (12413) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 7, 9, true⟩, [49, 157, 15, 164, 16, 171, 47], ⟨areaIndex (6, 7, 9), true, ((mkRat (117983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [152, 163, 161, 6, 169, 33, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (129449) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [54, 35, 180, 160, 51, 52], ⟨areaIndex (0, 2, 6), false, ((mkRat (170573) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [55, 179, 16, 169, 15, 174, 156], ⟨areaIndex (6, 8, 9), true, ((mkRat (60363) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [158, 191, 14, 8, 7, 186], ⟨areaIndex (0, 4, 5), true, ((mkRat (250633) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [158, 191, 14, 8, 54, 37], ⟨areaIndex (3, 4, 5), false, ((mkRat (77921) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [58, 44, 92, 180, 181, 45, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (50373) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 8, true⟩, [60, 189, 27, 184, 22, 141], ⟨areaIndex (1, 6, 8), true, ((mkRat (105983) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [60, 179, 171, 178, 48, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (52341) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [60, 179, 171, 178, 25, 173, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (41257) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 0, 3, false⟩, [62, 44, 28, 24, 0, 7, 169], ⟨areaIndex (0, 3, 6), true, ((mkRat (468801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 0, 5, false⟩, [62, 44, 28, 24, 175, 194, 14], ⟨areaIndex (0, 5, 6), true, ((mkRat (66383) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 3, 5, true⟩, [62, 44, 28, 24, 182, 172, 191], ⟨areaIndex (3, 5, 6), true, ((mkRat (180177) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 2, 5, true⟩, [63, 190, 28, 27, 18, 185, 166], ⟨areaIndex (2, 5, 6), true, ((mkRat (28509) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [195, 43, 202, 35, 0, 1, 175], ⟨areaIndex (0, 1, 6), true, ((mkRat (160751) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [188, 190, 179, 39, 32, 203, 185], ⟨areaIndex (2, 5, 9), true, ((mkRat (56929) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 1, 4, 9, 3), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 9) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 4, 9) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 1, 3) false), ((mkRat (62459) 125000))⟩, ⟨.seed (.cap (0, 1, 9) false .box), ((mkRat (2394851583) 3125000000))⟩, ⟨.seed (.cost (0, 3, 9) true [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 9) true .box), ((mkRat (28594357811) 50000000000))⟩⟩) ⟨areaIndex (0, 1, 3), areaIndex (0, 3, 9), areaIndex (0, 1, 9), (mkRat (20164) 15625)⟩, [0, 198], ⟨areaIndex (0, 1, 9), true, ((mkRat (29701) 100000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [27, 204, 183], ⟨areaIndex (0, 1, 7), true, ((mkRat (418853) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [191, 8, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (315449) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 9) 6), [27, 28, 190], ⟨areaIndex (1, 7, 9), true, ((mkRat (303983) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [35, 202, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (366177) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 42, 199], ⟨areaIndex (3, 4, 8), true, ((mkRat (78457) 200000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [42, 39, 193], ⟨areaIndex (3, 6, 8), true, ((mkRat (153363) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [8, 206, 0, 14, 198], ⟨areaIndex (0, 1, 5), true, ((mkRat (28311) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 14, 8, 186, 198], ⟨areaIndex (0, 4, 5), true, ((mkRat (7881) 31250))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [9, 14, 8, 16, 198], ⟨areaIndex (0, 5, 7), true, ((mkRat (69917) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [37, 0, 187, 208, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (156823) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [40, 208, 42, 9, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (99767) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [35, 214, 43, 7, 195], ⟨areaIndex (0, 4, 6), true, ((mkRat (3517) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [40, 183, 9, 196, 188], ⟨areaIndex (0, 7, 8), true, ((mkRat (1301) 8000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [17, 215, 32, 207, 18, 9, 53], ⟨areaIndex (1, 3, 5), true, ((mkRat (158239) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [196, 0, 219, 184, 15, 21, 61], ⟨areaIndex (0, 6, 7), true, ((mkRat (33161) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [7, 28, 37, 204, 208, 24, 58], ⟨areaIndex (1, 3, 6), true, ((mkRat (31783) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 6, 9, 18, 207, 32, 48], ⟨areaIndex (2, 5, 7), true, ((mkRat (23571) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [37, 7, 198], ⟨areaIndex (0, 4, 9), true, ((mkRat (4961) 10000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [35, 222, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (68983) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [60, 222, 27], ⟨areaIndex (3, 6, 7), false, ((mkRat (10477) 20000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [217, 39, 190], ⟨areaIndex (3, 6, 7), true, ((mkRat (1243) 4000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 7, 9, true⟩, [49, 197, 15, 204, 16, 209, 47], ⟨areaIndex (6, 7, 9), true, ((mkRat (59009) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [192, 203, 201, 6, 208, 33, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (130179) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [54, 35, 218, 200, 51, 52], ⟨areaIndex (0, 2, 6), false, ((mkRat (84799) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [55, 217, 16, 208, 15, 212, 196], ⟨areaIndex (6, 8, 9), true, ((mkRat (3781) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [198, 229, 14, 8, 7, 224], ⟨areaIndex (0, 4, 5), true, ((mkRat (25277) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [198, 229, 14, 8, 54, 37], ⟨areaIndex (3, 4, 5), false, ((mkRat (310547) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [58, 44, 92, 218, 219, 45, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (100887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 1, 8, true⟩, [60, 227, 27, 222, 22, 141], ⟨areaIndex (1, 6, 8), true, ((mkRat (53027) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [60, 217, 209, 216, 48, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (26149) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [60, 217, 209, 216, 25, 211, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (105137) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 0, 3, false⟩, [62, 44, 28, 24, 0, 7, 208], ⟨areaIndex (0, 3, 6), true, ((mkRat (234827) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 0, 5, false⟩, [62, 44, 28, 24, 213, 232, 14], ⟨areaIndex (0, 5, 6), true, ((mkRat (66697) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 3, 5, true⟩, [62, 44, 28, 24, 220, 210, 229], ⟨areaIndex (3, 5, 6), true, ((mkRat (181379) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 2, 5, true⟩, [63, 228, 28, 27, 18, 223, 205], ⟨areaIndex (2, 5, 6), true, ((mkRat (114187) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [233, 43, 240, 35, 0, 1, 213], ⟨areaIndex (0, 1, 6), true, ((mkRat (161163) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [226, 228, 217, 39, 32, 241, 223], ⟨areaIndex (2, 5, 9), true, ((mkRat (114001) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 1, 4, 9, 3), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 9) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 4, 9) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 1, 3) false), ((mkRat (62459) 125000))⟩, ⟨.seed (.cap (0, 1, 9) false .box), ((mkRat (2394851583) 3125000000))⟩, ⟨.seed (.cost (0, 3, 9) true [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 9) true .box), ((mkRat (28594357811) 50000000000))⟩⟩) ⟨areaIndex (0, 1, 3), areaIndex (0, 3, 9), areaIndex (0, 1, 9), (mkRat (20164) 15625)⟩, [0, 236], ⟨areaIndex (0, 1, 9), true, ((mkRat (297177) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [27, 242, 221], ⟨areaIndex (0, 1, 7), true, ((mkRat (6562) 15625))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [229, 8, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (316179) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 9) 6), [27, 28, 228], ⟨areaIndex (1, 7, 9), true, ((mkRat (152009) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [35, 240, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (367379) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 42, 237], ⟨areaIndex (3, 4, 8), true, ((mkRat (198137) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [42, 39, 231], ⟨areaIndex (3, 6, 8), true, ((mkRat (19187) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [8, 244, 0, 14, 236], ⟨areaIndex (0, 1, 5), true, ((mkRat (141701) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 14, 8, 224, 236], ⟨areaIndex (0, 4, 5), true, ((mkRat (126489) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [9, 14, 8, 16, 236], ⟨areaIndex (0, 5, 7), true, ((mkRat (139949) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [37, 0, 225, 246, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (39309) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [40, 246, 42, 9, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (99839) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [35, 252, 43, 7, 233], ⟨areaIndex (0, 4, 6), true, ((mkRat (176611) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [40, 221, 9, 234, 226], ⟨areaIndex (0, 7, 8), true, ((mkRat (163091) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [17, 253, 32, 245, 18, 9, 53], ⟨areaIndex (1, 3, 5), true, ((mkRat (158393) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [234, 0, 257, 222, 15, 21, 61], ⟨areaIndex (0, 6, 7), true, ((mkRat (16607) 100000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [7, 28, 37, 242, 246, 24, 58], ⟨areaIndex (1, 3, 6), true, ((mkRat (31809) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 6, 9, 18, 245, 32, 48], ⟨areaIndex (2, 5, 7), true, ((mkRat (37737) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [37, 7, 236], ⟨areaIndex (0, 4, 9), true, ((mkRat (49653) 100000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [35, 260, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (69009) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [60, 260, 27], ⟨areaIndex (3, 6, 7), false, ((mkRat (13093) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 7, 9, true⟩, [49, 235, 15, 242, 16, 247, 47], ⟨areaIndex (6, 7, 9), true, ((mkRat (59011) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [230, 241, 239, 6, 246, 33, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (26113) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [54, 35, 256, 238, 51, 52], ⟨areaIndex (0, 2, 6), false, ((mkRat (338917) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [55, 255, 16, 246, 15, 250, 234], ⟨areaIndex (6, 8, 9), true, ((mkRat (60543) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [236, 266, 14, 8, 7, 262], ⟨areaIndex (0, 4, 5), true, ((mkRat (50611) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [236, 266, 14, 8, 54, 37], ⟨areaIndex (3, 4, 5), false, ((mkRat (620791) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [58, 44, 92, 256, 257, 45, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (5047) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [60, 255, 247, 254, 48, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (52289) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [60, 255, 247, 254, 25, 249, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (211851) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 0, 3, false⟩, [62, 44, 28, 24, 0, 7, 246], ⟨areaIndex (0, 3, 6), true, ((mkRat (470101) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 0, 5, false⟩, [62, 44, 28, 24, 251, 269, 14], ⟨areaIndex (0, 5, 6), true, ((mkRat (133477) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 3, 5, true⟩, [62, 44, 28, 24, 258, 248, 266], ⟨areaIndex (3, 5, 6), true, ((mkRat (181879) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 2, 5, true⟩, [63, 265, 28, 27, 18, 261, 243], ⟨areaIndex (2, 5, 6), true, ((mkRat (22847) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [270, 43, 276, 35, 0, 1, 251], ⟨areaIndex (0, 1, 6), true, ((mkRat (80609) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [264, 265, 255, 39, 32, 277, 261], ⟨areaIndex (2, 5, 9), true, ((mkRat (114039) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 1, 4, 9, 3), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 9) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 4, 9) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 1, 3) false), ((mkRat (62459) 125000))⟩, ⟨.seed (.cap (0, 1, 9) false .box), ((mkRat (2394851583) 3125000000))⟩, ⟨.seed (.cost (0, 3, 9) true [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 9) true .box), ((mkRat (28594357811) 50000000000))⟩⟩) ⟨areaIndex (0, 1, 3), areaIndex (0, 3, 9), areaIndex (0, 1, 9), (mkRat (20164) 15625)⟩, [0, 272], ⟨areaIndex (0, 1, 9), true, ((mkRat (74303) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [27, 278, 259], ⟨areaIndex (0, 1, 7), true, ((mkRat (6567) 15625))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [266, 8, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (63313) 200000))⟩⟩,
    ⟨.relation (.fan (1, 7, 9) 6), [27, 28, 265], ⟨areaIndex (1, 7, 9), true, ((mkRat (152011) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [35, 276, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (367879) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 42, 273], ⟨areaIndex (3, 4, 8), true, ((mkRat (397851) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [42, 39, 268], ⟨areaIndex (3, 6, 8), true, ((mkRat (153543) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [8, 280, 0, 14, 272], ⟨areaIndex (0, 1, 5), true, ((mkRat (141731) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 14, 8, 262, 272], ⟨areaIndex (0, 4, 5), true, ((mkRat (126549) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [9, 14, 8, 16, 272], ⟨areaIndex (0, 5, 7), true, ((mkRat (139973) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [37, 0, 263, 282, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (39353) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [40, 282, 42, 9, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (99877) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [35, 288, 43, 7, 270], ⟨areaIndex (0, 4, 6), true, ((mkRat (35343) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [40, 259, 9, 271, 264], ⟨areaIndex (0, 7, 8), true, ((mkRat (163249) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [17, 289, 32, 281, 18, 9, 53], ⟨areaIndex (1, 3, 5), true, ((mkRat (39609) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [271, 0, 293, 260, 15, 21, 61], ⟨areaIndex (0, 6, 7), true, ((mkRat (41539) 250000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [7, 28, 37, 278, 282, 24, 58], ⟨areaIndex (1, 3, 6), true, ((mkRat (31819) 200000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 6, 9, 18, 281, 32, 48], ⟨areaIndex (2, 5, 7), true, ((mkRat (94359) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [37, 7, 272], ⟨areaIndex (0, 4, 9), true, ((mkRat (24831) 50000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [35, 296, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (69019) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [60, 296, 27], ⟨areaIndex (3, 6, 7), false, ((mkRat (52367) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [267, 277, 275, 6, 282, 33, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (130677) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [54, 35, 292, 274, 51, 52], ⟨areaIndex (0, 2, 6), false, ((mkRat (338879) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [55, 291, 16, 282, 15, 286, 271], ⟨areaIndex (6, 8, 9), true, ((mkRat (60561) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [272, 301, 14, 8, 7, 298], ⟨areaIndex (0, 4, 5), true, ((mkRat (126557) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [272, 301, 14, 8, 54, 37], ⟨areaIndex (3, 4, 5), false, ((mkRat (77591) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [58, 44, 92, 292, 293, 45, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (50479) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [60, 291, 283, 290, 48, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (32679) 62500))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [60, 291, 283, 290, 25, 285, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (21247) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 0, 3, false⟩, [62, 44, 28, 24, 0, 7, 282], ⟨areaIndex (0, 3, 6), true, ((mkRat (470337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 0, 5, false⟩, [62, 44, 28, 24, 287, 304, 14], ⟨areaIndex (0, 5, 6), true, ((mkRat (26699) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 3, 5, true⟩, [62, 44, 28, 24, 294, 284, 301], ⟨areaIndex (3, 5, 6), true, ((mkRat (45513) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 2, 5, true⟩, [63, 265, 28, 27, 18, 297, 279], ⟨areaIndex (2, 5, 6), true, ((mkRat (114247) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [305, 43, 311, 35, 0, 1, 287], ⟨areaIndex (0, 1, 6), true, ((mkRat (16123) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [300, 265, 291, 39, 32, 312, 297], ⟨areaIndex (2, 5, 9), true, ((mkRat (114051) 1000000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 1, 4, 9, 3), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 9) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 4, 9) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 1, 3) false), ((mkRat (62459) 125000))⟩, ⟨.seed (.cap (0, 1, 9) false .box), ((mkRat (2394851583) 3125000000))⟩, ⟨.seed (.cost (0, 3, 9) true [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 9) true .box), ((mkRat (28594357811) 50000000000))⟩⟩) ⟨areaIndex (0, 1, 3), areaIndex (0, 3, 9), areaIndex (0, 1, 9), (mkRat (20164) 15625)⟩, [0, 307], ⟨areaIndex (0, 1, 9), true, ((mkRat (148611) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [27, 313, 295], ⟨areaIndex (0, 1, 7), true, ((mkRat (210193) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [301, 8, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (316677) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [35, 311, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (92013) 250000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 42, 308], ⟨areaIndex (3, 4, 8), true, ((mkRat (39847) 100000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [42, 39, 303], ⟨areaIndex (3, 6, 8), true, ((mkRat (153561) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [8, 315, 0, 14, 307], ⟨areaIndex (0, 1, 5), true, ((mkRat (7087) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 14, 8, 298, 307], ⟨areaIndex (0, 4, 5), true, ((mkRat (253127) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [9, 14, 8, 16, 307], ⟨areaIndex (0, 5, 7), true, ((mkRat (6999) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [37, 0, 299, 317, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (39367) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [40, 317, 42, 9, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (6243) 62500))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [35, 322, 43, 7, 305], ⟨areaIndex (0, 4, 6), true, ((mkRat (88369) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [40, 295, 9, 306, 300], ⟨areaIndex (0, 7, 8), true, ((mkRat (163303) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [17, 323, 32, 316, 18, 9, 53], ⟨areaIndex (1, 3, 5), true, ((mkRat (158449) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [306, 0, 327, 296, 15, 21, 61], ⟨areaIndex (0, 6, 7), true, ((mkRat (166187) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [7, 28, 37, 313, 317, 24, 58], ⟨areaIndex (1, 3, 6), true, ((mkRat (159109) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 6, 9, 18, 316, 32, 48], ⟨areaIndex (2, 5, 7), true, ((mkRat (23591) 125000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [37, 7, 307], ⟨areaIndex (0, 4, 9), true, ((mkRat (248323) 500000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [35, 330, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (345109) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [60, 330, 27], ⟨areaIndex (3, 6, 7), false, ((mkRat (65457) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [302, 312, 310, 6, 317, 33, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (8169) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [54, 35, 326, 309, 51, 52], ⟨areaIndex (0, 2, 6), false, ((mkRat (677741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [55, 325, 16, 317, 15, 320, 306], ⟨areaIndex (6, 8, 9), true, ((mkRat (24227) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [307, 335, 14, 8, 7, 332], ⟨areaIndex (0, 4, 5), true, ((mkRat (253131) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [307, 335, 14, 8, 54, 37], ⟨areaIndex (3, 4, 5), false, ((mkRat (62071) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [58, 44, 92, 326, 327, 45, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (25241) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [60, 325, 283, 324, 48, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (522857) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [60, 325, 283, 324, 25, 319, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (212713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 0, 3, false⟩, [62, 44, 28, 24, 0, 7, 317], ⟨areaIndex (0, 3, 6), true, ((mkRat (235203) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 0, 5, false⟩, [62, 44, 28, 24, 321, 338, 14], ⟨areaIndex (0, 5, 6), true, ((mkRat (267) 2000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 3, 5, true⟩, [62, 44, 28, 24, 328, 318, 335], ⟨areaIndex (3, 5, 6), true, ((mkRat (36421) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 2, 5, true⟩, [63, 265, 28, 27, 18, 331, 314], ⟨areaIndex (2, 5, 6), true, ((mkRat (114251) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [339, 43, 345, 35, 0, 1, 321], ⟨areaIndex (0, 1, 6), true, ((mkRat (161233) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [334, 265, 325, 39, 32, 346, 331], ⟨areaIndex (2, 5, 9), true, ((mkRat (57027) 500000))⟩⟩,
    ⟨.support (.pentagon ⟨(0, 1, 4, 9, 3), false, ((mkRat (38) 125), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.cost (0, 1, 4) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 4, 9) false [6]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (3, 4, 9) false []), ((mkRat (93) 1000))⟩, ⟨.seed (.floor (0, 1, 3) false), ((mkRat (62459) 125000))⟩, ⟨.seed (.cap (0, 1, 9) false .box), ((mkRat (2394851583) 3125000000))⟩, ⟨.seed (.cost (0, 3, 9) true [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cap (1, 3, 9) true .box), ((mkRat (28594357811) 50000000000))⟩⟩) ⟨areaIndex (0, 1, 3), areaIndex (0, 3, 9), areaIndex (0, 1, 9), (mkRat (20164) 15625)⟩, [0, 341], ⟨areaIndex (0, 1, 9), true, ((mkRat (11889) 40000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [27, 347, 329], ⟨areaIndex (0, 1, 7), true, ((mkRat (21021) 50000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [335, 8, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (9897) 31250))⟩⟩,
    ⟨.relation (.fan (3, 4, 5) 6), [35, 345, 43], ⟨areaIndex (3, 4, 5), true, ((mkRat (73621) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 42, 342], ⟨areaIndex (3, 4, 8), true, ((mkRat (398713) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [42, 39, 337], ⟨areaIndex (3, 6, 8), true, ((mkRat (61427) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [8, 349, 0, 14, 341], ⟨areaIndex (0, 1, 5), true, ((mkRat (141743) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [7, 14, 8, 332, 341], ⟨areaIndex (0, 4, 5), true, ((mkRat (50627) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [9, 14, 8, 16, 341], ⟨areaIndex (0, 5, 7), true, ((mkRat (69991) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [37, 0, 333, 351, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (157481) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [40, 351, 42, 9, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (99891) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [35, 356, 43, 7, 339], ⟨areaIndex (0, 4, 6), true, ((mkRat (22093) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [40, 329, 9, 340, 334], ⟨areaIndex (0, 7, 8), true, ((mkRat (163321) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [17, 357, 32, 350, 18, 9, 53], ⟨areaIndex (1, 3, 5), true, ((mkRat (158453) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [7, 28, 37, 347, 351, 24, 58], ⟨areaIndex (1, 3, 6), true, ((mkRat (19889) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 6, 9, 18, 350, 32, 48], ⟨areaIndex (2, 5, 7), true, ((mkRat (47183) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 2, 5)), [18, 6, 355], ⟨areaIndex (0, 1, 2), true, ((mkRat (327743) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [37, 7, 341], ⟨areaIndex (0, 4, 9), true, ((mkRat (496653) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [35, 363, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (43139) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [60, 363, 27], ⟨areaIndex (3, 6, 7), false, ((mkRat (523653) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [336, 346, 344, 6, 351, 33, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (130711) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [54, 35, 360, 343, 51, 52], ⟨areaIndex (0, 2, 6), false, ((mkRat (677737) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [55, 359, 16, 351, 15, 354, 340], ⟨areaIndex (6, 8, 9), true, ((mkRat (121139) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [341, 369, 14, 8, 7, 366], ⟨areaIndex (0, 4, 5), true, ((mkRat (15821) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [341, 369, 14, 8, 54, 37], ⟨areaIndex (3, 4, 5), false, ((mkRat (124141) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [58, 44, 92, 360, 361, 45, 47], ⟨areaIndex (6, 7, 8), true, ((mkRat (50483) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 0, 3, true⟩, [60, 359, 283, 358, 48, 55], ⟨areaIndex (0, 3, 9), false, ((mkRat (104571) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [60, 359, 283, 358, 25, 353, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (26601) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 0, 5, false⟩, [62, 44, 28, 24, 355, 372, 14], ⟨areaIndex (0, 5, 6), true, ((mkRat (133501) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 3, 5, true⟩, [62, 44, 28, 24, 362, 352, 369], ⟨areaIndex (3, 5, 6), true, ((mkRat (4553) 25000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 2, 5, true⟩, [63, 265, 28, 27, 18, 364, 348], ⟨areaIndex (2, 5, 6), true, ((mkRat (114253) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [373, 43, 378, 35, 0, 1, 355], ⟨areaIndex (0, 1, 6), true, ((mkRat (80617) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [368, 265, 359, 39, 32, 379, 364], ⟨areaIndex (2, 5, 9), true, ((mkRat (14257) 125000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [381, 6, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (37507) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [369, 8, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (316711) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 42, 376], ⟨areaIndex (3, 4, 8), true, ((mkRat (49851) 125000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [42, 39, 371], ⟨areaIndex (3, 6, 8), true, ((mkRat (307139) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [9, 14, 8, 16, 375], ⟨areaIndex (0, 5, 7), true, ((mkRat (139983) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [37, 0, 367, 383, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (31497) 200000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [7, 28, 37, 380, 383, 24, 58], ⟨areaIndex (1, 3, 6), true, ((mkRat (159113) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [37, 7, 375], ⟨areaIndex (0, 4, 9), true, ((mkRat (99331) 200000))⟩⟩,
    ⟨.relation (.affine (1, 3, 4, 6)), [35, 388, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (345113) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [370, 379, 377, 6, 383, 33, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (130713) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [55, 359, 16, 383, 15, 385, 374], ⟨areaIndex (6, 8, 9), true, ((mkRat (6057) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [375, 391, 14, 8, 375], ⟨areaIndex (0, 3, 5), false, ((mkRat (149571) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [60, 359, 283, 387, 25, 384, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (106423) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 0, 2, false⟩, [62, 44, 28, 24, 365, 5, 382], ⟨areaIndex (0, 2, 6), true, ((mkRat (34413) 100000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [391, 8, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (316713) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 42, 394], ⟨areaIndex (3, 4, 8), true, ((mkRat (199423) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [42, 39, 392], ⟨areaIndex (3, 6, 8), true, ((mkRat (15357) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [37, 0, 390, 396, 54], ⟨areaIndex (1, 3, 9), true, ((mkRat (78743) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [40, 396, 42, 9, 56], ⟨areaIndex (3, 7, 9), true, ((mkRat (24973) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [400, 60, 283], ⟨areaIndex (1, 3, 9), false, ((mkRat (371851) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [400, 39, 265], ⟨areaIndex (3, 6, 7), true, ((mkRat (155457) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [60, 400, 283, 399, 25, 397, 45], ⟨areaIndex (4, 8, 9), true, ((mkRat (10643) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 0, 3, false⟩, [62, 44, 28, 24, 0, 7, 396], ⟨areaIndex (0, 3, 6), true, ((mkRat (117607) 250000))⟩⟩]⟩,
   ⟨[⟨.endpoint 395 (0, 2, 6) true, [((mkRat (-34413) 100000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 402 (3, 6, 7) false, [((mkRat (-155457) 500000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 403 (4, 8, 9) false, [((mkRat (-10643) 50000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 43 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 393 (0, 3, 5) true, [((mkRat (149571) 500000), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 386 (0, 5, 7) true, [((mkRat (-139983) 1000000), []), (1, [4, 9]), (-1, [5, 8])]⟩,
    ⟨.endpoint 388 (1, 3, 6) true, [((mkRat (-159113) 1000000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 28 (1, 6, 9) false, [((mkRat (-93) 1000), []), (1, [0, 6]), (-1, [0, 12]), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 404 (0, 3, 6) true, [((mkRat (-117607) 250000), []), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 375 (0, 3, 9) true, [((mkRat (104571) 200000), []), (1, [2, 12]), (-1, [13])]⟩,
    ⟨.endpoint 389 (0, 4, 9) false, [((mkRat (-99331) 200000), []), (-1, [3, 13]), (1, [12])]⟩,
    ⟨.endpoint 283 (1, 7, 9) false, [((mkRat (-152011) 500000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.relation (.quad (0, 2, 3, 9) [5] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.pentagon ⟨⟨(3, 9, 4, 1, 0), true, ((mkRat (3049) 10000), (mkRat (2641) 5000), (mkRat (3049) 10000)), ⟨.record 37, (mkRat (93) 1000)⟩, ⟨.record 26, (mkRat (279) 1000)⟩, ⟨.record 1, (mkRat (93) 1000)⟩, ⟨.record 396, (mkRat (316713) 1000000)⟩, ⟨.record 401, (mkRat (371851) 1000000)⟩, ⟨.record 0, (mkRat (62459) 125000)⟩, ⟨.record 50, (mkRat (2394851583) 3125000000)⟩⟩, true, ⟨.record 375, (mkRat (104571) 200000)⟩⟩, [((mkRat (-772189) 1000000), [0]), ((mkRat (323761) 250000), [0, 12])]⟩,
    ⟨.endpoint 37 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 382 (0, 2, 9) true, [((mkRat (-37507) 125000), []), (1, [1, 13])]⟩,
    ⟨.endpoint 42 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 8 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 14 (0, 5, 9) true, [((mkRat (-93) 1000), []), (1, [4, 13]), (-1, [5, 12])]⟩,
    ⟨.endpoint 27 (1, 6, 7) true, [((mkRat (-93) 1000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (2, 3, 4, 5) [6] false), [((mkRat (551) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 3]), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 21 (1, 3, 7) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 398 (3, 6, 8) false, [((mkRat (-15357) 50000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩],
    [⟨0, 7, true, ((mkRat (6034) 15625))⟩,
    ⟨1, 6, false, ((mkRat (599217) 1000000))⟩,
    ⟨2, 13, false, ((mkRat (181403) 250000))⟩,
    ⟨3, 6, true, ((mkRat (121157) 500000))⟩,
    ⟨4, 5, false, ((mkRat (1029) 2500))⟩,
    ⟨5, 4, true, ((mkRat (265827) 1000000))⟩,
    ⟨6, 7, true, ((mkRat (84381) 200000))⟩,
    ⟨7, 7, true, ((mkRat (45101) 100000))⟩,
    ⟨8, 7, true, ((mkRat (99143) 200000))⟩,
    ⟨9, 13, false, ((mkRat (341459) 500000))⟩,
    ⟨10, 12, true, ((mkRat (107151) 200000))⟩,
    ⟨11, 13, false, ((mkRat (290603) 500000))⟩,
    ⟨12, 13, true, ((mkRat (191429) 500000))⟩,
    ⟨13, 12, true, ((mkRat (74533) 125000))⟩,
    ⟨14, 12, true, ((mkRat (626987) 1000000))⟩,
    ⟨15, 1, true, ((mkRat (64533) 125000))⟩,
    ⟨16, 12, false, ((mkRat (858887) 1000000))⟩,
    ⟨3, 6, true, ((mkRat (123661) 500000))⟩,
    ⟨17, 5, true, ((mkRat (6037) 50000))⟩,
    ⟨5, 4, true, ((mkRat (13393) 50000))⟩,
    ⟨18, 4, true, ((mkRat (145131) 500000))⟩,
    ⟨19, 7, false, ((mkRat (3977) 5000))⟩,
    ⟨7, 7, true, ((mkRat (263227) 500000))⟩,
    ⟨11, 13, false, ((mkRat (580203) 1000000))⟩,
    ⟨20, 0, true, ((mkRat (64533) 125000))⟩,
    ⟨12, 13, true, ((mkRat (399839) 1000000))⟩,
    ⟨21, 4, false, ((mkRat (602441) 1000000))⟩,
    ⟨22, 8, true, ((mkRat (100187) 125000))⟩,
    ⟨14, 12, true, ((mkRat (62799) 100000))⟩,
    ⟨15, 1, true, ((mkRat (129289) 250000))⟩,
    ⟨16, 12, false, ((mkRat (428307) 500000))⟩,
    ⟨3, 6, true, ((mkRat (253387) 1000000))⟩,
    ⟨17, 5, true, ((mkRat (12329) 100000))⟩,
    ⟨4, 5, false, ((mkRat (41127) 100000))⟩,
    ⟨18, 4, true, ((mkRat (293733) 1000000))⟩,
    ⟨18, 5, false, ((mkRat (408507) 1000000))⟩,
    ⟨19, 7, false, ((mkRat (397667) 500000))⟩,
    ⟨7, 7, true, ((mkRat (543389) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (18131) 31250))⟩,
    ⟨23, 6, false, ((mkRat (59831) 100000))⟩,
    ⟨20, 0, true, ((mkRat (129289) 250000))⟩,
    ⟨12, 13, true, ((mkRat (16001) 40000))⟩,
    ⟨21, 4, false, ((mkRat (300217) 500000))⟩],
    [((mkRat (129289) 250000), (mkRat (11139) 12500)), ((mkRat (129289) 250000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (293733) 1000000), (mkRat (300217) 500000)), ((mkRat (12329) 100000), (mkRat (408507) 1000000)), ((mkRat (253387) 1000000), (mkRat (59831) 100000)), ((mkRat (543389) 1000000), (mkRat (397667) 500000)), ((mkRat (100187) 125000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (62799) 100000), (mkRat (428307) 500000)), ((mkRat (16001) 40000), (mkRat (18131) 31250))]⟩⟩

def bittt_node_rpmpmmpppmmmmppmStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-21601517309) 50000000000)),
    .box (0, 3, 9) true ((mkRat (-60147572273) 250000000000)),
    .box (0, 4, 5) false ((mkRat (-33109115523) 250000000000)),
    .box (0, 4, 6) false ((mkRat (7580732237) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-1558221367) 3906250000)),
    .box (0, 5, 8) true ((mkRat (44908838073) 500000000000)),
    .box (0, 8, 9) false ((mkRat (-33003453381) 500000000000)),
    .box (1, 2, 9) true ((mkRat (-304974681) 2500000000)),
    .box (1, 3, 9) true ((mkRat (2418165299) 50000000000)),
    .box (1, 5, 6) true ((mkRat (86501655023) 1000000000000)),
    .box (1, 5, 7) true ((mkRat (-169679752237) 1000000000000)),
    .box (1, 5, 8) true ((mkRat (-179259710471) 1000000000000)),
    .box (1, 5, 9) true ((mkRat (65592167) 31250000000)),
    .box (1, 7, 9) false ((mkRat (-11355541599) 100000000000)),
    .box (1, 8, 9) false ((mkRat (-96440693957) 500000000000)),
    .box (2, 4, 9) false ((mkRat (646071931) 10000000000)),
    .box (2, 5, 7) false ((mkRat (9559630329) 250000000000)),
    .box (2, 5, 8) false ((mkRat (1932732113) 25000000000)),
    .box (2, 5, 9) false ((mkRat (8663126379) 250000000000)),
    .box (2, 6, 7) false ((mkRat (-5192612967) 62500000000)),
    .box (2, 6, 8) false ((mkRat (13711862933) 250000000000)),
    .box (2, 6, 9) false ((mkRat (9214491517) 100000000000)),
    .box (3, 4, 5) true ((mkRat (-10682334061) 125000000000)),
    .box (3, 5, 8) false ((mkRat (-48266770603) 250000000000)),
    .box (3, 5, 9) false ((mkRat (-342365281) 125000000000)),
    .box (3, 6, 8) false ((mkRat (-6686435129) 250000000000)),
    .box (4, 5, 7) true ((mkRat (-99538013533) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-6045727997) 500000000000)),
    .box (4, 6, 7) true ((mkRat (-21100171797) 500000000000)),
    .box (5, 6, 7) false ((mkRat (75154992889) 1000000000000)),
    .box (6, 7, 9) false ((mkRat (721594683) 100000000000)),
    .box (6, 8, 9) false ((mkRat (4647693439) 500000000000)),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 6), [], 2, ((2, 5, 6), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (34005915151) 50000000000))],
   ⟨[(.floor (0, 1, 3) false, ((mkRat (129289) 250000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (12953077043) 31250000000))),
    (.floor (0, 1, 9) false, ((mkRat (8119219911) 25000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (115813855629) 125000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 6) true, ((mkRat (21601517309) 50000000000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 8) true, ((mkRat (377214745741) 500000000000))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (56748138629) 125000000000))),
    (.floor (0, 4, 9) false, ((mkRat (1558221367) 3906250000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (1866281939) 12500000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 8, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (11139) 12500))),
    (.cap (0, 1, 8) false .box, ((mkRat (9803645541) 12500000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (1036606479) 6250000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (11139) 12500))),
    (.cap (0, 2, 7) true .box, ((mkRat (4901839479) 6250000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (989109616551) 1000000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (99560035241) 125000000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (14702797191) 15625000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (51465684757) 100000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (784294332677) 1000000000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (32594743643) 40000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (161458802089) 250000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (155153) 200000))),
    (.cap (1, 3, 8) true .box, ((mkRat (846156243081) 1000000000000))),
    (.cap (1, 4, 9) false .box, ((mkRat (22992970139) 50000000000))),
    (.cap (1, 7, 9) false .box, ((mkRat (24209418299) 50000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (315545107201) 500000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (138961698379) 200000000000))),
    (.cap (3, 6, 7) false .box, ((mkRat (115839246789) 200000000000)))], #[⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [7, 3, 0, 14, 54], ⟨areaIndex (0, 1, 5), true, ((mkRat (76069) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [6, 14, 7, 13, 54], ⟨areaIndex (0, 4, 5), true, ((mkRat (119753) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [9, 14, 7, 16, 54], ⟨areaIndex (0, 5, 7), true, ((mkRat (142213) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 6, 7, 9⟩), [27, 3, 28, 2, 61], ⟨areaIndex (0, 1, 6), true, ((mkRat (70997) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [19, 29, 21, 25, 59], ⟨areaIndex (1, 4, 7), true, ((mkRat (106941) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [22, 27, 20, 29, 58], ⟨areaIndex (1, 6, 8), true, ((mkRat (47173) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 9⟩), [21, 28, 23, 27, 61], ⟨areaIndex (1, 3, 6), true, ((mkRat (75581) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [36, 9, 39, 6, 53], ⟨areaIndex (3, 4, 7), true, ((mkRat (14867) 50000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [37, 10, 40, 6, 54], ⟨areaIndex (3, 4, 8), true, ((mkRat (243) 800))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [39, 11, 40, 9, 53], ⟨areaIndex (3, 7, 9), true, ((mkRat (24041) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 7, 9⟩), [74, 71, 38, 21, 64], ⟨areaIndex (1, 3, 9), true, ((mkRat (136531) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [37, 1, 26, 6, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (163919) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [35, 66, 41, 6, 62], ⟨areaIndex (0, 4, 6), true, ((mkRat (42957) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [39, 12, 43, 9, 63], ⟨areaIndex (0, 7, 8), true, ((mkRat (153657) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [39, 69, 43, 21, 63], ⟨areaIndex (1, 7, 8), true, ((mkRat (21441) 200000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 7 8), [39, 65, 79, 7, 22, 67, 58], ⟨areaIndex (0, 5, 8), true, ((mkRat (79157) 500000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [17, 67, 32, 2, 18, 9, 50], ⟨areaIndex (1, 3, 5), true, ((mkRat (31703) 200000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [34, 15, 41, 10, 35, 80, 55], ⟨areaIndex (3, 5, 6), true, ((mkRat (70657) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [44, 0, 78, 71, 15, 21, 59], ⟨areaIndex (0, 6, 7), true, ((mkRat (80283) 500000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [6, 28, 37, 68, 11, 24, 56], ⟨areaIndex (1, 3, 6), true, ((mkRat (153789) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [76, 5, 6, 18, 1, 32, 46], ⟨areaIndex (2, 4, 5), true, ((mkRat (140613) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 5, 9, 18, 2, 32, 46], ⟨areaIndex (2, 5, 7), true, ((mkRat (94057) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [78, 37, 45, 6, 16, 73, 63], ⟨areaIndex (0, 8, 9), true, ((mkRat (185237) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 6 7 9), [27, 37, 30, 35, 28, 72, 57], ⟨areaIndex (6, 7, 9), true, ((mkRat (1506) 15625))⟩⟩,
    ⟨.relation (.six 3 4 1 6 8 9), [70, 37, 31, 35, 28, 73, 57], ⟨areaIndex (6, 8, 9), true, ((mkRat (97501) 1000000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [0, 42, 6, 28, 1, 38, 57], ⟨areaIndex (0, 6, 9), true, ((mkRat (221279) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [37, 6, 54], ⟨areaIndex (0, 4, 9), true, ((mkRat (504853) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [58, 84, 27], ⟨areaIndex (3, 6, 7), false, ((mkRat (33061) 62500))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [27, 28, 88], ⟨areaIndex (1, 7, 9), true, ((mkRat (17649) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [35, 82, 41], ⟨areaIndex (3, 4, 5), true, ((mkRat (163657) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 8, 9)), [40, 38, 89], ⟨areaIndex (3, 6, 8), true, ((mkRat (283501) 1000000))⟩⟩,
    ⟨.relation (.quad (0, 2, 3, 9) [5] false), [48], ⟨areaIndex (0, 3, 9), true, ((mkRat (141571) 500000))⟩⟩,
    ⟨.support (.relation (.supportPent (1, 4, 8, 7, 9) false)) ⟨areaIndex (1, 4, 9), areaIndex (1, 7, 9), areaIndex (1, 4, 7), (mkRat (1023) 1000)⟩, [26, 61], ⟨areaIndex (1, 4, 7), true, ((mkRat (36737) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 7, 9, true⟩, [47, 70, 15, 68, 16, 93, 45], ⟨areaIndex (6, 7, 9), true, ((mkRat (1804) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [49, 85, 66, 5, 96, 33, 37], ⟨areaIndex (3, 5, 9), true, ((mkRat (123003) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [51, 35, 77, 8, 48, 49], ⟨areaIndex (0, 2, 6), false, ((mkRat (681341) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 7, 8, false⟩, [51, 35, 77, 8, 78, 39, 43], ⟨areaIndex (6, 7, 8), true, ((mkRat (98703) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [52, 74, 16, 96, 15, 95, 101], ⟨areaIndex (6, 8, 9), true, ((mkRat (11727) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [53, 40, 87, 96, 9, 39], ⟨areaIndex (3, 7, 9), true, ((mkRat (48287) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [54, 99, 14, 7, 6, 91], ⟨areaIndex (0, 4, 5), true, ((mkRat (258651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [54, 99, 14, 7, 51, 37], ⟨areaIndex (3, 4, 5), false, ((mkRat (122967) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [56, 42, 90, 77, 78, 43, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (49961) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 5, true⟩, [58, 103, 93, 75, 18, 32, 86], ⟨areaIndex (2, 5, 9), true, ((mkRat (109739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 0, 3, false⟩, [60, 42, 28, 24, 0, 6, 96], ⟨areaIndex (0, 3, 6), true, ((mkRat (23029) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 0, 5, false⟩, [60, 42, 28, 24, 65, 104, 14], ⟨areaIndex (0, 5, 6), true, ((mkRat (6923) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 3, 5, true⟩, [60, 42, 28, 24, 81, 94, 99], ⟨areaIndex (3, 5, 6), true, ((mkRat (171503) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 1, 3, false⟩, [61, 98, 28, 27, 21, 75], ⟨areaIndex (1, 3, 6), true, ((mkRat (159523) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 2, 5, true⟩, [61, 98, 28, 27, 18, 86, 107], ⟨areaIndex (2, 5, 6), true, ((mkRat (28621) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [105, 41, 110, 35, 0, 1, 65], ⟨areaIndex (0, 1, 6), true, ((mkRat (166103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [105, 41, 110, 35, 6, 104], ⟨areaIndex (0, 4, 6), true, ((mkRat (179267) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 3, false⟩, [92, 98, 103, 38, 111, 21], ⟨areaIndex (1, 3, 9), true, ((mkRat (4723) 31250))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [92, 98, 103, 38, 32, 112, 86], ⟨areaIndex (2, 5, 9), true, ((mkRat (28411) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [27, 113, 83], ⟨areaIndex (0, 1, 7), true, ((mkRat (419669) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [99, 7, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (309003) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [35, 111, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (345523) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [58, 111, 27], ⟨areaIndex (3, 6, 7), false, ((mkRat (261621) 500000))⟩⟩,
    ⟨.relation (.fan (1, 7, 9) 6), [27, 28, 98], ⟨areaIndex (1, 7, 9), true, ((mkRat (18841) 62500))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [40, 38, 102], ⟨areaIndex (3, 6, 8), true, ((mkRat (30327) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [22, 27, 111, 79, 58], ⟨areaIndex (1, 6, 8), true, ((mkRat (52621) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 9⟩), [21, 28, 115, 27, 61], ⟨areaIndex (1, 3, 6), true, ((mkRat (20291) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [37, 0, 119, 118, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (19571) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [39, 118, 40, 9, 53], ⟨areaIndex (3, 7, 9), true, ((mkRat (9913) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [39, 83, 9, 106, 120], ⟨areaIndex (0, 7, 8), true, ((mkRat (161069) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [39, 97, 43, 21, 63], ⟨areaIndex (1, 7, 8), true, ((mkRat (1407) 12500))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [106, 0, 127, 124, 15, 21, 59], ⟨areaIndex (0, 6, 7), true, ((mkRat (168247) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 5, 9, 18, 117, 32, 46], ⟨areaIndex (2, 5, 7), true, ((mkRat (188653) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [27, 113, 129], ⟨areaIndex (0, 1, 7), true, ((mkRat (8547) 20000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [58, 124, 27], ⟨areaIndex (3, 6, 7), false, ((mkRat (520437) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 7, 9, true⟩, [47, 123, 15, 113, 16, 121, 45], ⟨areaIndex (6, 7, 9), true, ((mkRat (58859) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [100, 112, 109, 5, 118, 33, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (64647) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [51, 35, 114, 108, 48, 49], ⟨areaIndex (0, 2, 6), false, ((mkRat (675887) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [52, 126, 16, 118, 15, 122, 106], ⟨areaIndex (6, 8, 9), true, ((mkRat (120237) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [56, 42, 90, 114, 127, 43, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (3149) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 1, 3, false⟩, [61, 133, 28, 27, 21, 125], ⟨areaIndex (1, 3, 6), true, ((mkRat (40843) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 2, 5, true⟩, [61, 133, 28, 27, 18, 130, 116], ⟨areaIndex (2, 5, 6), true, ((mkRat (115337) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [132, 133, 126, 38, 32, 139, 130], ⟨areaIndex (2, 5, 9), true, ((mkRat (114347) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [134, 7, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (157647) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [35, 138, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (87343) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [58, 138, 27], ⟨areaIndex (3, 6, 7), false, ((mkRat (519393) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 9) 6), [27, 28, 133], ⟨areaIndex (1, 7, 9), true, ((mkRat (151859) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [40, 38, 136], ⟨areaIndex (3, 6, 8), true, ((mkRat (306237) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [22, 27, 138, 128, 58], ⟨areaIndex (1, 6, 8), true, ((mkRat (53451) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [37, 0, 142, 141, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (19999) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [39, 141, 40, 9, 53], ⟨areaIndex (3, 7, 9), true, ((mkRat (99751) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [39, 129, 9, 137, 143], ⟨areaIndex (0, 7, 8), true, ((mkRat (164769) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [137, 0, 149, 138, 15, 21, 59], ⟨areaIndex (0, 6, 7), true, ((mkRat (169677) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 5, 9, 18, 131, 32, 46], ⟨areaIndex (2, 5, 7), true, ((mkRat (37891) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [27, 113, 150], ⟨areaIndex (0, 1, 7), true, ((mkRat (21439) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 7, 9, true⟩, [47, 146, 15, 113, 16, 144, 45], ⟨areaIndex (6, 7, 9), true, ((mkRat (58993) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [135, 139, 109, 5, 141, 33, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (130933) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [52, 148, 16, 141, 15, 145, 137], ⟨areaIndex (6, 8, 9), true, ((mkRat (120973) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [56, 42, 90, 114, 149, 43, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (10119) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 1, 3, false⟩, [61, 153, 28, 27, 21, 147], ⟨areaIndex (1, 3, 6), true, ((mkRat (164029) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 2, 5, true⟩, [61, 153, 28, 27, 18, 151, 140], ⟨areaIndex (2, 5, 6), true, ((mkRat (57813) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [143, 153, 148, 38, 32, 158, 151], ⟨areaIndex (2, 5, 9), true, ((mkRat (14327) 125000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [154, 7, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (316933) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [35, 157, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (350029) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [58, 157, 27], ⟨areaIndex (3, 6, 7), false, ((mkRat (32421) 62500))⟩⟩,
    ⟨.relation (.fan (1, 7, 9) 6), [27, 28, 153], ⟨areaIndex (1, 7, 9), true, ((mkRat (151993) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [40, 38, 155], ⟨areaIndex (3, 6, 8), true, ((mkRat (306973) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [22, 27, 157, 128, 58], ⟨areaIndex (1, 6, 8), true, ((mkRat (106997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [37, 0, 161, 160, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (80391) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [39, 160, 40, 9, 53], ⟨areaIndex (3, 7, 9), true, ((mkRat (99913) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [39, 150, 9, 156, 162], ⟨areaIndex (0, 7, 8), true, ((mkRat (82899) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [156, 0, 168, 157, 15, 21, 59], ⟨areaIndex (0, 6, 7), true, ((mkRat (85131) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 5, 9, 18, 152, 32, 46], ⟨areaIndex (2, 5, 7), true, ((mkRat (47401) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [27, 113, 169], ⟨areaIndex (0, 1, 7), true, ((mkRat (85873) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 7, 9, true⟩, [47, 165, 15, 113, 16, 163, 45], ⟨areaIndex (6, 7, 9), true, ((mkRat (59009) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [135, 158, 109, 5, 160, 33, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (32827) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [52, 167, 16, 160, 15, 164, 156], ⟨areaIndex (6, 8, 9), true, ((mkRat (121243) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [56, 42, 90, 114, 168, 43, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (25327) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 1, 3, false⟩, [61, 172, 28, 27, 21, 166], ⟨areaIndex (1, 3, 6), true, ((mkRat (164181) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 2, 5, true⟩, [61, 172, 28, 27, 18, 170, 159], ⟨areaIndex (2, 5, 6), true, ((mkRat (57853) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [162, 172, 167, 38, 32, 177, 170], ⟨areaIndex (2, 5, 9), true, ((mkRat (28673) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [173, 7, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (79327) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [35, 176, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (350181) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [58, 176, 27], ⟨areaIndex (3, 6, 7), false, ((mkRat (64823) 125000))⟩⟩,
    ⟨.relation (.fan (1, 7, 9) 6), [27, 28, 172], ⟨areaIndex (1, 7, 9), true, ((mkRat (152009) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [40, 38, 174], ⟨areaIndex (3, 6, 8), true, ((mkRat (307243) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [22, 27, 176, 128, 58], ⟨areaIndex (1, 6, 8), true, ((mkRat (107019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [37, 0, 180, 179, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (160963) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [39, 179, 40, 9, 53], ⟨areaIndex (3, 7, 9), true, ((mkRat (1999) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [39, 169, 9, 175, 181], ⟨areaIndex (0, 7, 8), true, ((mkRat (16611) 100000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [175, 0, 187, 176, 15, 21, 59], ⟨areaIndex (0, 6, 7), true, ((mkRat (21303) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 5, 9, 18, 171, 32, 46], ⟨areaIndex (2, 5, 7), true, ((mkRat (37933) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [27, 113, 188], ⟨areaIndex (0, 1, 7), true, ((mkRat (429527) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 7, 9, true⟩, [47, 184, 15, 113, 16, 182, 45], ⟨areaIndex (6, 7, 9), true, ((mkRat (59011) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [135, 177, 109, 5, 179, 33, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (131399) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [52, 186, 16, 179, 15, 183, 175], ⟨areaIndex (6, 8, 9), true, ((mkRat (4853) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [56, 42, 90, 114, 187, 43, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (101343) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 1, 3, false⟩, [61, 191, 28, 27, 21, 185], ⟨areaIndex (1, 3, 6), true, ((mkRat (20527) 125000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 2, 5, true⟩, [61, 191, 28, 27, 18, 189, 178], ⟨areaIndex (2, 5, 6), true, ((mkRat (115733) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [181, 191, 186, 38, 32, 196, 189], ⟨areaIndex (2, 5, 9), true, ((mkRat (28679) 250000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [192, 7, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (317399) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [35, 195, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (43777) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [58, 195, 27], ⟨areaIndex (3, 6, 7), false, ((mkRat (518549) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 9) 6), [27, 28, 191], ⟨areaIndex (1, 7, 9), true, ((mkRat (152011) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [40, 38, 193], ⟨areaIndex (3, 6, 8), true, ((mkRat (12293) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [37, 0, 199, 198, 51], ⟨areaIndex (1, 3, 9), true, ((mkRat (161007) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [39, 198, 40, 9, 53], ⟨areaIndex (3, 7, 9), true, ((mkRat (99959) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [39, 188, 9, 194, 200], ⟨areaIndex (0, 7, 8), true, ((mkRat (166197) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [194, 0, 205, 195, 15, 21, 59], ⟨areaIndex (0, 6, 7), true, ((mkRat (17047) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 5, 9, 18, 190, 32, 46], ⟨areaIndex (2, 5, 7), true, ((mkRat (94841) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [27, 113, 206], ⟨areaIndex (0, 1, 7), true, ((mkRat (429573) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [135, 196, 109, 5, 198, 33, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (4107) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [52, 204, 16, 198, 15, 202, 194], ⟨areaIndex (6, 8, 9), true, ((mkRat (2427) 20000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [56, 42, 90, 114, 205, 43, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (101353) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 1, 3, false⟩, [61, 191, 28, 27, 21, 203], ⟨areaIndex (1, 3, 6), true, ((mkRat (2566) 15625))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 2, 5, true⟩, [61, 191, 28, 27, 18, 207, 197], ⟨areaIndex (2, 5, 6), true, ((mkRat (115741) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [200, 191, 204, 38, 32, 213, 207], ⟨areaIndex (2, 5, 9), true, ((mkRat (114723) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [209, 7, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (19839) 62500))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [58, 212, 27], ⟨areaIndex (3, 6, 7), false, ((mkRat (518541) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [40, 38, 210], ⟨areaIndex (3, 6, 8), true, ((mkRat (6147) 20000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [39, 215, 40, 9, 53], ⟨areaIndex (3, 7, 9), true, ((mkRat (49981) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [39, 206, 9, 211, 216], ⟨areaIndex (0, 7, 8), true, ((mkRat (166221) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [211, 0, 219, 212, 15, 21, 59], ⟨areaIndex (0, 6, 7), true, ((mkRat (85241) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 5, 9, 18, 208, 32, 46], ⟨areaIndex (2, 5, 7), true, ((mkRat (189687) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [27, 113, 220], ⟨areaIndex (0, 1, 7), true, ((mkRat (85917) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [135, 213, 109, 5, 215, 33, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (131431) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [52, 218, 16, 215, 15, 217, 211], ⟨areaIndex (6, 8, 9), true, ((mkRat (121357) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [56, 42, 90, 114, 219, 43, 45], ⟨areaIndex (6, 7, 8), true, ((mkRat (25339) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 2, 5, true⟩, [61, 191, 28, 27, 18, 221, 214], ⟨areaIndex (2, 5, 6), true, ((mkRat (115743) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [216, 191, 218, 38, 32, 226, 221], ⟨areaIndex (2, 5, 9), true, ((mkRat (4589) 40000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [227, 5, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (12029) 40000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [223, 7, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (317431) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [40, 38, 224], ⟨areaIndex (3, 6, 8), true, ((mkRat (307357) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 5, 9, 18, 222, 32, 46], ⟨areaIndex (2, 5, 7), true, ((mkRat (23711) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [135, 226, 109, 5, 229, 33, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (16429) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 9, 6, 8, true⟩, [52, 218, 16, 229, 15, 230, 225], ⟨areaIndex (6, 8, 9), true, ((mkRat (121359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 2, 5, true⟩, [61, 191, 28, 27, 18, 231, 227], ⟨areaIndex (2, 5, 6), true, ((mkRat (3617) 31250))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [232, 7, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (39679) 125000))⟩⟩,
    ⟨.relation (.fan (3, 6, 8) 9), [40, 38, 233], ⟨areaIndex (3, 6, 8), true, ((mkRat (307359) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [135, 234, 109, 5, 235, 33, 38], ⟨areaIndex (3, 5, 9), true, ((mkRat (131433) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 3, true⟩, [54, 237, 14, 7, 54], ⟨areaIndex (0, 3, 5), false, ((mkRat (18139) 62500))⟩⟩]⟩,
   ⟨[⟨.endpoint 21 (1, 3, 7) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 97 (1, 4, 7) false, [((mkRat (-36737) 250000), []), (1, [0, 3]), (-1, [0, 8]), (-1, [3, 9]), (1, [8])]⟩,
    ⟨.endpoint 37 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 228 (0, 2, 9) true, [((mkRat (-12029) 40000), []), (1, [1, 13])]⟩,
    ⟨.endpoint 40 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    ⟨.endpoint 41 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    ⟨.endpoint 7 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    ⟨.endpoint 238 (0, 3, 5) true, [((mkRat (18139) 62500), []), (1, [2, 4]), (-1, [5])]⟩,
    ⟨.endpoint 14 (0, 5, 9) true, [((mkRat (-93) 1000), []), (1, [4, 13]), (-1, [5, 12])]⟩,
    ⟨.endpoint 27 (1, 6, 7) true, [((mkRat (-93) 1000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    ⟨.endpoint 28 (1, 6, 9) false, [((mkRat (-93) 1000), []), (1, [0, 6]), (-1, [0, 12]), (-1, [6, 13]), (1, [7, 12])]⟩,
    ⟨.endpoint 201 (1, 7, 9) false, [((mkRat (-152011) 500000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    ⟨.endpoint 236 (3, 6, 8) false, [((mkRat (-307359) 1000000), []), (1, [2, 6]), (-1, [2, 10]), (-1, [6, 11]), (-1, [7]), (1, [7, 10]), (1, [11])]⟩,
    ⟨.order, [(1, [0]), (-1, [1])]⟩,
    ⟨.relation (.quad (0, 2, 3, 9) [5] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 12]), (1, [13])]⟩,
    ⟨.relation (.quad (2, 3, 4, 5) [6] false), [((mkRat (551) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 3]), (1, [3, 5]), (-1, [4])]⟩,
    ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 1 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 39 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 43 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    ⟨.topCost, [((mkRat (114499) 250000), []), (-1, [2]), (1, [2, 3]), (-1, [3])]⟩,
    ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩],
    [⟨0, 8, true, ((mkRat (32077) 40000))⟩,
    ⟨1, 0, false, ((mkRat (888739) 1000000))⟩,
    ⟨2, 12, true, ((mkRat (628001) 1000000))⟩,
    ⟨3, 1, true, ((mkRat (518319) 1000000))⟩,
    ⟨4, 12, false, ((mkRat (85659) 100000))⟩,
    ⟨5, 6, true, ((mkRat (63661) 250000))⟩,
    ⟨6, 5, true, ((mkRat (123653) 1000000))⟩,
    ⟨7, 5, false, ((mkRat (200989) 500000))⟩,
    ⟨8, 4, true, ((mkRat (147067) 500000))⟩,
    ⟨9, 7, false, ((mkRat (158709) 200000))⟩,
    ⟨10, 7, true, ((mkRat (67989) 125000))⟩,
    ⟨11, 13, false, ((mkRat (289653) 500000))⟩,
    ⟨12, 6, false, ((mkRat (119599) 200000))⟩,
    ⟨13, 0, true, ((mkRat (518319) 1000000))⟩,
    ⟨13, 1, false, ((mkRat (888739) 1000000))⟩,
    ⟨14, 13, true, ((mkRat (40047) 100000))⟩,
    ⟨15, 4, false, ((mkRat (3) 5))⟩,
    ⟨16, 2, true, ((mkRat (52321) 500000))⟩,
    ⟨17, 3, true, ((mkRat (52321) 500000))⟩,
    ⟨18, 10, false, ((mkRat (35203) 40000))⟩,
    ⟨0, 8, true, ((mkRat (401517) 500000))⟩,
    ⟨0, 9, true, ((mkRat (399321) 500000))⟩,
    ⟨19, 9, false, ((mkRat (220017) 250000))⟩,
    ⟨19, 10, true, ((mkRat (113301) 200000))⟩,
    ⟨1, 0, false, ((mkRat (888553) 1000000))⟩,
    ⟨2, 12, true, ((mkRat (125841) 200000))⟩,
    ⟨3, 1, true, ((mkRat (64889) 125000))⟩,
    ⟨4, 12, false, ((mkRat (214127) 250000))⟩,
    ⟨5, 6, true, ((mkRat (51081) 200000))⟩,
    ⟨6, 5, true, ((mkRat (61889) 500000))⟩,
    ⟨7, 5, false, ((mkRat (200949) 500000))⟩,
    ⟨8, 4, true, ((mkRat (4609) 15625))⟩,
    ⟨9, 7, false, ((mkRat (396693) 500000))⟩,
    ⟨10, 7, true, ((mkRat (544619) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (579193) 1000000))⟩,
    ⟨12, 6, false, ((mkRat (597789) 1000000))⟩,
    ⟨13, 0, true, ((mkRat (64889) 125000))⟩,
    ⟨13, 1, false, ((mkRat (888553) 1000000))⟩,
    ⟨20, 3, false, ((mkRat (98663) 250000))⟩,
    ⟨14, 13, true, ((mkRat (400729) 1000000))⟩,
    ⟨15, 4, false, ((mkRat (599873) 1000000))⟩,
    ⟨21, 11, true, ((mkRat (459287) 500000))⟩,
    ⟨16, 2, true, ((mkRat (13083) 125000))⟩,
    ⟨17, 3, true, ((mkRat (13083) 125000))⟩,
    ⟨18, 10, false, ((mkRat (880063) 1000000))⟩,
    ⟨0, 2, false, ((mkRat (46517) 250000))⟩,
    ⟨0, 8, true, ((mkRat (12556) 15625))⟩,
    ⟨0, 9, true, ((mkRat (99833) 125000))⟩,
    ⟨19, 10, true, ((mkRat (283289) 500000))⟩,
    ⟨1, 0, false, ((mkRat (88851) 100000))⟩,
    ⟨2, 12, true, ((mkRat (314671) 500000))⟩,
    ⟨3, 1, true, ((mkRat (519213) 1000000))⟩,
    ⟨4, 12, false, ((mkRat (856469) 1000000))⟩,
    ⟨5, 6, true, ((mkRat (255677) 1000000))⟩,
    ⟨6, 5, true, ((mkRat (123873) 1000000))⟩,
    ⟨7, 5, false, ((mkRat (200921) 500000))⟩,
    ⟨8, 4, true, ((mkRat (147583) 500000))⟩,
    ⟨9, 7, false, ((mkRat (99169) 125000))⟩,
    ⟨10, 7, true, ((mkRat (545069) 1000000))⟩,
    ⟨11, 13, false, ((mkRat (72397) 125000))⟩,
    ⟨12, 6, false, ((mkRat (149429) 250000))⟩,
    ⟨13, 0, true, ((mkRat (519213) 1000000))⟩,
    ⟨13, 1, false, ((mkRat (88851) 100000))⟩,
    ⟨20, 3, false, ((mkRat (394637) 1000000))⟩,
    ⟨14, 13, true, ((mkRat (400777) 1000000))⟩,
    ⟨15, 4, false, ((mkRat (74969) 125000))⟩,
    ⟨21, 11, true, ((mkRat (459301) 500000))⟩],
    [((mkRat (519213) 1000000), (mkRat (88851) 100000)), ((mkRat (519213) 1000000), (mkRat (88851) 100000)), ((mkRat (13083) 125000), (mkRat (46517) 250000)), ((mkRat (13083) 125000), (mkRat (394637) 1000000)), ((mkRat (147583) 500000), (mkRat (74969) 125000)), ((mkRat (123873) 1000000), (mkRat (200921) 500000)), ((mkRat (255677) 1000000), (mkRat (149429) 250000)), ((mkRat (545069) 1000000), (mkRat (99169) 125000)), ((mkRat (12556) 15625), 1), ((mkRat (99833) 125000), (mkRat (220017) 250000)), ((mkRat (283289) 500000), (mkRat (880063) 1000000)), ((mkRat (459301) 500000), 1), ((mkRat (314671) 500000), (mkRat (856469) 1000000)), ((mkRat (400777) 1000000), (mkRat (72397) 125000))]⟩⟩

def bittt_node_rpmpmmpppmmmmppmEnd : WeightedLeaf :=
  ⟨[.box (0, 3, 6) true ((mkRat (-27115823707) 62500000000)),
    .box (0, 3, 9) true ((mkRat (-60353881527) 250000000000)),
    .box (0, 4, 5) false ((mkRat (-68292139323) 500000000000)),
    .box (0, 4, 6) false ((mkRat (7176131653) 125000000000)),
    .box (0, 4, 9) false ((mkRat (-50097215111) 125000000000)),
    .box (0, 5, 8) true ((mkRat (41253099057) 500000000000)),
    .box (0, 8, 9) false ((mkRat (-17100862949) 250000000000)),
    .box (1, 2, 9) true ((mkRat (-12582101259) 100000000000)),
    .box (1, 3, 9) true ((mkRat (11414186709) 250000000000)),
    .box (1, 5, 6) true ((mkRat (20387403099) 250000000000)),
    .box (1, 5, 7) true ((mkRat (-17680189153) 100000000000)),
    .box (1, 5, 8) true ((mkRat (-46096470003) 250000000000)),
    .box (1, 5, 9) true ((mkRat (-283427201) 100000000000)),
    .box (1, 7, 9) false ((mkRat (-57953625621) 500000000000)),
    .box (1, 8, 9) false ((mkRat (-48549999629) 250000000000)),
    .box (2, 4, 9) false ((mkRat (61235060679) 1000000000000)),
    .box (2, 5, 7) false ((mkRat (35653907769) 1000000000000)),
    .box (2, 5, 8) false ((mkRat (14934351071) 200000000000)),
    .box (2, 5, 9) false ((mkRat (33004246247) 1000000000000)),
    .box (2, 6, 7) false ((mkRat (-17182767679) 200000000000)),
    .box (2, 6, 8) false ((mkRat (10537161363) 200000000000)),
    .box (2, 6, 9) false ((mkRat (44533952099) 500000000000)),
    .box (3, 4, 5) true ((mkRat (-1153528519) 12500000000)),
    .box (3, 5, 8) false ((mkRat (-49243393377) 250000000000)),
    .box (3, 5, 9) false ((mkRat (-297924427) 50000000000)),
    .box (3, 6, 8) false ((mkRat (-3617713007) 125000000000)),
    .box (4, 5, 7) true ((mkRat (-101658942993) 500000000000)),
    .box (4, 5, 9) true ((mkRat (-34344453) 2000000000)),
    .box (4, 6, 7) true ((mkRat (-1363155191) 31250000000)),
    .box (5, 6, 7) false ((mkRat (35934045707) 500000000000)),
    .box (6, 7, 9) false ((mkRat (2850252459) 500000000000)),
    .box (6, 8, 9) false ((mkRat (165256877) 20000000000)),
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 5, 6), [], 2, ((2, 5, 6), false)⟩ 0 2 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .capacity ⟨(4, 5, 8), [6], 9, ((5, 8, 9), false)⟩ true ((mkRat (679347999673) 1000000000000))], ⟨[(.floor (0, 1, 3) false, ((mkRat (519213) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.floor (0, 1, 7) false, ((mkRat (1629809607) 3906250000))),
    (.floor (0, 1, 9) false, ((mkRat (163381273923) 500000000000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.cost (0, 2, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (231642670671) 250000000000))),
    (.cost (0, 3, 5) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 6) true, ((mkRat (27115823707) 62500000000))),
    (.cost (0, 3, 7) true [5, 9], ((mkRat (347) 500))),
    (.floor (0, 3, 8) true, ((mkRat (188712609429) 250000000000))),
    (.cost (0, 3, 9) true [5], ((mkRat (279) 1000))),
    (.floor (0, 4, 7) false, ((mkRat (114069151171) 250000000000))),
    (.floor (0, 4, 9) false, ((mkRat (50097215111) 125000000000))),
    (.cost (0, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) false [], ((mkRat (93) 1000))),
    (.floor (1, 2, 3) true, ((mkRat (15088206801) 100000000000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 7) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (1, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 6) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [6], ((mkRat (279) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (1, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 5) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 5) true [6], ((mkRat (279) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 3) false .box, ((mkRat (88851) 100000))),
    (.cap (0, 1, 8) false .box, ((mkRat (78194477613) 100000000000))),
    (.cap (0, 2, 3) true .box, ((mkRat (4133081967) 25000000000))),
    (.cap (0, 2, 4) true .box, ((mkRat (88851) 100000))),
    (.cap (0, 2, 7) true .box, ((mkRat (19548730467) 25000000000))),
    (.cap (0, 3, 4) true .box, ((mkRat (15453835111) 15625000000))),
    (.cap (0, 3, 8) true .box, ((mkRat (58793730013) 62500000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (32081659307) 62500000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (48994902517) 62500000000))),
    (.cap (0, 4, 9) false .box, ((mkRat (101815259509) 125000000000))),
    (.cap (1, 3, 4) true .box, ((mkRat (644383373713) 1000000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (193851) 250000))),
    (.cap (1, 3, 8) true .box, ((mkRat (845616236587) 1000000000000))),
    (.cap (1, 4, 9) false .box, ((mkRat (91703677767) 200000000000))),
    (.cap (1, 7, 9) false .box, ((mkRat (120605023709) 250000000000))),
    (.cap (2, 3, 7) true .box, ((mkRat (98340461793) 250000000000))),
    (.cap (3, 4, 5) true .box, ((mkRat (39335773113) 62500000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (21695222367) 31250000000))),
    (.cap (3, 6, 7) false .box, ((mkRat (144287757873) 250000000000)))], #[⟨.relation (.fan (0, 3, 9) 5), [52, 7, 14], ⟨areaIndex (3, 5, 9), false, ((mkRat (327307) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 4, 9) 6), [58, 41, 28], ⟨areaIndex (1, 4, 6), false, ((mkRat (272519) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 5, 9⟩), [7, 3, 0, 14, 52], ⟨areaIndex (0, 1, 5), true, ((mkRat (19159) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 5, 9⟩), [6, 14, 7, 13, 52], ⟨areaIndex (0, 4, 5), true, ((mkRat (120243) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 5, 7, 9⟩), [9, 14, 7, 16, 52], ⟨areaIndex (0, 5, 7), true, ((mkRat (142587) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 6, 7, 9⟩), [27, 3, 28, 2, 59], ⟨areaIndex (0, 1, 6), true, ((mkRat (5737) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 4, 7, 8⟩), [19, 29, 21, 25, 57], ⟨areaIndex (1, 4, 7), true, ((mkRat (107009) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [22, 27, 20, 29, 56], ⟨areaIndex (1, 6, 8), true, ((mkRat (9439) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 9⟩), [21, 28, 23, 27, 59], ⟨areaIndex (1, 3, 6), true, ((mkRat (37929) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 7, 8⟩), [35, 9, 38, 6, 51], ⟨areaIndex (3, 4, 7), true, ((mkRat (59487) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 8, 9⟩), [36, 10, 39, 6, 52], ⟨areaIndex (3, 4, 8), true, ((mkRat (76159) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [38, 11, 39, 9, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (96193) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 1, 6, 7, 9⟩), [75, 72, 37, 21, 63], ⟨areaIndex (1, 3, 9), true, ((mkRat (68557) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 9⟩), [36, 1, 26, 6, 54], ⟨areaIndex (1, 3, 4), true, ((mkRat (163999) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 5, 6⟩), [34, 67, 40, 6, 61], ⟨areaIndex (0, 4, 6), true, ((mkRat (172451) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 4, 8⟩), [38, 12, 42, 9, 62], ⟨areaIndex (0, 7, 8), true, ((mkRat (19261) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [38, 70, 42, 21, 62], ⟨areaIndex (1, 7, 8), true, ((mkRat (107301) 1000000))⟩⟩,
    ⟨.relation (.six 0 5 1 3 7 8), [38, 66, 80, 7, 22, 68, 56], ⟨areaIndex (0, 5, 8), true, ((mkRat (15887) 100000))⟩⟩,
    ⟨.relation (.six 0 7 1 2 3 5), [17, 68, 31, 2, 18, 9, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (6387) 40000))⟩⟩,
    ⟨.relation (.six 0 8 3 4 5 6), [33, 15, 40, 10, 34, 81, 53], ⟨areaIndex (3, 5, 6), true, ((mkRat (70749) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [43, 0, 79, 72, 15, 21, 57], ⟨areaIndex (0, 6, 7), true, ((mkRat (161073) 1000000))⟩⟩,
    ⟨.relation (.six 1 6 0 3 4 9), [6, 28, 36, 69, 11, 24, 54], ⟨areaIndex (1, 3, 6), true, ((mkRat (19253) 125000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [77, 5, 6, 18, 1, 31, 45], ⟨areaIndex (2, 4, 5), true, ((mkRat (141049) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 5, 9, 18, 2, 31, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (23619) 125000))⟩⟩,
    ⟨.relation (.six 3 4 0 7 8 9), [79, 36, 44, 6, 16, 74, 62], ⟨areaIndex (0, 8, 9), true, ((mkRat (185571) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 1 6 7 9), [27, 36, 30, 34, 28, 73, 55], ⟨areaIndex (6, 7, 9), true, ((mkRat (19323) 200000))⟩⟩,
    ⟨.relation (.six 4 8 1 3 7 9), [75, 25, 30, 74, 76, 42, 56], ⟨areaIndex (4, 8, 9), true, ((mkRat (68797) 500000))⟩⟩,
    ⟨.relation (.six 6 9 0 1 3 4), [0, 41, 6, 28, 1, 37, 55], ⟨areaIndex (0, 6, 9), true, ((mkRat (222083) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [36, 6, 52], ⟨areaIndex (0, 4, 9), true, ((mkRat (63283) 125000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [56, 85, 27], ⟨areaIndex (3, 6, 7), false, ((mkRat (26419) 50000))⟩⟩,
    ⟨.relation (.affine (1, 6, 7, 9)), [27, 28, 89], ⟨areaIndex (1, 7, 9), true, ((mkRat (56523) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 5, 6)), [34, 83, 40], ⟨areaIndex (3, 4, 5), true, ((mkRat (163749) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [36, 39, 90], ⟨areaIndex (3, 4, 8), true, ((mkRat (161797) 500000))⟩⟩,
    ⟨.relation (.quad (0, 2, 3, 9) [5] false), [47], ⟨areaIndex (0, 3, 9), true, ((mkRat (70919) 250000))⟩⟩,
    ⟨.support (.relation (.supportPent (1, 4, 8, 7, 9) false)) ⟨areaIndex (1, 4, 9), areaIndex (1, 7, 9), areaIndex (1, 4, 7), (mkRat (1023) 1000)⟩, [26, 59], ⟨areaIndex (1, 4, 7), true, ((mkRat (14743) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 7, 9, true⟩, [46, 71, 15, 69, 16, 94, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (115551) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 4), 5, 3, 9, false⟩, [48, 86, 67, 5, 97, 32, 36], ⟨areaIndex (3, 5, 9), true, ((mkRat (123269) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [50, 34, 78, 8, 47, 48], ⟨areaIndex (0, 2, 6), false, ((mkRat (169717) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 8), 9, 3, 7, false⟩, [51, 39, 88, 97, 9, 38], ⟨areaIndex (3, 7, 9), true, ((mkRat (19331) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 0, 4, true⟩, [52, 100, 14, 7, 6, 92], ⟨areaIndex (0, 4, 5), true, ((mkRat (129799) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 5, 3, 4, true⟩, [52, 100, 14, 7, 50, 36], ⟨areaIndex (3, 4, 5), false, ((mkRat (613809) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [54, 41, 91, 78, 79, 42, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (49987) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 2, 5, true⟩, [56, 102, 94, 76, 18, 31, 87], ⟨areaIndex (2, 5, 9), true, ((mkRat (109967) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [56, 102, 94, 76, 25, 96, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (35409) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 0, 3, false⟩, [58, 41, 28, 24, 0, 6, 97], ⟨areaIndex (0, 3, 6), true, ((mkRat (92369) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 0, 5, false⟩, [58, 41, 28, 24, 66, 103, 14], ⟨areaIndex (0, 5, 6), true, ((mkRat (27803) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 4), 6, 3, 5, true⟩, [58, 41, 28, 24, 82, 95, 100], ⟨areaIndex (3, 5, 6), true, ((mkRat (43019) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 1, 3, false⟩, [59, 99, 28, 27, 21, 76], ⟨areaIndex (1, 3, 6), true, ((mkRat (8011) 50000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 2, 5, true⟩, [59, 99, 28, 27, 18, 87, 106], ⟨areaIndex (2, 5, 6), true, ((mkRat (7173) 62500))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 1, true⟩, [104, 40, 110, 34, 0, 1, 66], ⟨areaIndex (0, 1, 6), true, ((mkRat (41677) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 4, 5), 6, 0, 4, true⟩, [104, 40, 110, 34, 6, 103], ⟨areaIndex (0, 4, 6), true, ((mkRat (179719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 1, 3, false⟩, [93, 99, 102, 37, 111, 21], ⟨areaIndex (1, 3, 9), true, ((mkRat (151459) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [93, 99, 102, 37, 31, 112, 87], ⟨areaIndex (2, 5, 9), true, ((mkRat (11387) 100000))⟩⟩,
    ⟨.support (.pentagon ⟨(7, 1, 0, 2, 3), true, ((mkRat (129) 200), (mkRat (66) 125), (mkRat (38) 125)), ⟨.seed (.floor (0, 1, 7) false), ((mkRat (1629809607) 3906250000))⟩, ⟨.seed (.cost (0, 1, 2) false [5]), ((mkRat (279) 1000))⟩, ⟨.seed (.cost (0, 2, 3) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cost (1, 3, 7) true [6, 9]), ((mkRat (347) 500))⟩, ⟨.seed (.cap (1, 2, 7) true .box), ((mkRat (442063401927) 500000000000))⟩, ⟨.seed (.cost (2, 3, 7) true []), ((mkRat (93) 1000))⟩, ⟨.seed (.cap (1, 2, 3) true .box), ((mkRat (261896490927) 500000000000))⟩⟩) ⟨areaIndex (1, 3, 7), areaIndex (2, 3, 7), areaIndex (1, 2, 7), (mkRat (2181529) 1000000)⟩, [21, 60], ⟨areaIndex (1, 2, 7), true, ((mkRat (568861) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 7) 6), [27, 113, 84], ⟨areaIndex (0, 1, 7), true, ((mkRat (420781) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [100, 7, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (309269) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [34, 111, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (17311) 50000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [56, 111, 27], ⟨areaIndex (3, 6, 7), false, ((mkRat (65273) 125000))⟩⟩,
    ⟨.relation (.fan (1, 7, 9) 6), [27, 28, 99], ⟨areaIndex (1, 7, 9), true, ((mkRat (301551) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 39, 107], ⟨areaIndex (3, 4, 8), true, ((mkRat (72609) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [22, 27, 111, 80, 56], ⟨areaIndex (1, 6, 8), true, ((mkRat (105407) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 9⟩), [21, 28, 115, 27, 59], ⟨areaIndex (1, 3, 6), true, ((mkRat (32597) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [36, 0, 120, 119, 50], ⟨areaIndex (1, 3, 9), true, ((mkRat (78541) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [38, 119, 39, 9, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (19837) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [38, 84, 9, 105, 121], ⟨areaIndex (0, 7, 8), true, ((mkRat (32311) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 1, 3, 4, 8⟩), [38, 98, 42, 21, 62], ⟨areaIndex (1, 7, 8), true, ((mkRat (28179) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [105, 0, 128, 125, 15, 21, 57], ⟨areaIndex (0, 6, 7), true, ((mkRat (10553) 62500))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 5, 9, 18, 118, 31, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (47331) 250000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [27, 113, 130], ⟨areaIndex (0, 1, 7), true, ((mkRat (107139) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 6, 7)), [56, 125, 27], ⟨areaIndex (3, 6, 7), false, ((mkRat (519419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 7, 9, true⟩, [46, 124, 15, 113, 16, 122, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (117803) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [101, 112, 109, 5, 119, 32, 37], ⟨areaIndex (3, 5, 9), true, ((mkRat (129561) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 6, 0, 2, true⟩, [50, 34, 114, 108, 47, 48], ⟨areaIndex (0, 2, 6), false, ((mkRat (336777) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [54, 41, 91, 114, 128, 42, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (100827) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [56, 127, 122, 126, 25, 123, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (198019) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 1, 3, false⟩, [59, 134, 28, 27, 21, 126], ⟨areaIndex (1, 3, 6), true, ((mkRat (164069) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 2, 5, true⟩, [59, 134, 28, 27, 18, 131, 116], ⟨areaIndex (2, 5, 6), true, ((mkRat (14449) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [133, 134, 127, 37, 31, 140, 131], ⟨areaIndex (2, 5, 9), true, ((mkRat (358) 3125))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [135, 7, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (315561) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [34, 139, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (350069) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [56, 139, 27], ⟨areaIndex (3, 6, 7), false, ((mkRat (103667) 200000))⟩⟩,
    ⟨.relation (.fan (1, 7, 9) 6), [27, 28, 134], ⟨areaIndex (1, 7, 9), true, ((mkRat (303803) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 39, 138], ⟨areaIndex (3, 4, 8), true, ((mkRat (384019) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [22, 27, 139, 129, 56], ⟨areaIndex (1, 6, 8), true, ((mkRat (53543) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [36, 0, 143, 142, 50], ⟨areaIndex (1, 3, 9), true, ((mkRat (160513) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [38, 142, 39, 9, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (99807) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [38, 130, 9, 137, 144], ⟨areaIndex (0, 7, 8), true, ((mkRat (41323) 250000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [137, 0, 150, 139, 15, 21, 57], ⟨areaIndex (0, 6, 7), true, ((mkRat (2661) 15625))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 5, 9, 18, 132, 31, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (95069) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [27, 113, 151], ⟨areaIndex (0, 1, 7), true, ((mkRat (107503) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 7, 9, true⟩, [46, 147, 15, 113, 16, 145, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (118071) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [136, 140, 109, 5, 142, 32, 37], ⟨areaIndex (3, 5, 9), true, ((mkRat (65597) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [54, 41, 91, 114, 150, 42, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (50627) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [56, 149, 145, 148, 25, 146, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (207021) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 1, 3, false⟩, [59, 154, 28, 27, 21, 148], ⟨areaIndex (1, 3, 6), true, ((mkRat (164731) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 2, 5, true⟩, [59, 154, 28, 27, 18, 152, 141], ⟨areaIndex (2, 5, 6), true, ((mkRat (57941) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [144, 154, 149, 37, 31, 159, 152], ⟨areaIndex (2, 5, 9), true, ((mkRat (57417) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [155, 7, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (158597) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [34, 158, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (350731) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [56, 158, 27], ⟨areaIndex (3, 6, 7), false, ((mkRat (517673) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 9) 6), [27, 28, 154], ⟨areaIndex (1, 7, 9), true, ((mkRat (304071) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 39, 157], ⟨areaIndex (3, 4, 8), true, ((mkRat (393021) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [22, 27, 158, 129, 56], ⟨areaIndex (1, 6, 8), true, ((mkRat (53591) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [36, 0, 162, 161, 50], ⟨areaIndex (1, 3, 9), true, ((mkRat (161303) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [38, 161, 39, 9, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (99969) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [38, 151, 9, 156, 163], ⟨areaIndex (0, 7, 8), true, ((mkRat (166337) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [156, 0, 169, 158, 15, 21, 57], ⟨areaIndex (0, 6, 7), true, ((mkRat (170899) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 5, 9, 18, 153, 31, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (19029) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [27, 113, 170], ⟨areaIndex (0, 1, 7), true, ((mkRat (430607) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 7, 9, true⟩, [46, 166, 15, 113, 16, 164, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (118103) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [136, 159, 109, 5, 161, 32, 37], ⟨areaIndex (3, 5, 9), true, ((mkRat (131571) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [54, 41, 91, 114, 169, 42, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (101373) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [56, 168, 164, 167, 25, 165, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (210651) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 1, 3, false⟩, [59, 173, 28, 27, 21, 167], ⟨areaIndex (1, 3, 6), true, ((mkRat (164883) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 2, 5, true⟩, [59, 173, 28, 27, 18, 171, 160], ⟨areaIndex (2, 5, 6), true, ((mkRat (28991) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [163, 173, 168, 37, 31, 178, 171], ⟨areaIndex (2, 5, 9), true, ((mkRat (3591) 31250))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [174, 7, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (317571) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [34, 177, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (350883) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [56, 177, 27], ⟨areaIndex (3, 6, 7), false, ((mkRat (517521) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 7, 9) 6), [27, 28, 173], ⟨areaIndex (1, 7, 9), true, ((mkRat (304103) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 39, 176], ⟨areaIndex (3, 4, 8), true, ((mkRat (396651) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [22, 27, 177, 129, 56], ⟨areaIndex (1, 6, 8), true, ((mkRat (26801) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [36, 0, 181, 180, 50], ⟨areaIndex (1, 3, 9), true, ((mkRat (80743) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [38, 180, 39, 9, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (50003) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [38, 170, 9, 175, 182], ⟨areaIndex (0, 7, 8), true, ((mkRat (166653) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [175, 0, 188, 177, 15, 21, 57], ⟨areaIndex (0, 6, 7), true, ((mkRat (171063) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 5, 9, 18, 172, 31, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (11897) 62500))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [27, 113, 189], ⟨areaIndex (0, 1, 7), true, ((mkRat (430771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 1), 6, 7, 9, true⟩, [46, 185, 15, 113, 16, 183, 44], ⟨areaIndex (6, 7, 9), true, ((mkRat (118107) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [136, 178, 109, 5, 180, 32, 37], ⟨areaIndex (3, 5, 9), true, ((mkRat (131663) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [54, 41, 91, 114, 188, 42, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (101409) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [56, 187, 183, 186, 25, 184, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (212087) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 1, 3, false⟩, [59, 192, 28, 27, 21, 186], ⟨areaIndex (1, 3, 6), true, ((mkRat (82459) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 2, 5, true⟩, [59, 192, 28, 27, 18, 190, 179], ⟨areaIndex (2, 5, 6), true, ((mkRat (115991) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [182, 192, 187, 37, 31, 197, 190], ⟨areaIndex (2, 5, 9), true, ((mkRat (114937) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [193, 7, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (317663) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [34, 196, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (175459) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [56, 196, 27], ⟨areaIndex (3, 6, 7), false, ((mkRat (258743) 500000))⟩⟩,
    ⟨.relation (.fan (1, 7, 9) 6), [27, 28, 192], ⟨areaIndex (1, 7, 9), true, ((mkRat (304107) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 39, 195], ⟨areaIndex (3, 4, 8), true, ((mkRat (398087) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [36, 0, 200, 199, 50], ⟨areaIndex (1, 3, 9), true, ((mkRat (161529) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [38, 199, 39, 9, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (20003) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [38, 189, 9, 194, 201], ⟨areaIndex (0, 7, 8), true, ((mkRat (83371) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [194, 0, 206, 196, 15, 21, 57], ⟨areaIndex (0, 6, 7), true, ((mkRat (17111) 100000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 5, 9, 18, 191, 31, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (19037) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [27, 113, 207], ⟨areaIndex (0, 1, 7), true, ((mkRat (215409) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [136, 197, 109, 5, 199, 32, 37], ⟨areaIndex (3, 5, 9), true, ((mkRat (16461) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [54, 41, 91, 114, 206, 42, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (101419) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [56, 205, 202, 204, 25, 203, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (53163) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 1, 3, false⟩, [59, 192, 28, 27, 21, 204], ⟨areaIndex (1, 3, 6), true, ((mkRat (164927) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 2, 5, true⟩, [59, 192, 28, 27, 18, 208, 198], ⟨areaIndex (2, 5, 6), true, ((mkRat (115999) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [201, 192, 205, 37, 31, 214, 208], ⟨areaIndex (2, 5, 9), true, ((mkRat (114943) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [210, 7, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (39711) 125000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [34, 213, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (350927) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [56, 213, 27], ⟨areaIndex (3, 6, 7), false, ((mkRat (517477) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 39, 212], ⟨areaIndex (3, 4, 8), true, ((mkRat (99663) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 3, 6, 7, 8⟩), [22, 27, 213, 129, 56], ⟨areaIndex (1, 6, 8), true, ((mkRat (107211) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [36, 0, 217, 216, 50], ⟨areaIndex (1, 3, 9), true, ((mkRat (161541) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [38, 216, 39, 9, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (50009) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [38, 207, 9, 211, 218], ⟨areaIndex (0, 7, 8), true, ((mkRat (83383) 500000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [211, 0, 223, 213, 15, 21, 57], ⟨areaIndex (0, 6, 7), true, ((mkRat (85561) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 5, 9, 18, 209, 31, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (95187) 500000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [27, 113, 224], ⟨areaIndex (0, 1, 7), true, ((mkRat (43083) 100000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 8)), [220, 113, 15], ⟨areaIndex (0, 1, 8), true, ((mkRat (366919) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 9)), [222, 37, 192], ⟨areaIndex (3, 6, 7), true, ((mkRat (2489) 8000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [136, 214, 109, 5, 216, 32, 37], ⟨areaIndex (3, 5, 9), true, ((mkRat (26339) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [54, 41, 91, 114, 223, 42, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (50711) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [56, 222, 202, 221, 25, 219, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (106437) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 1, 3, false⟩, [59, 192, 28, 27, 21, 221], ⟨areaIndex (1, 3, 6), true, ((mkRat (164929) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 2, 5, true⟩, [59, 192, 28, 27, 18, 225, 215], ⟨areaIndex (2, 5, 6), true, ((mkRat (116001) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [218, 192, 222, 37, 31, 233, 225], ⟨areaIndex (2, 5, 9), true, ((mkRat (22989) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [229, 7, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (63539) 200000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [34, 232, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (350929) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [56, 232, 27], ⟨areaIndex (3, 6, 7), false, ((mkRat (20699) 40000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 39, 231], ⟨areaIndex (3, 4, 8), true, ((mkRat (199437) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [36, 0, 236, 235, 50], ⟨areaIndex (1, 3, 9), true, ((mkRat (20193) 125000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [38, 224, 9, 230, 237], ⟨areaIndex (0, 7, 8), true, ((mkRat (166773) 1000000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [230, 0, 240, 232, 15, 21, 57], ⟨areaIndex (0, 6, 7), true, ((mkRat (85563) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 7), [21, 5, 9, 18, 226, 31, 45], ⟨areaIndex (2, 5, 7), true, ((mkRat (23797) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [136, 233, 109, 5, 235, 32, 37], ⟨areaIndex (3, 5, 9), true, ((mkRat (131697) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 9, 4), 6, 7, 8, false⟩, [54, 41, 91, 114, 240, 42, 44], ⟨areaIndex (6, 7, 8), true, ((mkRat (101423) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [56, 222, 202, 239, 25, 238, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (212961) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 1, 3, false⟩, [59, 192, 28, 27, 21, 239], ⟨areaIndex (1, 3, 6), true, ((mkRat (16493) 100000))⟩⟩,
    ⟨.barycentric ⟨(1, 9, 7), 6, 2, 5, true⟩, [59, 192, 28, 27, 18, 242, 234], ⟨areaIndex (2, 5, 6), true, ((mkRat (58001) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 6), 9, 2, 5, true⟩, [237, 192, 222, 37, 31, 247, 242], ⟨areaIndex (2, 5, 9), true, ((mkRat (57473) 500000))⟩⟩,
    ⟨.relation (.fan (0, 2, 9) 5), [248, 5, 14], ⟨areaIndex (0, 2, 9), true, ((mkRat (150473) 500000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [243, 7, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (317697) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [34, 246, 24], ⟨areaIndex (1, 3, 4), true, ((mkRat (35093) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 7) 6), [56, 246, 27], ⟨areaIndex (3, 6, 7), false, ((mkRat (258737) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 39, 245], ⟨areaIndex (3, 4, 8), true, ((mkRat (398961) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 9⟩), [36, 0, 251, 250, 50], ⟨areaIndex (1, 3, 9), true, ((mkRat (32309) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨7, 0, 3, 6, 8⟩), [38, 241, 9, 244, 252], ⟨areaIndex (0, 7, 8), true, ((mkRat (20847) 125000))⟩⟩,
    ⟨.relation (.six 1 3 0 6 7 8), [244, 0, 255, 246, 15, 21, 57], ⟨areaIndex (0, 6, 7), true, ((mkRat (171127) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 6, 7)), [27, 113, 256], ⟨areaIndex (0, 1, 7), true, ((mkRat (86167) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 6), 5, 3, 9, false⟩, [136, 247, 109, 5, 250, 32, 37], ⟨areaIndex (3, 5, 9), true, ((mkRat (65849) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 4, 8, true⟩, [56, 228, 27, 246, 25, 253, 42], ⟨areaIndex (4, 6, 8), true, ((mkRat (4053) 31250))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [56, 222, 202, 254, 25, 253, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (42599) 200000))⟩⟩,
    ⟨.relation (.fan (0, 3, 9) 5), [258, 7, 14], ⟨areaIndex (0, 3, 9), true, ((mkRat (158849) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 6), [259, 114, 15], ⟨areaIndex (0, 4, 8), true, ((mkRat (80483) 200000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [36, 39, 260], ⟨areaIndex (3, 4, 8), true, ((mkRat (79799) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 7, 8, 9⟩), [38, 261, 39, 9, 51], ⟨areaIndex (3, 7, 9), true, ((mkRat (100019) 1000000))⟩⟩,
    ⟨.relation (.six 7 9 1 3 4 8), [251, 44, 263, 202, 25, 264, 57], ⟨areaIndex (4, 7, 9), true, ((mkRat (48271) 250000))⟩⟩,
    ⟨.relation (.affine (1, 3, 7, 9)), [264, 56, 202], ⟨areaIndex (1, 3, 9), false, ((mkRat (185639) 500000))⟩⟩]⟩, .unit ⟨[.physical ⟨.order, [(1, [0]), (-1, [1])]⟩,
    .endpoint 1 false,
    .endpoint 2 true,
    .endpoint 4 false,
    .endpoint 5 false,
    .endpoint 6 false,
    .endpoint 7 true,
    .physical ⟨.top .earQ, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [9, 10]), (1, [10, 11])]⟩,
    .endpoint 0 true,
    .endpoint 1 true,
    .endpoint 3 true,
    .endpoint 6 true,
    .endpoint 8 false,
    .endpoint 9 true,
    .endpoint 11 true,
    .endpoint 12 true,
    .endpoint 13 false,
    .physical ⟨.endpoint 66 (0, 1, 5) false, [((mkRat (-19159) 125000), []), (1, [0, 4])]⟩,
    .physical ⟨.endpoint 257 (0, 1, 7) false, [((mkRat (-86167) 200000), []), (1, [0, 8])]⟩,
    .endpoint 11 false,
    .physical ⟨.endpoint 227 (0, 1, 8) false, [((mkRat (-366919) 1000000), []), (1, [0, 10])]⟩,
    .physical ⟨.endpoint 4 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    .endpoint 4 true,
    .physical ⟨.endpoint 249 (0, 2, 9) true, [((mkRat (-150473) 500000), []), (1, [1, 13])]⟩,
    .endpoint 2 false,
    .endpoint 10 false,
    .physical ⟨.endpoint 7 (0, 3, 5) true, [((mkRat (-93) 1000), []), (-1, [2, 4]), (1, [5])]⟩,
    .endpoint 7 false,
    .physical ⟨.endpoint 9 (0, 3, 7) true, [((mkRat (-347) 500), []), (-1, [2, 8]), (1, [9])]⟩,
    .endpoint 3 false,
    .endpoint 12 false,
    .physical ⟨.endpoint 261 (0, 3, 9) true, [((mkRat (-158849) 500000), []), (-1, [2, 12]), (1, [13])]⟩,
    .endpoint 13 true,
    .physical ⟨.endpoint 262 (0, 4, 8) false, [((mkRat (-80483) 200000), []), (-1, [3, 11]), (1, [10])]⟩,
    .physical ⟨.endpoint 14 (0, 5, 9) true, [((mkRat (-93) 1000), []), (1, [4, 13]), (-1, [5, 12])]⟩,
    .endpoint 8 true,
    .physical ⟨.endpoint 15 (0, 6, 8) false, [((mkRat (-93) 1000), []), (-1, [6, 11]), (1, [7, 10])]⟩,
    .physical ⟨.endpoint 91 (0, 6, 9) false, [((mkRat (-222083) 1000000), []), (-1, [6, 13]), (1, [7, 12])]⟩,
    .physical ⟨.endpoint 18 (1, 2, 5) false, [((mkRat (-93) 1000), []), (1, [0, 1]), (-1, [0, 4]), (-1, [1, 5])]⟩,
    .physical ⟨.endpoint 117 (1, 2, 7) true, [((mkRat (-568861) 1000000), []), (-1, [0, 1]), (1, [0, 8]), (1, [1, 9])]⟩,
    .physical ⟨.endpoint 21 (1, 3, 7) true, [((mkRat (-347) 500), []), (-1, [0]), (1, [0, 8]), (-1, [2, 8]), (1, [9])]⟩,
    .endpoint 10 true,
    .physical ⟨.endpoint 266 (1, 3, 9) true, [((mkRat (185639) 500000), []), (1, [0]), (-1, [0, 12]), (1, [2, 12]), (-1, [13])]⟩,
    .physical ⟨.endpoint 24 (1, 4, 6) false, [((mkRat (-93) 1000), []), (1, [0, 3]), (-1, [0, 6]), (-1, [3, 7]), (1, [6])]⟩,
    .physical ⟨.endpoint 65 (1, 4, 6) false, [((mkRat (272519) 1000000), []), (-1, [0, 3]), (1, [0, 6]), (1, [3, 7]), (-1, [6])]⟩,
    .physical ⟨.endpoint 26 (1, 4, 9) false, [((mkRat (-279) 1000), []), (1, [0, 3]), (-1, [0, 12]), (-1, [3, 13]), (1, [12])]⟩,
    .endpoint 9 false,
    .physical ⟨.endpoint 27 (1, 6, 7) true, [((mkRat (-93) 1000), []), (-1, [0, 6]), (1, [0, 8]), (1, [6, 9]), (-1, [7, 8])]⟩,
    .physical ⟨.endpoint 28 (1, 6, 9) false, [((mkRat (-93) 1000), []), (1, [0, 6]), (-1, [0, 12]), (-1, [6, 13]), (1, [7, 12])]⟩,
    .physical ⟨.endpoint 202 (1, 7, 9) false, [((mkRat (-304107) 1000000), []), (1, [0, 8]), (-1, [0, 12]), (-1, [8, 13]), (1, [9, 12])]⟩,
    .physical ⟨.endpoint 31 (2, 3, 5) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 5]), (-1, [2, 4]), (1, [5])]⟩,
    .physical ⟨.endpoint 247 (2, 5, 6) false, [((mkRat (-58001) 500000), []), (-1, [1, 5]), (1, [1, 7]), (-1, [4, 7]), (1, [5, 6])]⟩,
    .endpoint 0 false,
    .physical ⟨.endpoint 34 (3, 4, 6) true, [((mkRat (907) 1000), []), (-1, [2, 3]), (1, [2, 6]), (1, [3, 7]), (-1, [6]), (-1, [7])]⟩,
    .physical ⟨.endpoint 36 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    .physical ⟨.endpoint 64 (3, 5, 9) false, [((mkRat (327307) 1000000), []), (-1, [2, 4]), (1, [2, 12]), (1, [4, 13]), (1, [5]), (-1, [5, 12]), (-1, [13])]⟩,
    .physical ⟨.endpoint 37 (3, 6, 9) false, [((mkRat (-93) 1000), []), (1, [2, 6]), (-1, [2, 12]), (-1, [6, 13]), (-1, [7]), (1, [7, 12]), (1, [13])]⟩,
    .physical ⟨.endpoint 39 (3, 8, 9) true, [((mkRat (-93) 1000), []), (-1, [2, 10]), (1, [2, 12]), (1, [10, 13]), (1, [11]), (-1, [11, 12]), (-1, [13])]⟩,
    .physical ⟨.endpoint 40 (4, 5, 6) true, [((mkRat (-93) 1000), []), (1, [3, 5]), (-1, [3, 7]), (-1, [4]), (1, [4, 7]), (-1, [5, 6]), (1, [6])]⟩,
    .physical ⟨.endpoint 41 (4, 6, 9) true, [((mkRat (-93) 1000), []), (1, [3, 7]), (-1, [3, 13]), (-1, [6]), (1, [6, 13]), (-1, [7, 12]), (1, [12])]⟩,
    .endpoint 5 true,
    .physical ⟨.endpoint 42 (4, 7, 8) true, [((mkRat (-93) 1000), []), (1, [3, 9]), (-1, [3, 11]), (-1, [8]), (1, [8, 11]), (-1, [9, 10]), (1, [10])]⟩,
    .physical ⟨.endpoint 265 (4, 7, 9) false, [((mkRat (-48271) 250000), []), (-1, [3, 9]), (1, [3, 13]), (1, [8]), (-1, [8, 13]), (1, [9, 12]), (-1, [12])]⟩,
    .physical ⟨.endpoint 44 (7, 8, 9) true, [((mkRat (-93) 1000), []), (1, [8, 11]), (-1, [8, 13]), (-1, [9, 10]), (1, [9, 12]), (1, [10, 13]), (-1, [11, 12])]⟩,
    .physical ⟨.relation (.quad (0, 2, 7, 1) [5, 6] false), [((mkRat (-93) 125), []), (1, [0, 8]), (1, [1, 9])]⟩,
    .physical ⟨.relation (.quad (0, 3, 8, 1) [5, 6, 9] false), [((mkRat (-93) 91), []), (1, [0, 10]), (-1, [2, 10]), (1, [11])]⟩,
    .physical ⟨.relation (.quad (0, 9, 8, 1) [6] false), [((mkRat (-449) 1000), []), (1, [0, 10]), (-1, [10, 13]), (1, [11, 12])]⟩,
    .physical ⟨.relation (.quad (0, 2, 3, 9) [5] false), [((mkRat (-449) 1000), []), (1, [1, 2]), (-1, [2, 12]), (1, [13])]⟩,
    .physical ⟨.relation (.contact 2), [(1, [0, 1]), (-1, [0, 3])]⟩], [(1, [0, 1]), (413, [0, 2]), (13, [0, 3]), (678, [0, 4]), (86, [0, 5]), (102, [0, 6]), (4064, [7]), (11, [7, 8]), (556, [7, 9]), (44, [7, 2]), (1518, [7, 10]), (422, [7, 11]), (1336, [7, 6]), (514, [7, 12]), (432, [7, 13]), (23, [7, 14]), (1031, [7, 15]), (523, [7, 16]), (304, [17, 12]), (2, [18, 19]), (47, [20, 19]), (3570, [21, 22]), (21, [23, 24]), (57, [23, 25]), (587, [26, 8]), (3454, [26, 9]), (231, [26, 24]), (733, [26, 27]), (1410, [26, 15]), (165, [28, 8]), (458, [28, 29]), (1053, [28, 30]), (1062, [31, 3]), (85, [31, 32]), (144, [33, 19]), (6445, [34]), (97, [34, 10]), (63, [34, 5]), (761, [34, 27]), (304, [34, 35]), (542, [36, 29]), (241, [36, 13]), (750, [36, 16]), (272, [37, 12]), (759, [38]), (231, [38, 24]), (113, [38, 5]), (28, [38, 6]), (304, [38, 12]), (2, [39, 19]), (464, [40, 9]), (138, [40, 2]), (15, [40, 29]), (252, [40, 13]), (247, [40, 41]), (4, [40, 30]), (242, [42, 12]), (149, [43, 30]), (252, [44, 12]), (168, [45, 10]), (562, [45, 27]), (2, [45, 46]), (626, [45, 32]), (3888, [47]), (123, [47, 1]), (260, [47, 24]), (358, [47, 29]), (80, [47, 5]), (252, [47, 46]), (342, [47, 14]), (2622, [47, 15]), (742, [47, 16]), (10000, [48]), (509, [48, 24]), (358, [48, 29]), (101, [48, 3]), (18, [48, 5]), (1681, [48, 35]), (252, [48, 46]), (342, [48, 14]), (65, [48, 32]), (1443, [49, 5]), (10000, [50]), (459, [50, 8]), (231, [50, 2]), (11, [50, 11]), (28, [50, 27]), (304, [50, 35]), (459, [51, 52]), (998, [53]), (852, [53, 4]), (57, [53, 41]), (124, [53, 14]), (818, [54, 8]), (73, [54, 11]), (139, [54, 46]), (268, [54, 25]), (304, [55, 12]), (1872, [56, 8]), (230, [56, 2]), (604, [56, 10]), (9, [56, 22]), (106, [56, 11]), (611, [56, 35]), (184, [56, 46]), (65, [56, 16]), (9, [57, 1]), (63, [57, 10]), (148, [57, 19]), (746, [58]), (459, [58, 52]), (249, [58, 24]), (75, [58, 10]), (88, [58, 11]), (42, [58, 15]), (547, [58, 32]), (2946, [59]), (478, [59, 8]), (249, [59, 24]), (382, [59, 10]), (36, [59, 3]), (852, [59, 60]), (88, [59, 11]), (97, [59, 46]), (22, [61, 14]), (287, [61, 15]), (239, [62, 19]), (2798, [63]), (3, [63, 8]), (77, [63, 9]), (311, [63, 29]), (1044, [63, 6]), (938, [63, 46]), (386, [63, 14]), (20, [64, 19]), (111, [65, 12]), (249, [66, 12]), (9, [67, 1]), (231, [67, 24]), (500, [67, 10]), (848, [67, 3]), (45, [67, 32]), (2, [68, 19]), (3, [52, 9, 24]), (14, [52, 1, 2]), (38, [52, 9, 27]), (17, [8, 1, 12]), (19, [52, 2, 10]), (21, [52, 2, 11]), (11, [8, 24, 12]), (7, [8, 24, 30]), (18, [52, 10, 10]), (27, [52, 29, 60]), (7, [8, 29, 6]), (8, [52, 3, 30]), (8, [52, 11, 11]), (70, [8, 11, 12]), (190, [52, 11, 30]), (17, [52, 11, 32]), (126, [52, 27, 30]), (24, [8, 12, 25]), (23, [8, 12, 14]), (69, [8, 12, 15]), (54, [8, 12, 16]), (21, [52, 46, 30]), (5, [52, 41, 19]), (29, [8, 19, 30]), (58, [52, 30, 32]), (15, [1, 2, 10]), (4, [1, 2, 3]), (1, [9, 24, 27]), (2, [1, 24, 12]), (13, [9, 10, 46]), (13, [9, 29, 19]), (11, [9, 60, 5]), (3, [1, 11, 46]), (6, [9, 6, 12]), (1, [9, 35, 19]), (3, [9, 12, 16]), (16, [9, 46, 25]), (1, [9, 46, 19]), (1, [1, 46, 30]), (14, [9, 41, 19]), (1, [9, 19, 30]), (6, [24, 24, 5]), (2, [2, 24, 12]), (19, [24, 10, 11]), (8, [24, 29, 12]), (2, [24, 10, 46]), (9, [24, 10, 25]), (4, [2, 29, 19]), (19, [24, 10, 30]), (13, [24, 10, 32]), (3, [24, 11, 11]), (4, [24, 11, 12]), (21, [24, 5, 12]), (12, [24, 11, 46]), (2, [24, 5, 25]), (3, [24, 5, 19]), (3, [24, 11, 30]), (13, [24, 27, 12]), (2, [24, 6, 30]), (4, [24, 12, 13]), (1, [24, 12, 41]), (4, [24, 12, 15]), (1, [2, 46, 25]), (6, [24, 46, 30]), (5, [2, 41, 19]), (5, [24, 25, 30]), (2, [2, 19, 30]), (1, [24, 19, 15]), (1, [24, 30, 32]), (6, [10, 29, 60]), (22, [10, 10, 27]), (36, [10, 10, 46]), (36, [10, 29, 19]), (3, [29, 22, 6]), (7, [10, 3, 32]), (3, [10, 4, 30]), (5, [29, 5, 19]), (1, [10, 27, 12]), (25, [10, 6, 46]), (38, [10, 27, 25]), (23, [29, 6, 19]), (10, [29, 6, 16]), (12, [10, 12, 46]), (7, [10, 12, 14]), (11, [29, 12, 16]), (10, [29, 46, 46]), (31, [10, 46, 25]), (1, [10, 46, 19]), (2, [29, 13, 19]), (25, [10, 13, 30]), (39, [10, 41, 19]), (2, [10, 14, 19]), (27, [29, 19, 15]), (7, [22, 5, 6]), (8, [60, 5, 5]), (2, [5, 5, 13]), (4, [5, 27, 12]), (73, [11, 12, 16]), (7, [11, 46, 46]), (11, [11, 46, 25]), (3, [5, 46, 19]), (37, [11, 13, 30]), (10, [5, 46, 30]), (11, [11, 41, 19]), (12, [27, 12, 46]), (14, [6, 12, 30]), (42, [6, 46, 25]), (34, [6, 41, 19]), (13, [12, 46, 25]), (15, [12, 46, 14]), (33, [12, 46, 16]), (3, [12, 41, 19]), (10, [12, 25, 14]), (14, [12, 25, 16]), (5, [12, 14, 16]), (13, [46, 46, 25]), (17, [13, 46, 30]), (34, [46, 25, 15]), (39, [46, 25, 32]), (20, [46, 19, 30]), (1, [41, 14, 19]), (26, [41, 19, 15]), (4, [14, 19, 30])]⟩⟩

def bittt_node_rpmpmmpppmmmmppmStage0Input : Box := [((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (122121) 500000), (mkRat (75527) 125000)), ((mkRat (29621) 250000), (mkRat (24903) 50000)), ((mkRat (2423) 10000), (mkRat (621027) 1000000)), ((mkRat (366619) 1000000), (mkRat (159093) 200000)), ((mkRat (198291) 250000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (491833) 1000000), (mkRat (214997) 250000)), ((mkRat (374679) 1000000), (mkRat (731593) 1000000))]

def bittt_node_rpmpmmpppmmmmppmStage0Facts0 : List SFact := (Bracket.fact (1, 6, 9) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))))

def bittt_node_rpmpmmpppmmmmppmStage0SignData1 : List SignStep := (bittt_node_rpmpmmpppmmmmppmStage0.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmmppmStage0Facts1 : List SFact := bittt_node_rpmpmmpppmmmmppmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmppmStage0Facts0
theorem bittt_node_rpmpmmpppmmmmppmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts0 bittt_node_rpmpmmpppmmmmppmStage0SignData1 = some bittt_node_rpmpmmpppmmmmppmStage0Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmStage0SignData2 : List SignStep := (bittt_node_rpmpmmpppmmmmppmStage0.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmmppmStage0Facts2 : List SFact := bittt_node_rpmpmmpppmmmmppmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmppmStage0Facts1
theorem bittt_node_rpmpmmpppmmmmppmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts1 bittt_node_rpmpmmpppmmmmppmStage0SignData2 = some bittt_node_rpmpmmpppmmmmppmStage0Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmStage0SignData3 : List SignStep := (bittt_node_rpmpmmpppmmmmppmStage0.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmmppmStage0Facts3 : List SFact := bittt_node_rpmpmmpppmmmmppmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmppmStage0Facts2
theorem bittt_node_rpmpmmpppmmmmppmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts2 bittt_node_rpmpmmpppmmmmppmStage0SignData3 = some bittt_node_rpmpmmpppmmmmppmStage0Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmStage0SignData4 : List SignStep := (bittt_node_rpmpmmpppmmmmppmStage0.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmmppmStage0Facts4 : List SFact := bittt_node_rpmpmmpppmmmmppmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmppmStage0Facts3
theorem bittt_node_rpmpmmpppmmmmppmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts3 bittt_node_rpmpmmpppmmmmppmStage0SignData4 = some bittt_node_rpmpmmpppmmmmppmStage0Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmStage0SignData5 : List SignStep := (bittt_node_rpmpmmpppmmmmppmStage0.signs.drop 32).take 7
def bittt_node_rpmpmmpppmmmmppmStage0Facts5 : List SFact := bittt_node_rpmpmmpppmmmmppmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmppmStage0Facts4
theorem bittt_node_rpmpmmpppmmmmppmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts4 bittt_node_rpmpmmpppmmmmppmStage0SignData5 = some bittt_node_rpmpmmpppmmmmppmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts0 bittt_node_rpmpmmpppmmmmppmStage0.signs = some bittt_node_rpmpmmpppmmmmppmStage0Facts5 := by
  let chunks := bittt_node_rpmpmmpppmmmmppmStage0SignData1 ++ (bittt_node_rpmpmmpppmmmmppmStage0SignData2 ++ (bittt_node_rpmpmmpppmmmmppmStage0SignData3 ++ (bittt_node_rpmpmmpppmmmmppmStage0SignData4 ++ (bittt_node_rpmpmmpppmmmmppmStage0SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmmppmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts0 steps = some bittt_node_rpmpmmpppmmmmppmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmmppmStage0Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmppmStage0Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmppmStage0Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmppmStage0Signs4_checked (bittt_node_rpmpmmpppmmmmppmStage0Signs5_checked)))))

theorem bittt_node_rpmpmmpppmmmmppmStage0Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Seeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Seeds7_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmStage0.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Seeds8_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmStage0.area.seeds (64,3)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Seeds_checked : bittt_node_rpmpmmpppmmmmppmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 3)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmppmStage0Seeds0_checked, bittt_node_rpmpmmpppmmmmppmStage0Seeds1_checked, bittt_node_rpmpmmpppmmmmppmStage0Seeds2_checked, bittt_node_rpmpmmpppmmmmppmStage0Seeds3_checked, bittt_node_rpmpmmpppmmmmppmStage0Seeds4_checked, bittt_node_rpmpmmpppmmmmppmStage0Seeds5_checked, bittt_node_rpmpmmpppmmmmppmStage0Seeds6_checked, bittt_node_rpmpmmpppmmmmppmStage0Seeds7_checked, bittt_node_rpmpmmpppmmmmppmStage0Seeds8_checked]

def bittt_node_rpmpmmpppmmmmppmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (62459) 125000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (7627555539) 62500000000))⟩,
    ⟨16, true, ((mkRat (151338157) 1250000000))⟩,
    ⟨17, true, ((mkRat (12385057569) 31250000000))⟩,
    ⟨24, true, ((mkRat (62459) 125000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (115813855629) 125000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (377214745741) 500000000000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (55706638629) 125000000000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (368497243) 2500000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (279) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (279) 1000))⟩,
    ⟨189, true, ((mkRat (279) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨368, true, ((mkRat (279) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (11139) 12500))⟩,
    ⟨18, false, ((mkRat (9803645541) 12500000000))⟩,
    ⟨19, false, ((mkRat (2394851583) 3125000000))⟩,
    ⟨23, false, ((mkRat (1036606479) 6250000000))⟩,
    ⟨24, false, ((mkRat (11139) 12500))⟩,
    ⟨27, false, ((mkRat (4901839479) 6250000000))⟩,
    ⟨34, false, ((mkRat (989109616551) 1000000000000))⟩,
    ⟨37, false, ((mkRat (199337446113) 250000000000))⟩,
    ⟨38, false, ((mkRat (14702797191) 15625000000))⟩,
    ⟨48, false, ((mkRat (784294332677) 1000000000000))⟩,
    ⟨49, false, ((mkRat (820887623597) 1000000000000))⟩,
    ⟨134, false, ((mkRat (32820787793) 50000000000))⟩,
    ⟨137, false, ((mkRat (155153) 200000))⟩,
    ⟨138, false, ((mkRat (169650448497) 200000000000))⟩,
    ⟨149, false, ((mkRat (119907203039) 250000000000))⟩,
    ⟨179, false, ((mkRat (255515910333) 500000000000))⟩,
    ⟨345, false, ((mkRat (337837155379) 500000000000))⟩,
    ⟨347, false, ((mkRat (138961698379) 200000000000))⟩,
    ⟨367, false, ((mkRat (1175594281) 2000000000))⟩,
    ⟨39, false, ((mkRat (12227) 20000))⟩,
    ⟨139, false, ((mkRat (80753) 200000))⟩,
    ⟨45, true, ((mkRat (36677) 200000))⟩,
    ⟨57, true, ((mkRat (2993) 25000))⟩,
    ⟨147, true, ((mkRat (26669) 250000))⟩,
    ⟨168, true, ((mkRat (47173) 500000))⟩,
    ⟨136, true, ((mkRat (71611) 500000))⟩,
    ⟨347, true, ((mkRat (14867) 50000))⟩,
    ⟨379, true, ((mkRat (24041) 250000))⟩,
    ⟨139, true, ((mkRat (66617) 500000))⟩,
    ⟨134, true, ((mkRat (162717) 500000))⟩,
    ⟨46, true, ((mkRat (76383) 500000))⟩,
    ⟨78, true, ((mkRat (76271) 500000))⟩,
    ⟨178, true, ((mkRat (10717) 100000))⟩,
    ⟨489, true, ((mkRat (5141) 40000))⟩,
    ⟨36, true, ((mkRat (165317) 500000))⟩,
    ⟨58, true, ((mkRat (134579) 1000000))⟩,
    ⟨135, true, ((mkRat (37947) 250000))⟩,
    ⟨356, true, ((mkRat (277) 2000))⟩,
    ⟨67, true, ((mkRat (78313) 500000))⟩,
    ⟨136, true, ((mkRat (150291) 1000000))⟩,
    ⟨245, true, ((mkRat (70181) 500000))⟩,
    ⟨257, true, ((mkRat (186217) 1000000))⟩,
    ⟨89, true, ((mkRat (7271) 40000))⟩,
    ⟨679, true, ((mkRat (94831) 1000000))⟩,
    ⟨69, true, ((mkRat (43047) 200000))⟩,
    ⟨39, false, ((mkRat (304093) 500000))⟩,
    ⟨49, true, ((mkRat (461001) 1000000))⟩,
    ⟨367, false, ((mkRat (266237) 500000))⟩,
    ⟨179, true, ((mkRat (280831) 1000000))⟩,
    ⟨345, true, ((mkRat (649) 2000))⟩,
    ⟨348, true, ((mkRat (12581) 40000))⟩,
    ⟨39, true, ((mkRat (141571) 500000))⟩,
    ⟨147, true, ((mkRat (139627) 1000000))⟩,
    ⟨679, true, ((mkRat (14409) 125000))⟩,
    ⟨359, true, ((mkRat (122949) 1000000))⟩,
    ⟨26, false, ((mkRat (347659) 500000))⟩,
    ⟨678, true, ((mkRat (49299) 500000))⟩,
    ⟨689, true, ((mkRat (58341) 500000))⟩,
    ⟨379, true, ((mkRat (48287) 500000))⟩,
    ⟨45, true, ((mkRat (212169) 1000000))⟩,
    ⟨345, false, ((mkRat (84049) 125000))⟩,
    ⟨678, true, ((mkRat (19949) 200000))⟩,
    ⟨39, false, ((mkRat (276213) 500000))⟩,
    ⟨259, true, ((mkRat (109009) 1000000))⟩,
    ⟨489, true, ((mkRat (173193) 1000000))⟩,
    ⟨36, true, ((mkRat (112469) 250000))⟩,
    ⟨56, true, ((mkRat (121737) 1000000))⟩,
    ⟨356, true, ((mkRat (167621) 1000000))⟩,
    ⟨136, true, ((mkRat (150543) 1000000))⟩,
    ⟨256, true, ((mkRat (112877) 1000000))⟩,
    ⟨16, true, ((mkRat (9579) 62500))⟩,
    ⟨46, true, ((mkRat (157493) 1000000))⟩,
    ⟨139, true, ((mkRat (29703) 200000))⟩,
    ⟨259, true, ((mkRat (56443) 500000))⟩,
    ⟨19, true, ((mkRat (17861) 62500))⟩,
    ⟨17, true, ((mkRat (40289) 100000))⟩,
    ⟨39, true, ((mkRat (308949) 1000000))⟩,
    ⟨49, true, ((mkRat (7277) 15625))⟩,
    ⟨134, true, ((mkRat (336543) 1000000))⟩,
    ⟨367, false, ((mkRat (266111) 500000))⟩,
    ⟨179, true, ((mkRat (37659) 125000))⟩,
    ⟨345, true, ((mkRat (353621) 1000000))⟩,
    ⟨348, true, ((mkRat (359193) 1000000))⟩,
    ⟨368, true, ((mkRat (151341) 500000))⟩,
    ⟨15, true, ((mkRat (33057) 250000))⟩,
    ⟨45, true, ((mkRat (234381) 1000000))⟩,
    ⟨57, true, ((mkRat (13249) 100000))⟩,
    ⟨168, true, ((mkRat (20799) 200000))⟩,
    ⟨136, true, ((mkRat (38331) 250000))⟩,
    ⟨139, true, ((mkRat (1521) 10000))⟩,
    ⟨379, true, ((mkRat (24781) 250000))⟩,
    ⟨46, true, ((mkRat (32113) 200000))⟩,
    ⟨78, true, ((mkRat (19679) 125000))⟩,
    ⟨178, true, ((mkRat (5579) 50000))⟩,
    ⟨135, true, ((mkRat (77483) 500000))⟩,
    ⟨67, true, ((mkRat (1633) 10000))⟩,
    ⟨136, true, ((mkRat (157331) 1000000))⟩,
    ⟨257, true, ((mkRat (93451) 500000))⟩,
    ⟨49, true, ((mkRat (293) 625))⟩,
    ⟨134, true, ((mkRat (343331) 1000000))⟩,
    ⟨367, false, ((mkRat (262717) 500000))⟩,
    ⟨367, true, ((mkRat (76849) 250000))⟩,
    ⟨679, true, ((mkRat (1839) 15625))⟩,
    ⟨359, true, ((mkRat (16007) 125000))⟩,
    ⟨26, false, ((mkRat (431) 625))⟩,
    ⟨689, true, ((mkRat (12007) 100000))⟩,
    ⟨45, true, ((mkRat (117449) 500000))⟩,
    ⟨345, false, ((mkRat (80053) 125000))⟩,
    ⟨678, true, ((mkRat (100299) 1000000))⟩,
    ⟨168, true, ((mkRat (105827) 1000000))⟩,
    ⟨39, false, ((mkRat (105333) 200000))⟩,
    ⟨489, true, ((mkRat (196377) 1000000))⟩,
    ⟨36, true, ((mkRat (18627) 40000))⟩,
    ⟨56, true, ((mkRat (3203) 25000))⟩,
    ⟨356, true, ((mkRat (17701) 100000))⟩,
    ⟨256, true, ((mkRat (113707) 1000000))⟩,
    ⟨16, true, ((mkRat (157751) 1000000))⟩,
    ⟨46, true, ((mkRat (33731) 200000))⟩,
    ⟨259, true, ((mkRat (56763) 500000))⟩,
    ⟨19, true, ((mkRat (1183) 4000))⟩,
    ⟨17, true, ((mkRat (414051) 1000000))⟩,
    ⟨39, true, ((mkRat (39257) 125000))⟩,
    ⟨49, true, ((mkRat (47689) 100000))⟩,
    ⟨179, true, ((mkRat (18981) 62500))⟩,
    ⟨345, true, ((mkRat (36301) 100000))⟩,
    ⟨348, true, ((mkRat (382377) 1000000))⟩,
    ⟨368, true, ((mkRat (30607) 100000))⟩,
    ⟨15, true, ((mkRat (140457) 1000000))⟩,
    ⟨45, true, ((mkRat (30977) 125000))⟩,
    ⟨57, true, ((mkRat (13897) 100000))⟩,
    ⟨139, true, ((mkRat (155993) 1000000))⟩,
    ⟨379, true, ((mkRat (99629) 1000000))⟩,
    ⟨46, true, ((mkRat (170531) 1000000))⟩,
    ⟨78, true, ((mkRat (161379) 1000000))⟩,
    ⟨135, true, ((mkRat (39377) 250000))⟩,
    ⟨67, true, ((mkRat (82551) 500000))⟩,
    ⟨136, true, ((mkRat (79209) 500000))⟩,
    ⟨257, true, ((mkRat (188067) 1000000))⟩,
    ⟨49, true, ((mkRat (98569) 200000))⟩,
    ⟨134, true, ((mkRat (172209) 500000))⟩,
    ⟨367, false, ((mkRat (524347) 1000000))⟩,
    ⟨367, true, ((mkRat (12413) 40000))⟩,
    ⟨679, true, ((mkRat (117983) 1000000))⟩,
    ⟨359, true, ((mkRat (129449) 1000000))⟩,
    ⟨26, false, ((mkRat (170573) 250000))⟩,
    ⟨689, true, ((mkRat (60363) 500000))⟩,
    ⟨45, true, ((mkRat (250633) 1000000))⟩,
    ⟨345, false, ((mkRat (77921) 125000))⟩,
    ⟨678, true, ((mkRat (50373) 500000))⟩,
    ⟨168, true, ((mkRat (105983) 1000000))⟩,
    ⟨39, false, ((mkRat (52341) 100000))⟩,
    ⟨489, true, ((mkRat (41257) 200000))⟩,
    ⟨36, true, ((mkRat (468801) 1000000))⟩,
    ⟨56, true, ((mkRat (66383) 500000))⟩,
    ⟨356, true, ((mkRat (180177) 1000000))⟩,
    ⟨256, true, ((mkRat (28509) 250000))⟩,
    ⟨16, true, ((mkRat (160751) 1000000))⟩,
    ⟨259, true, ((mkRat (56929) 500000))⟩,
    ⟨19, true, ((mkRat (29701) 100000))⟩,
    ⟨17, true, ((mkRat (418853) 1000000))⟩,
    ⟨39, true, ((mkRat (315449) 1000000))⟩,
    ⟨179, true, ((mkRat (303983) 1000000))⟩,
    ⟨345, true, ((mkRat (366177) 1000000))⟩,
    ⟨348, true, ((mkRat (78457) 200000))⟩,
    ⟨368, true, ((mkRat (153363) 500000))⟩,
    ⟨15, true, ((mkRat (28311) 200000))⟩,
    ⟨45, true, ((mkRat (7881) 31250))⟩,
    ⟨57, true, ((mkRat (69917) 500000))⟩,
    ⟨139, true, ((mkRat (156823) 1000000))⟩,
    ⟨379, true, ((mkRat (99767) 1000000))⟩,
    ⟨46, true, ((mkRat (3517) 20000))⟩,
    ⟨78, true, ((mkRat (1301) 8000))⟩,
    ⟨135, true, ((mkRat (158239) 1000000))⟩,
    ⟨67, true, ((mkRat (33161) 200000))⟩,
    ⟨136, true, ((mkRat (31783) 200000))⟩,
    ⟨257, true, ((mkRat (23571) 125000))⟩,
    ⟨49, true, ((mkRat (4961) 10000))⟩,
    ⟨134, true, ((mkRat (68983) 200000))⟩,
    ⟨367, false, ((mkRat (10477) 20000))⟩,
    ⟨367, true, ((mkRat (1243) 4000))⟩,
    ⟨679, true, ((mkRat (59009) 500000))⟩,
    ⟨359, true, ((mkRat (130179) 1000000))⟩,
    ⟨26, false, ((mkRat (84799) 125000))⟩,
    ⟨689, true, ((mkRat (3781) 31250))⟩,
    ⟨45, true, ((mkRat (25277) 100000))⟩,
    ⟨345, false, ((mkRat (310547) 500000))⟩,
    ⟨678, true, ((mkRat (100887) 1000000))⟩,
    ⟨168, true, ((mkRat (53027) 500000))⟩,
    ⟨39, false, ((mkRat (26149) 50000))⟩,
    ⟨489, true, ((mkRat (105137) 500000))⟩,
    ⟨36, true, ((mkRat (234827) 500000))⟩,
    ⟨56, true, ((mkRat (66697) 500000))⟩,
    ⟨356, true, ((mkRat (181379) 1000000))⟩,
    ⟨256, true, ((mkRat (114187) 1000000))⟩,
    ⟨16, true, ((mkRat (161163) 1000000))⟩,
    ⟨259, true, ((mkRat (114001) 1000000))⟩,
    ⟨19, true, ((mkRat (297177) 1000000))⟩,
    ⟨17, true, ((mkRat (6562) 15625))⟩,
    ⟨39, true, ((mkRat (316179) 1000000))⟩,
    ⟨179, true, ((mkRat (152009) 500000))⟩,
    ⟨345, true, ((mkRat (367379) 1000000))⟩,
    ⟨348, true, ((mkRat (198137) 500000))⟩,
    ⟨368, true, ((mkRat (19187) 62500))⟩,
    ⟨15, true, ((mkRat (141701) 1000000))⟩,
    ⟨45, true, ((mkRat (126489) 500000))⟩,
    ⟨57, true, ((mkRat (139949) 1000000))⟩,
    ⟨139, true, ((mkRat (39309) 250000))⟩,
    ⟨379, true, ((mkRat (99839) 1000000))⟩,
    ⟨46, true, ((mkRat (176611) 1000000))⟩,
    ⟨78, true, ((mkRat (163091) 1000000))⟩,
    ⟨135, true, ((mkRat (158393) 1000000))⟩,
    ⟨67, true, ((mkRat (16607) 100000))⟩,
    ⟨136, true, ((mkRat (31809) 200000))⟩,
    ⟨257, true, ((mkRat (37737) 200000))⟩,
    ⟨49, true, ((mkRat (49653) 100000))⟩,
    ⟨134, true, ((mkRat (69009) 200000))⟩,
    ⟨367, false, ((mkRat (13093) 25000))⟩,
    ⟨679, true, ((mkRat (59011) 500000))⟩,
    ⟨359, true, ((mkRat (26113) 200000))⟩,
    ⟨26, false, ((mkRat (338917) 500000))⟩,
    ⟨689, true, ((mkRat (60543) 500000))⟩,
    ⟨45, true, ((mkRat (50611) 200000))⟩,
    ⟨345, false, ((mkRat (620791) 1000000))⟩,
    ⟨678, true, ((mkRat (5047) 50000))⟩,
    ⟨39, false, ((mkRat (52289) 100000))⟩,
    ⟨489, true, ((mkRat (211851) 1000000))⟩,
    ⟨36, true, ((mkRat (470101) 1000000))⟩,
    ⟨56, true, ((mkRat (133477) 1000000))⟩,
    ⟨356, true, ((mkRat (181879) 1000000))⟩,
    ⟨256, true, ((mkRat (22847) 200000))⟩,
    ⟨16, true, ((mkRat (80609) 500000))⟩,
    ⟨259, true, ((mkRat (114039) 1000000))⟩,
    ⟨19, true, ((mkRat (74303) 250000))⟩,
    ⟨17, true, ((mkRat (6567) 15625))⟩,
    ⟨39, true, ((mkRat (63313) 200000))⟩,
    ⟨179, true, ((mkRat (152011) 500000))⟩,
    ⟨345, true, ((mkRat (367879) 1000000))⟩,
    ⟨348, true, ((mkRat (397851) 1000000))⟩,
    ⟨368, true, ((mkRat (153543) 500000))⟩,
    ⟨15, true, ((mkRat (141731) 1000000))⟩,
    ⟨45, true, ((mkRat (126549) 500000))⟩,
    ⟨57, true, ((mkRat (139973) 1000000))⟩,
    ⟨139, true, ((mkRat (39353) 250000))⟩,
    ⟨379, true, ((mkRat (99877) 1000000))⟩,
    ⟨46, true, ((mkRat (35343) 200000))⟩,
    ⟨78, true, ((mkRat (163249) 1000000))⟩,
    ⟨135, true, ((mkRat (39609) 250000))⟩,
    ⟨67, true, ((mkRat (41539) 250000))⟩,
    ⟨136, true, ((mkRat (31819) 200000))⟩,
    ⟨257, true, ((mkRat (94359) 500000))⟩,
    ⟨49, true, ((mkRat (24831) 50000))⟩,
    ⟨134, true, ((mkRat (69019) 200000))⟩,
    ⟨367, false, ((mkRat (52367) 100000))⟩,
    ⟨359, true, ((mkRat (130677) 1000000))⟩,
    ⟨26, false, ((mkRat (338879) 500000))⟩,
    ⟨689, true, ((mkRat (60561) 500000))⟩,
    ⟨45, true, ((mkRat (126557) 500000))⟩,
    ⟨345, false, ((mkRat (77591) 125000))⟩,
    ⟨678, true, ((mkRat (50479) 500000))⟩,
    ⟨39, false, ((mkRat (32679) 62500))⟩,
    ⟨489, true, ((mkRat (21247) 100000))⟩,
    ⟨36, true, ((mkRat (470337) 1000000))⟩,
    ⟨56, true, ((mkRat (26699) 200000))⟩,
    ⟨356, true, ((mkRat (45513) 250000))⟩,
    ⟨256, true, ((mkRat (114247) 1000000))⟩,
    ⟨16, true, ((mkRat (16123) 100000))⟩,
    ⟨259, true, ((mkRat (114051) 1000000))⟩,
    ⟨19, true, ((mkRat (148611) 500000))⟩,
    ⟨17, true, ((mkRat (210193) 500000))⟩,
    ⟨39, true, ((mkRat (316677) 1000000))⟩,
    ⟨345, true, ((mkRat (92013) 250000))⟩,
    ⟨348, true, ((mkRat (39847) 100000))⟩,
    ⟨368, true, ((mkRat (153561) 500000))⟩,
    ⟨15, true, ((mkRat (7087) 50000))⟩,
    ⟨45, true, ((mkRat (253127) 1000000))⟩,
    ⟨57, true, ((mkRat (6999) 50000))⟩,
    ⟨139, true, ((mkRat (39367) 250000))⟩,
    ⟨379, true, ((mkRat (6243) 62500))⟩,
    ⟨46, true, ((mkRat (88369) 500000))⟩,
    ⟨78, true, ((mkRat (163303) 1000000))⟩,
    ⟨135, true, ((mkRat (158449) 1000000))⟩,
    ⟨67, true, ((mkRat (166187) 1000000))⟩,
    ⟨136, true, ((mkRat (159109) 1000000))⟩,
    ⟨257, true, ((mkRat (23591) 125000))⟩,
    ⟨49, true, ((mkRat (248323) 500000))⟩,
    ⟨134, true, ((mkRat (345109) 1000000))⟩,
    ⟨367, false, ((mkRat (65457) 125000))⟩,
    ⟨359, true, ((mkRat (8169) 62500))⟩,
    ⟨26, false, ((mkRat (677741) 1000000))⟩,
    ⟨689, true, ((mkRat (24227) 200000))⟩,
    ⟨45, true, ((mkRat (253131) 1000000))⟩,
    ⟨345, false, ((mkRat (62071) 100000))⟩,
    ⟨678, true, ((mkRat (25241) 250000))⟩,
    ⟨39, false, ((mkRat (522857) 1000000))⟩,
    ⟨489, true, ((mkRat (212713) 1000000))⟩,
    ⟨36, true, ((mkRat (235203) 500000))⟩,
    ⟨56, true, ((mkRat (267) 2000))⟩,
    ⟨356, true, ((mkRat (36421) 200000))⟩,
    ⟨256, true, ((mkRat (114251) 1000000))⟩,
    ⟨16, true, ((mkRat (161233) 1000000))⟩,
    ⟨259, true, ((mkRat (57027) 500000))⟩,
    ⟨19, true, ((mkRat (11889) 40000))⟩,
    ⟨17, true, ((mkRat (21021) 50000))⟩,
    ⟨39, true, ((mkRat (9897) 31250))⟩,
    ⟨345, true, ((mkRat (73621) 200000))⟩,
    ⟨348, true, ((mkRat (398713) 1000000))⟩,
    ⟨368, true, ((mkRat (61427) 200000))⟩,
    ⟨15, true, ((mkRat (141743) 1000000))⟩,
    ⟨45, true, ((mkRat (50627) 200000))⟩,
    ⟨57, true, ((mkRat (69991) 500000))⟩,
    ⟨139, true, ((mkRat (157481) 1000000))⟩,
    ⟨379, true, ((mkRat (99891) 1000000))⟩,
    ⟨46, true, ((mkRat (22093) 125000))⟩,
    ⟨78, true, ((mkRat (163321) 1000000))⟩,
    ⟨135, true, ((mkRat (158453) 1000000))⟩,
    ⟨136, true, ((mkRat (19889) 125000))⟩,
    ⟨257, true, ((mkRat (47183) 250000))⟩,
    ⟨12, true, ((mkRat (327743) 1000000))⟩,
    ⟨49, true, ((mkRat (496653) 1000000))⟩,
    ⟨134, true, ((mkRat (43139) 125000))⟩,
    ⟨367, false, ((mkRat (523653) 1000000))⟩,
    ⟨359, true, ((mkRat (130711) 1000000))⟩,
    ⟨26, false, ((mkRat (677737) 1000000))⟩,
    ⟨689, true, ((mkRat (121139) 1000000))⟩,
    ⟨45, true, ((mkRat (15821) 62500))⟩,
    ⟨345, false, ((mkRat (124141) 200000))⟩,
    ⟨678, true, ((mkRat (50483) 500000))⟩,
    ⟨39, false, ((mkRat (104571) 200000))⟩,
    ⟨489, true, ((mkRat (26601) 125000))⟩,
    ⟨56, true, ((mkRat (133501) 1000000))⟩,
    ⟨356, true, ((mkRat (4553) 25000))⟩,
    ⟨256, true, ((mkRat (114253) 1000000))⟩,
    ⟨16, true, ((mkRat (80617) 500000))⟩,
    ⟨259, true, ((mkRat (14257) 125000))⟩,
    ⟨29, true, ((mkRat (37507) 125000))⟩,
    ⟨39, true, ((mkRat (316711) 1000000))⟩,
    ⟨348, true, ((mkRat (49851) 125000))⟩,
    ⟨368, true, ((mkRat (307139) 1000000))⟩,
    ⟨57, true, ((mkRat (139983) 1000000))⟩,
    ⟨139, true, ((mkRat (31497) 200000))⟩,
    ⟨136, true, ((mkRat (159113) 1000000))⟩,
    ⟨49, true, ((mkRat (99331) 200000))⟩,
    ⟨134, true, ((mkRat (345113) 1000000))⟩,
    ⟨359, true, ((mkRat (130713) 1000000))⟩,
    ⟨689, true, ((mkRat (6057) 50000))⟩,
    ⟨35, false, ((mkRat (149571) 500000))⟩,
    ⟨489, true, ((mkRat (106423) 500000))⟩,
    ⟨26, true, ((mkRat (34413) 100000))⟩,
    ⟨39, true, ((mkRat (316713) 1000000))⟩,
    ⟨348, true, ((mkRat (199423) 500000))⟩,
    ⟨368, true, ((mkRat (15357) 50000))⟩,
    ⟨139, true, ((mkRat (78743) 500000))⟩,
    ⟨379, true, ((mkRat (24973) 250000))⟩,
    ⟨139, false, ((mkRat (371851) 1000000))⟩,
    ⟨367, true, ((mkRat (155457) 500000))⟩,
    ⟨489, true, ((mkRat (10643) 50000))⟩,
    ⟨36, true, ((mkRat (117607) 250000))⟩]
theorem bittt_node_rpmpmmpppmmmmppmStage0Records_eq : bittt_node_rpmpmmpppmmmmppmStage0Records = bittt_node_rpmpmmpppmmmmppmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmmppmStage0Area0_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Area1_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Area2_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Area3_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Area4_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Area5_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Area6_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Area7_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Area8_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Area9_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Area10_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Area11_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Area12_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Area13_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Area14_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Area15_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Area16_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records (192,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Area17_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records (204,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Area18_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records (216,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Area19_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records (228,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Area20_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records (240,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Area21_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records (252,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Area22_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records (264,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Area23_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records (276,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Area24_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records (288,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Area25_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records (300,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Area26_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records (312,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Area27_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records (324,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Area28_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records (336,2) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Area_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.area.check .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmmppmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 12), (204, 12), (216, 12), (228, 12), (240, 12), (252, 12), (264, 12), (276, 12), (288, 12), (300, 12), (312, 12), (324, 12), (336, 2)] bittt_node_rpmpmmpppmmmmppmStage0Records_eq (by decide +kernel) bittt_node_rpmpmmpppmmmmppmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmppmStage0Area0_checked, bittt_node_rpmpmmpppmmmmppmStage0Area1_checked, bittt_node_rpmpmmpppmmmmppmStage0Area2_checked, bittt_node_rpmpmmpppmmmmppmStage0Area3_checked, bittt_node_rpmpmmpppmmmmppmStage0Area4_checked, bittt_node_rpmpmmpppmmmmppmStage0Area5_checked, bittt_node_rpmpmmpppmmmmppmStage0Area6_checked, bittt_node_rpmpmmpppmmmmppmStage0Area7_checked, bittt_node_rpmpmmpppmmmmppmStage0Area8_checked, bittt_node_rpmpmmpppmmmmppmStage0Area9_checked, bittt_node_rpmpmmpppmmmmppmStage0Area10_checked, bittt_node_rpmpmmpppmmmmppmStage0Area11_checked, bittt_node_rpmpmmpppmmmmppmStage0Area12_checked, bittt_node_rpmpmmpppmmmmppmStage0Area13_checked, bittt_node_rpmpmmpppmmmmppmStage0Area14_checked, bittt_node_rpmpmmpppmmmmppmStage0Area15_checked, bittt_node_rpmpmmpppmmmmppmStage0Area16_checked, bittt_node_rpmpmmpppmmmmppmStage0Area17_checked, bittt_node_rpmpmmpppmmmmppmStage0Area18_checked, bittt_node_rpmpmmpppmmmmppmStage0Area19_checked, bittt_node_rpmpmmpppmmmmppmStage0Area20_checked, bittt_node_rpmpmmpppmmmmppmStage0Area21_checked, bittt_node_rpmpmmpppmmmmppmStage0Area22_checked, bittt_node_rpmpmmpppmmmmppmStage0Area23_checked, bittt_node_rpmpmmpppmmmmppmStage0Area24_checked, bittt_node_rpmpmmpppmmmmppmStage0Area25_checked, bittt_node_rpmpmmpppmmmmppmStage0Area26_checked, bittt_node_rpmpmmpppmmmmppmStage0Area27_checked, bittt_node_rpmpmmpppmmmmppmStage0Area28_checked]

theorem bittt_node_rpmpmmpppmmmmppmStage0Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Factors2_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Factors_checked : bittt_node_rpmpmmpppmmmmppmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmppmStage0Factors0_checked, bittt_node_rpmpmmpppmmmmppmStage0Factors1_checked, bittt_node_rpmpmmpppmmmmppmStage0Factors2_checked]

def bittt_node_rpmpmmpppmmmmppmStage0CutData1 : List Cut := (bittt_node_rpmpmmpppmmmmppmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmmmmppmStage0CutBox1 : Box := [((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (122121) 500000), (mkRat (75527) 125000)), ((mkRat (29621) 250000), (mkRat (1029) 2500)), ((mkRat (121157) 500000), (mkRat (599217) 1000000)), ((mkRat (6034) 15625), (mkRat (159093) 200000)), ((mkRat (198291) 250000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (491833) 1000000), (mkRat (214997) 250000)), ((mkRat (374679) 1000000), (mkRat (181403) 250000))]
theorem bittt_node_rpmpmmpppmmmmppmStage0Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0CutData1 = some bittt_node_rpmpmmpppmmmmppmStage0CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmStage0CutData2 : List Cut := (bittt_node_rpmpmmpppmmmmppmStage0.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmmmmppmStage0CutBox2 : Box := [((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (265827) 1000000), (mkRat (75527) 125000)), ((mkRat (29621) 250000), (mkRat (1029) 2500)), ((mkRat (121157) 500000), (mkRat (599217) 1000000)), ((mkRat (99143) 200000), (mkRat (159093) 200000)), ((mkRat (198291) 250000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (491833) 1000000), (mkRat (214997) 250000)), ((mkRat (374679) 1000000), (mkRat (341459) 500000))]
theorem bittt_node_rpmpmmpppmmmmppmStage0Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppmStage0CutBox1 bittt_node_rpmpmmpppmmmmppmStage0CutData2 = some bittt_node_rpmpmmpppmmmmppmStage0CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmStage0CutData3 : List Cut := (bittt_node_rpmpmmpppmmmmppmStage0.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmmmmppmStage0CutBox3 : Box := [((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (265827) 1000000), (mkRat (75527) 125000)), ((mkRat (29621) 250000), (mkRat (1029) 2500)), ((mkRat (121157) 500000), (mkRat (599217) 1000000)), ((mkRat (99143) 200000), (mkRat (159093) 200000)), ((mkRat (198291) 250000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (626987) 1000000), (mkRat (214997) 250000)), ((mkRat (191429) 500000), (mkRat (290603) 500000))]
theorem bittt_node_rpmpmmpppmmmmppmStage0Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppmStage0CutBox2 bittt_node_rpmpmmpppmmmmppmStage0CutData3 = some bittt_node_rpmpmmpppmmmmppmStage0CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmStage0CutData4 : List Cut := (bittt_node_rpmpmmpppmmmmppmStage0.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmmmmppmStage0CutBox4 : Box := [((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (64533) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (13393) 50000), (mkRat (75527) 125000)), ((mkRat (6037) 50000), (mkRat (1029) 2500)), ((mkRat (123661) 500000), (mkRat (599217) 1000000)), ((mkRat (99143) 200000), (mkRat (159093) 200000)), ((mkRat (198291) 250000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (626987) 1000000), (mkRat (858887) 1000000)), ((mkRat (191429) 500000), (mkRat (290603) 500000))]
theorem bittt_node_rpmpmmpppmmmmppmStage0Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppmStage0CutBox3 bittt_node_rpmpmmpppmmmmppmStage0CutData4 = some bittt_node_rpmpmmpppmmmmppmStage0CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmStage0CutData5 : List Cut := (bittt_node_rpmpmmpppmmmmppmStage0.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpppmmmmppmStage0CutBox5 : Box := [((mkRat (64533) 125000), (mkRat (11139) 12500)), ((mkRat (64533) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (145131) 500000), (mkRat (75527) 125000)), ((mkRat (6037) 50000), (mkRat (1029) 2500)), ((mkRat (123661) 500000), (mkRat (599217) 1000000)), ((mkRat (263227) 500000), (mkRat (3977) 5000)), ((mkRat (198291) 250000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (626987) 1000000), (mkRat (858887) 1000000)), ((mkRat (191429) 500000), (mkRat (580203) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppmStage0Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppmStage0CutBox4 bittt_node_rpmpmmpppmmmmppmStage0CutData5 = some bittt_node_rpmpmmpppmmmmppmStage0CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmStage0CutData6 : List Cut := (bittt_node_rpmpmmpppmmmmppmStage0.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpppmmmmppmStage0CutBox6 : Box := [((mkRat (64533) 125000), (mkRat (11139) 12500)), ((mkRat (129289) 250000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (145131) 500000), (mkRat (602441) 1000000)), ((mkRat (6037) 50000), (mkRat (1029) 2500)), ((mkRat (123661) 500000), (mkRat (599217) 1000000)), ((mkRat (263227) 500000), (mkRat (3977) 5000)), ((mkRat (100187) 125000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (62799) 100000), (mkRat (858887) 1000000)), ((mkRat (399839) 1000000), (mkRat (580203) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppmStage0Cut6_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppmStage0CutBox5 bittt_node_rpmpmmpppmmmmppmStage0CutData6 = some bittt_node_rpmpmmpppmmmmppmStage0CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmStage0CutData7 : List Cut := (bittt_node_rpmpmmpppmmmmppmStage0.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpppmmmmppmStage0CutBox7 : Box := [((mkRat (64533) 125000), (mkRat (11139) 12500)), ((mkRat (129289) 250000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (293733) 1000000), (mkRat (602441) 1000000)), ((mkRat (12329) 100000), (mkRat (41127) 100000)), ((mkRat (253387) 1000000), (mkRat (599217) 1000000)), ((mkRat (263227) 500000), (mkRat (3977) 5000)), ((mkRat (100187) 125000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (62799) 100000), (mkRat (428307) 500000)), ((mkRat (399839) 1000000), (mkRat (580203) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppmStage0Cut7_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppmStage0CutBox6 bittt_node_rpmpmmpppmmmmppmStage0CutData7 = some bittt_node_rpmpmmpppmmmmppmStage0CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmStage0CutData8 : List Cut := (bittt_node_rpmpmmpppmmmmppmStage0.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpppmmmmppmStage0CutBox8 : Box := [((mkRat (64533) 125000), (mkRat (11139) 12500)), ((mkRat (129289) 250000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (293733) 1000000), (mkRat (602441) 1000000)), ((mkRat (12329) 100000), (mkRat (408507) 1000000)), ((mkRat (253387) 1000000), (mkRat (59831) 100000)), ((mkRat (543389) 1000000), (mkRat (397667) 500000)), ((mkRat (100187) 125000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (62799) 100000), (mkRat (428307) 500000)), ((mkRat (399839) 1000000), (mkRat (18131) 31250))]
theorem bittt_node_rpmpmmpppmmmmppmStage0Cut8_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppmStage0CutBox7 bittt_node_rpmpmmpppmmmmppmStage0CutData8 = some bittt_node_rpmpmmpppmmmmppmStage0CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmStage0CutData9 : List Cut := (bittt_node_rpmpmmpppmmmmppmStage0.coordinate.updates.drop 40).take 3
def bittt_node_rpmpmmpppmmmmppmStage0CutBox9 : Box := [((mkRat (129289) 250000), (mkRat (11139) 12500)), ((mkRat (129289) 250000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (293733) 1000000), (mkRat (300217) 500000)), ((mkRat (12329) 100000), (mkRat (408507) 1000000)), ((mkRat (253387) 1000000), (mkRat (59831) 100000)), ((mkRat (543389) 1000000), (mkRat (397667) 500000)), ((mkRat (100187) 125000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (62799) 100000), (mkRat (428307) 500000)), ((mkRat (16001) 40000), (mkRat (18131) 31250))]
theorem bittt_node_rpmpmmpppmmmmppmStage0Cut9_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppmStage0CutBox8 bittt_node_rpmpmmpppmmmmppmStage0CutData9 = some bittt_node_rpmpmmpppmmmmppmStage0CutBox9 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage0Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0.coordinate.updates = some bittt_node_rpmpmmpppmmmmppmStage0.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmmmmppmStage0CutData1 ++ (bittt_node_rpmpmmpppmmmmppmStage0CutData2 ++ (bittt_node_rpmpmmpppmmmmppmStage0CutData3 ++ (bittt_node_rpmpmmpppmmmmppmStage0CutData4 ++ (bittt_node_rpmpmmpppmmmmppmStage0CutData5 ++ (bittt_node_rpmpmmpppmmmmppmStage0CutData6 ++ (bittt_node_rpmpmmpppmmmmppmStage0CutData7 ++ (bittt_node_rpmpmmpppmmmmppmStage0CutData8 ++ (bittt_node_rpmpmmpppmmmmppmStage0CutData9))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmmmmppmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmmmmppmStage0CutBox9 = bittt_node_rpmpmmpppmmmmppmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppmStage0Input updates = some bittt_node_rpmpmmpppmmmmppmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmmmmppmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppmStage0Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppmStage0Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppmStage0Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppmStage0Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppmStage0Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppmStage0Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppmStage0Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppmStage0Cut8_checked (bittt_node_rpmpmmpppmmmmppmStage0Cut9_checked))))))))))

theorem bittt_node_rpmpmmpppmmmmppmStage0Coordinate_checked :
    bittt_node_rpmpmmpppmmmmppmStage0.coordinate.check .bittt bittt_node_rpmpmmpppmmmmppmStage0Input bittt_node_rpmpmmpppmmmmppmStage0Facts5 bittt_node_rpmpmmpppmmmmppmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmmmppmStage0Factors_checked bittt_node_rpmpmmpppmmmmppmStage0Cuts_checked

theorem bittt_node_rpmpmmpppmmmmppmStage0_checked : bittt_node_rpmpmmpppmmmmppmStage0.check .bittt bittt_node_rpmpmmpppmmmmppmStage0Input (Bracket.fact (1, 6, 9) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmmmppmStage0Signs_checked bittt_node_rpmpmmpppmmmmppmStage0Area_checked (bittt_node_rpmpmmpppmmmmppmStage0Records_eq ▸ bittt_node_rpmpmmpppmmmmppmStage0Coordinate_checked)

def bittt_node_rpmpmmpppmmmmppmStage1Input : Box := [((mkRat (129289) 250000), (mkRat (11139) 12500)), ((mkRat (129289) 250000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (293733) 1000000), (mkRat (300217) 500000)), ((mkRat (12329) 100000), (mkRat (408507) 1000000)), ((mkRat (253387) 1000000), (mkRat (59831) 100000)), ((mkRat (543389) 1000000), (mkRat (397667) 500000)), ((mkRat (100187) 125000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (62799) 100000), (mkRat (428307) 500000)), ((mkRat (16001) 40000), (mkRat (18131) 31250))]

def bittt_node_rpmpmmpppmmmmppmStage1Facts0 : List SFact := (Bracket.fact (1, 6, 9) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))))

def bittt_node_rpmpmmpppmmmmppmStage1SignData1 : List SignStep := (bittt_node_rpmpmmpppmmmmppmStage1.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmmppmStage1Facts1 : List SFact := bittt_node_rpmpmmpppmmmmppmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmppmStage1Facts0
theorem bittt_node_rpmpmmpppmmmmppmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts0 bittt_node_rpmpmmpppmmmmppmStage1SignData1 = some bittt_node_rpmpmmpppmmmmppmStage1Facts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmStage1SignData2 : List SignStep := (bittt_node_rpmpmmpppmmmmppmStage1.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmmppmStage1Facts2 : List SFact := bittt_node_rpmpmmpppmmmmppmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmppmStage1Facts1
theorem bittt_node_rpmpmmpppmmmmppmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts1 bittt_node_rpmpmmpppmmmmppmStage1SignData2 = some bittt_node_rpmpmmpppmmmmppmStage1Facts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmStage1SignData3 : List SignStep := (bittt_node_rpmpmmpppmmmmppmStage1.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmmppmStage1Facts3 : List SFact := bittt_node_rpmpmmpppmmmmppmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmppmStage1Facts2
theorem bittt_node_rpmpmmpppmmmmppmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts2 bittt_node_rpmpmmpppmmmmppmStage1SignData3 = some bittt_node_rpmpmmpppmmmmppmStage1Facts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmStage1SignData4 : List SignStep := (bittt_node_rpmpmmpppmmmmppmStage1.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmmppmStage1Facts4 : List SFact := bittt_node_rpmpmmpppmmmmppmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmppmStage1Facts3
theorem bittt_node_rpmpmmpppmmmmppmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts3 bittt_node_rpmpmmpppmmmmppmStage1SignData4 = some bittt_node_rpmpmmpppmmmmppmStage1Facts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmStage1SignData5 : List SignStep := (bittt_node_rpmpmmpppmmmmppmStage1.signs.drop 32).take 7
def bittt_node_rpmpmmpppmmmmppmStage1Facts5 : List SFact := bittt_node_rpmpmmpppmmmmppmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmppmStage1Facts4
theorem bittt_node_rpmpmmpppmmmmppmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts4 bittt_node_rpmpmmpppmmmmppmStage1SignData5 = some bittt_node_rpmpmmpppmmmmppmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage1Signs_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts0 bittt_node_rpmpmmpppmmmmppmStage1.signs = some bittt_node_rpmpmmpppmmmmppmStage1Facts5 := by
  let chunks := bittt_node_rpmpmmpppmmmmppmStage1SignData1 ++ (bittt_node_rpmpmmpppmmmmppmStage1SignData2 ++ (bittt_node_rpmpmmpppmmmmppmStage1SignData3 ++ (bittt_node_rpmpmmpppmmmmppmStage1SignData4 ++ (bittt_node_rpmpmmpppmmmmppmStage1SignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmmppmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts0 steps = some bittt_node_rpmpmmpppmmmmppmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmmppmStage1Signs1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmppmStage1Signs2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmppmStage1Signs3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmppmStage1Signs4_checked (bittt_node_rpmpmmpppmmmmppmStage1Signs5_checked)))))

theorem bittt_node_rpmpmmpppmmmmppmStage1Seeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage1Seeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage1Seeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage1Seeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmStage1.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage1Seeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmStage1.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage1Seeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmStage1.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage1Seeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmStage1.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage1Seeds7_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmStage1.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage1Seeds8_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmStage1.area.seeds (64,1)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage1Seeds_checked : bittt_node_rpmpmmpppmmmmppmStage1.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8), (64, 1)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmppmStage1Seeds0_checked, bittt_node_rpmpmmpppmmmmppmStage1Seeds1_checked, bittt_node_rpmpmmpppmmmmppmStage1Seeds2_checked, bittt_node_rpmpmmpppmmmmppmStage1Seeds3_checked, bittt_node_rpmpmmpppmmmmppmStage1Seeds4_checked, bittt_node_rpmpmmpppmmmmppmStage1Seeds5_checked, bittt_node_rpmpmmpppmmmmppmStage1Seeds6_checked, bittt_node_rpmpmmpppmmmmppmStage1Seeds7_checked, bittt_node_rpmpmmpppmmmmppmStage1Seeds8_checked]

def bittt_node_rpmpmmpppmmmmppmStage1Records : Array Endpoint := #[⟨13, true, ((mkRat (129289) 250000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (12953077043) 31250000000))⟩,
    ⟨19, true, ((mkRat (8119219911) 25000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (115813855629) 125000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (21601517309) 50000000000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (377214745741) 500000000000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (56748138629) 125000000000))⟩,
    ⟨49, true, ((mkRat (1558221367) 3906250000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (1866281939) 12500000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (279) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (279) 1000))⟩,
    ⟨189, true, ((mkRat (279) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (11139) 12500))⟩,
    ⟨18, false, ((mkRat (9803645541) 12500000000))⟩,
    ⟨23, false, ((mkRat (1036606479) 6250000000))⟩,
    ⟨24, false, ((mkRat (11139) 12500))⟩,
    ⟨27, false, ((mkRat (4901839479) 6250000000))⟩,
    ⟨34, false, ((mkRat (989109616551) 1000000000000))⟩,
    ⟨37, false, ((mkRat (99560035241) 125000000000))⟩,
    ⟨38, false, ((mkRat (14702797191) 15625000000))⟩,
    ⟨39, false, ((mkRat (51465684757) 100000000000))⟩,
    ⟨48, false, ((mkRat (784294332677) 1000000000000))⟩,
    ⟨49, false, ((mkRat (32594743643) 40000000000))⟩,
    ⟨134, false, ((mkRat (161458802089) 250000000000))⟩,
    ⟨137, false, ((mkRat (155153) 200000))⟩,
    ⟨138, false, ((mkRat (846156243081) 1000000000000))⟩,
    ⟨149, false, ((mkRat (22992970139) 50000000000))⟩,
    ⟨179, false, ((mkRat (24209418299) 50000000000))⟩,
    ⟨345, false, ((mkRat (315545107201) 500000000000))⟩,
    ⟨347, false, ((mkRat (138961698379) 200000000000))⟩,
    ⟨367, false, ((mkRat (115839246789) 200000000000))⟩,
    ⟨15, true, ((mkRat (76069) 500000))⟩,
    ⟨45, true, ((mkRat (119753) 500000))⟩,
    ⟨57, true, ((mkRat (142213) 1000000))⟩,
    ⟨16, true, ((mkRat (70997) 500000))⟩,
    ⟨147, true, ((mkRat (106941) 1000000))⟩,
    ⟨168, true, ((mkRat (47173) 500000))⟩,
    ⟨136, true, ((mkRat (75581) 500000))⟩,
    ⟨347, true, ((mkRat (14867) 50000))⟩,
    ⟨348, true, ((mkRat (243) 800))⟩,
    ⟨379, true, ((mkRat (24041) 250000))⟩,
    ⟨139, true, ((mkRat (136531) 1000000))⟩,
    ⟨134, true, ((mkRat (163919) 500000))⟩,
    ⟨46, true, ((mkRat (42957) 250000))⟩,
    ⟨78, true, ((mkRat (153657) 1000000))⟩,
    ⟨178, true, ((mkRat (21441) 200000))⟩,
    ⟨58, true, ((mkRat (79157) 500000))⟩,
    ⟨135, true, ((mkRat (31703) 200000))⟩,
    ⟨356, true, ((mkRat (70657) 500000))⟩,
    ⟨67, true, ((mkRat (80283) 500000))⟩,
    ⟨136, true, ((mkRat (153789) 1000000))⟩,
    ⟨245, true, ((mkRat (140613) 1000000))⟩,
    ⟨257, true, ((mkRat (94057) 500000))⟩,
    ⟨89, true, ((mkRat (185237) 1000000))⟩,
    ⟨679, true, ((mkRat (1506) 15625))⟩,
    ⟨689, true, ((mkRat (97501) 1000000))⟩,
    ⟨69, true, ((mkRat (221279) 1000000))⟩,
    ⟨49, true, ((mkRat (504853) 1000000))⟩,
    ⟨367, false, ((mkRat (33061) 62500))⟩,
    ⟨179, true, ((mkRat (17649) 62500))⟩,
    ⟨345, true, ((mkRat (163657) 500000))⟩,
    ⟨368, true, ((mkRat (283501) 1000000))⟩,
    ⟨39, true, ((mkRat (141571) 500000))⟩,
    ⟨147, true, ((mkRat (36737) 250000))⟩,
    ⟨679, true, ((mkRat (1804) 15625))⟩,
    ⟨359, true, ((mkRat (123003) 1000000))⟩,
    ⟨26, false, ((mkRat (681341) 1000000))⟩,
    ⟨678, true, ((mkRat (98703) 1000000))⟩,
    ⟨689, true, ((mkRat (11727) 100000))⟩,
    ⟨379, true, ((mkRat (48287) 500000))⟩,
    ⟨45, true, ((mkRat (258651) 1000000))⟩,
    ⟨345, false, ((mkRat (122967) 200000))⟩,
    ⟨678, true, ((mkRat (49961) 500000))⟩,
    ⟨259, true, ((mkRat (109739) 1000000))⟩,
    ⟨36, true, ((mkRat (23029) 50000))⟩,
    ⟨56, true, ((mkRat (6923) 50000))⟩,
    ⟨356, true, ((mkRat (171503) 1000000))⟩,
    ⟨136, true, ((mkRat (159523) 1000000))⟩,
    ⟨256, true, ((mkRat (28621) 250000))⟩,
    ⟨16, true, ((mkRat (166103) 1000000))⟩,
    ⟨46, true, ((mkRat (179267) 1000000))⟩,
    ⟨139, true, ((mkRat (4723) 31250))⟩,
    ⟨259, true, ((mkRat (28411) 250000))⟩,
    ⟨17, true, ((mkRat (419669) 1000000))⟩,
    ⟨39, true, ((mkRat (309003) 1000000))⟩,
    ⟨134, true, ((mkRat (345523) 1000000))⟩,
    ⟨367, false, ((mkRat (261621) 500000))⟩,
    ⟨179, true, ((mkRat (18841) 62500))⟩,
    ⟨368, true, ((mkRat (30327) 100000))⟩,
    ⟨168, true, ((mkRat (52621) 500000))⟩,
    ⟨136, true, ((mkRat (20291) 125000))⟩,
    ⟨139, true, ((mkRat (19571) 125000))⟩,
    ⟨379, true, ((mkRat (9913) 100000))⟩,
    ⟨78, true, ((mkRat (161069) 1000000))⟩,
    ⟨178, true, ((mkRat (1407) 12500))⟩,
    ⟨67, true, ((mkRat (168247) 1000000))⟩,
    ⟨257, true, ((mkRat (188653) 1000000))⟩,
    ⟨17, true, ((mkRat (8547) 20000))⟩,
    ⟨367, false, ((mkRat (520437) 1000000))⟩,
    ⟨679, true, ((mkRat (58859) 500000))⟩,
    ⟨359, true, ((mkRat (64647) 500000))⟩,
    ⟨26, false, ((mkRat (675887) 1000000))⟩,
    ⟨689, true, ((mkRat (120237) 1000000))⟩,
    ⟨678, true, ((mkRat (3149) 31250))⟩,
    ⟨136, true, ((mkRat (40843) 250000))⟩,
    ⟨256, true, ((mkRat (115337) 1000000))⟩,
    ⟨259, true, ((mkRat (114347) 1000000))⟩,
    ⟨39, true, ((mkRat (157647) 500000))⟩,
    ⟨134, true, ((mkRat (87343) 250000))⟩,
    ⟨367, false, ((mkRat (519393) 1000000))⟩,
    ⟨179, true, ((mkRat (151859) 500000))⟩,
    ⟨368, true, ((mkRat (306237) 1000000))⟩,
    ⟨168, true, ((mkRat (53451) 500000))⟩,
    ⟨139, true, ((mkRat (19999) 125000))⟩,
    ⟨379, true, ((mkRat (99751) 1000000))⟩,
    ⟨78, true, ((mkRat (164769) 1000000))⟩,
    ⟨67, true, ((mkRat (169677) 1000000))⟩,
    ⟨257, true, ((mkRat (37891) 200000))⟩,
    ⟨17, true, ((mkRat (21439) 50000))⟩,
    ⟨679, true, ((mkRat (58993) 500000))⟩,
    ⟨359, true, ((mkRat (130933) 1000000))⟩,
    ⟨689, true, ((mkRat (120973) 1000000))⟩,
    ⟨678, true, ((mkRat (10119) 100000))⟩,
    ⟨136, true, ((mkRat (164029) 1000000))⟩,
    ⟨256, true, ((mkRat (57813) 500000))⟩,
    ⟨259, true, ((mkRat (14327) 125000))⟩,
    ⟨39, true, ((mkRat (316933) 1000000))⟩,
    ⟨134, true, ((mkRat (350029) 1000000))⟩,
    ⟨367, false, ((mkRat (32421) 62500))⟩,
    ⟨179, true, ((mkRat (151993) 500000))⟩,
    ⟨368, true, ((mkRat (306973) 1000000))⟩,
    ⟨168, true, ((mkRat (106997) 1000000))⟩,
    ⟨139, true, ((mkRat (80391) 500000))⟩,
    ⟨379, true, ((mkRat (99913) 1000000))⟩,
    ⟨78, true, ((mkRat (82899) 500000))⟩,
    ⟨67, true, ((mkRat (85131) 500000))⟩,
    ⟨257, true, ((mkRat (47401) 250000))⟩,
    ⟨17, true, ((mkRat (85873) 200000))⟩,
    ⟨679, true, ((mkRat (59009) 500000))⟩,
    ⟨359, true, ((mkRat (32827) 250000))⟩,
    ⟨689, true, ((mkRat (121243) 1000000))⟩,
    ⟨678, true, ((mkRat (25327) 250000))⟩,
    ⟨136, true, ((mkRat (164181) 1000000))⟩,
    ⟨256, true, ((mkRat (57853) 500000))⟩,
    ⟨259, true, ((mkRat (28673) 250000))⟩,
    ⟨39, true, ((mkRat (79327) 250000))⟩,
    ⟨134, true, ((mkRat (350181) 1000000))⟩,
    ⟨367, false, ((mkRat (64823) 125000))⟩,
    ⟨179, true, ((mkRat (152009) 500000))⟩,
    ⟨368, true, ((mkRat (307243) 1000000))⟩,
    ⟨168, true, ((mkRat (107019) 1000000))⟩,
    ⟨139, true, ((mkRat (160963) 1000000))⟩,
    ⟨379, true, ((mkRat (1999) 20000))⟩,
    ⟨78, true, ((mkRat (16611) 100000))⟩,
    ⟨67, true, ((mkRat (21303) 125000))⟩,
    ⟨257, true, ((mkRat (37933) 200000))⟩,
    ⟨17, true, ((mkRat (429527) 1000000))⟩,
    ⟨679, true, ((mkRat (59011) 500000))⟩,
    ⟨359, true, ((mkRat (131399) 1000000))⟩,
    ⟨689, true, ((mkRat (4853) 40000))⟩,
    ⟨678, true, ((mkRat (101343) 1000000))⟩,
    ⟨136, true, ((mkRat (20527) 125000))⟩,
    ⟨256, true, ((mkRat (115733) 1000000))⟩,
    ⟨259, true, ((mkRat (28679) 250000))⟩,
    ⟨39, true, ((mkRat (317399) 1000000))⟩,
    ⟨134, true, ((mkRat (43777) 125000))⟩,
    ⟨367, false, ((mkRat (518549) 1000000))⟩,
    ⟨179, true, ((mkRat (152011) 500000))⟩,
    ⟨368, true, ((mkRat (12293) 40000))⟩,
    ⟨139, true, ((mkRat (161007) 1000000))⟩,
    ⟨379, true, ((mkRat (99959) 1000000))⟩,
    ⟨78, true, ((mkRat (166197) 1000000))⟩,
    ⟨67, true, ((mkRat (17047) 100000))⟩,
    ⟨257, true, ((mkRat (94841) 500000))⟩,
    ⟨17, true, ((mkRat (429573) 1000000))⟩,
    ⟨359, true, ((mkRat (4107) 31250))⟩,
    ⟨689, true, ((mkRat (2427) 20000))⟩,
    ⟨678, true, ((mkRat (101353) 1000000))⟩,
    ⟨136, true, ((mkRat (2566) 15625))⟩,
    ⟨256, true, ((mkRat (115741) 1000000))⟩,
    ⟨259, true, ((mkRat (114723) 1000000))⟩,
    ⟨39, true, ((mkRat (19839) 62500))⟩,
    ⟨367, false, ((mkRat (518541) 1000000))⟩,
    ⟨368, true, ((mkRat (6147) 20000))⟩,
    ⟨379, true, ((mkRat (49981) 500000))⟩,
    ⟨78, true, ((mkRat (166221) 1000000))⟩,
    ⟨67, true, ((mkRat (85241) 500000))⟩,
    ⟨257, true, ((mkRat (189687) 1000000))⟩,
    ⟨17, true, ((mkRat (85917) 200000))⟩,
    ⟨359, true, ((mkRat (131431) 1000000))⟩,
    ⟨689, true, ((mkRat (121357) 1000000))⟩,
    ⟨678, true, ((mkRat (25339) 250000))⟩,
    ⟨256, true, ((mkRat (115743) 1000000))⟩,
    ⟨259, true, ((mkRat (4589) 40000))⟩,
    ⟨29, true, ((mkRat (12029) 40000))⟩,
    ⟨39, true, ((mkRat (317431) 1000000))⟩,
    ⟨368, true, ((mkRat (307357) 1000000))⟩,
    ⟨257, true, ((mkRat (23711) 125000))⟩,
    ⟨359, true, ((mkRat (16429) 125000))⟩,
    ⟨689, true, ((mkRat (121359) 1000000))⟩,
    ⟨256, true, ((mkRat (3617) 31250))⟩,
    ⟨39, true, ((mkRat (39679) 125000))⟩,
    ⟨368, true, ((mkRat (307359) 1000000))⟩,
    ⟨359, true, ((mkRat (131433) 1000000))⟩,
    ⟨35, false, ((mkRat (18139) 62500))⟩]
theorem bittt_node_rpmpmmpppmmmmppmStage1Records_eq : bittt_node_rpmpmmpppmmmmppmStage1Records = bittt_node_rpmpmmpppmmmmppmStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmmppmStage1Area0_checked :
    bittt_node_rpmpmmpppmmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 bittt_node_rpmpmmpppmmmmppmStage1Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage1Area1_checked :
    bittt_node_rpmpmmpppmmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 bittt_node_rpmpmmpppmmmmppmStage1Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage1Area2_checked :
    bittt_node_rpmpmmpppmmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 bittt_node_rpmpmmpppmmmmppmStage1Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage1Area3_checked :
    bittt_node_rpmpmmpppmmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 bittt_node_rpmpmmpppmmmmppmStage1Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage1Area4_checked :
    bittt_node_rpmpmmpppmmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 bittt_node_rpmpmmpppmmmmppmStage1Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage1Area5_checked :
    bittt_node_rpmpmmpppmmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 bittt_node_rpmpmmpppmmmmppmStage1Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage1Area6_checked :
    bittt_node_rpmpmmpppmmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 bittt_node_rpmpmmpppmmmmppmStage1Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage1Area7_checked :
    bittt_node_rpmpmmpppmmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 bittt_node_rpmpmmpppmmmmppmStage1Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage1Area8_checked :
    bittt_node_rpmpmmpppmmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 bittt_node_rpmpmmpppmmmmppmStage1Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage1Area9_checked :
    bittt_node_rpmpmmpppmmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 bittt_node_rpmpmmpppmmmmppmStage1Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage1Area10_checked :
    bittt_node_rpmpmmpppmmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 bittt_node_rpmpmmpppmmmmppmStage1Records (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage1Area11_checked :
    bittt_node_rpmpmmpppmmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 bittt_node_rpmpmmpppmmmmppmStage1Records (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage1Area12_checked :
    bittt_node_rpmpmmpppmmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 bittt_node_rpmpmmpppmmmmppmStage1Records (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage1Area13_checked :
    bittt_node_rpmpmmpppmmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 bittt_node_rpmpmmpppmmmmppmStage1Records (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage1Area14_checked :
    bittt_node_rpmpmmpppmmmmppmStage1.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 bittt_node_rpmpmmpppmmmmppmStage1Records (168,6) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage1Area_checked :
    bittt_node_rpmpmmpppmmmmppmStage1.area.check .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmmppmStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 6)] bittt_node_rpmpmmpppmmmmppmStage1Records_eq (by decide +kernel) bittt_node_rpmpmmpppmmmmppmStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmppmStage1Area0_checked, bittt_node_rpmpmmpppmmmmppmStage1Area1_checked, bittt_node_rpmpmmpppmmmmppmStage1Area2_checked, bittt_node_rpmpmmpppmmmmppmStage1Area3_checked, bittt_node_rpmpmmpppmmmmppmStage1Area4_checked, bittt_node_rpmpmmpppmmmmppmStage1Area5_checked, bittt_node_rpmpmmpppmmmmppmStage1Area6_checked, bittt_node_rpmpmmpppmmmmppmStage1Area7_checked, bittt_node_rpmpmmpppmmmmppmStage1Area8_checked, bittt_node_rpmpmmpppmmmmppmStage1Area9_checked, bittt_node_rpmpmmpppmmmmppmStage1Area10_checked, bittt_node_rpmpmmpppmmmmppmStage1Area11_checked, bittt_node_rpmpmmpppmmmmppmStage1Area12_checked, bittt_node_rpmpmmpppmmmmppmStage1Area13_checked, bittt_node_rpmpmmpppmmmmppmStage1Area14_checked]

theorem bittt_node_rpmpmmpppmmmmppmStage1Factors0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 bittt_node_rpmpmmpppmmmmppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage1Factors1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 bittt_node_rpmpmmpppmmmmppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage1Factors2_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmStage1.coordinate.factors (16,6)).all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 bittt_node_rpmpmmpppmmmmppmStage1Records) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage1Factors_checked : bittt_node_rpmpmmpppmmmmppmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 bittt_node_rpmpmmpppmmmmppmStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 6)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmppmStage1Factors0_checked, bittt_node_rpmpmmpppmmmmppmStage1Factors1_checked, bittt_node_rpmpmmpppmmmmppmStage1Factors2_checked]

def bittt_node_rpmpmmpppmmmmppmStage1CutData1 : List Cut := (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.updates.drop 0).take 5
def bittt_node_rpmpmmpppmmmmppmStage1CutBox1 : Box := [((mkRat (129289) 250000), (mkRat (888739) 1000000)), ((mkRat (518319) 1000000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (293733) 1000000), (mkRat (300217) 500000)), ((mkRat (12329) 100000), (mkRat (408507) 1000000)), ((mkRat (253387) 1000000), (mkRat (59831) 100000)), ((mkRat (543389) 1000000), (mkRat (397667) 500000)), ((mkRat (32077) 40000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (628001) 1000000), (mkRat (85659) 100000)), ((mkRat (16001) 40000), (mkRat (18131) 31250))]
theorem bittt_node_rpmpmmpppmmmmppmStage1Cut1_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1CutData1 = some bittt_node_rpmpmmpppmmmmppmStage1CutBox1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmStage1CutData2 : List Cut := (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.updates.drop 5).take 5
def bittt_node_rpmpmmpppmmmmppmStage1CutBox2 : Box := [((mkRat (129289) 250000), (mkRat (888739) 1000000)), ((mkRat (518319) 1000000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (147067) 500000), (mkRat (300217) 500000)), ((mkRat (123653) 1000000), (mkRat (200989) 500000)), ((mkRat (63661) 250000), (mkRat (59831) 100000)), ((mkRat (543389) 1000000), (mkRat (158709) 200000)), ((mkRat (32077) 40000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (628001) 1000000), (mkRat (85659) 100000)), ((mkRat (16001) 40000), (mkRat (18131) 31250))]
theorem bittt_node_rpmpmmpppmmmmppmStage1Cut2_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppmStage1CutBox1 bittt_node_rpmpmmpppmmmmppmStage1CutData2 = some bittt_node_rpmpmmpppmmmmppmStage1CutBox2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmStage1CutData3 : List Cut := (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.updates.drop 10).take 5
def bittt_node_rpmpmmpppmmmmppmStage1CutBox3 : Box := [((mkRat (518319) 1000000), (mkRat (888739) 1000000)), ((mkRat (518319) 1000000), (mkRat (888739) 1000000)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (147067) 500000), (mkRat (300217) 500000)), ((mkRat (123653) 1000000), (mkRat (200989) 500000)), ((mkRat (63661) 250000), (mkRat (119599) 200000)), ((mkRat (67989) 125000), (mkRat (158709) 200000)), ((mkRat (32077) 40000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (628001) 1000000), (mkRat (85659) 100000)), ((mkRat (16001) 40000), (mkRat (289653) 500000))]
theorem bittt_node_rpmpmmpppmmmmppmStage1Cut3_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppmStage1CutBox2 bittt_node_rpmpmmpppmmmmppmStage1CutData3 = some bittt_node_rpmpmmpppmmmmppmStage1CutBox3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmStage1CutData4 : List Cut := (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.updates.drop 15).take 5
def bittt_node_rpmpmmpppmmmmppmStage1CutBox4 : Box := [((mkRat (518319) 1000000), (mkRat (888739) 1000000)), ((mkRat (518319) 1000000), (mkRat (888739) 1000000)), ((mkRat (52321) 500000), (mkRat (93061) 500000)), ((mkRat (52321) 500000), (mkRat (98711) 250000)), ((mkRat (147067) 500000), (mkRat (3) 5)), ((mkRat (123653) 1000000), (mkRat (200989) 500000)), ((mkRat (63661) 250000), (mkRat (119599) 200000)), ((mkRat (67989) 125000), (mkRat (158709) 200000)), ((mkRat (32077) 40000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (35203) 40000)), ((mkRat (918239) 1000000), 1), ((mkRat (628001) 1000000), (mkRat (85659) 100000)), ((mkRat (40047) 100000), (mkRat (289653) 500000))]
theorem bittt_node_rpmpmmpppmmmmppmStage1Cut4_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppmStage1CutBox3 bittt_node_rpmpmmpppmmmmppmStage1CutData4 = some bittt_node_rpmpmmpppmmmmppmStage1CutBox4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmStage1CutData5 : List Cut := (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.updates.drop 20).take 5
def bittt_node_rpmpmmpppmmmmppmStage1CutBox5 : Box := [((mkRat (518319) 1000000), (mkRat (888553) 1000000)), ((mkRat (518319) 1000000), (mkRat (888739) 1000000)), ((mkRat (52321) 500000), (mkRat (93061) 500000)), ((mkRat (52321) 500000), (mkRat (98711) 250000)), ((mkRat (147067) 500000), (mkRat (3) 5)), ((mkRat (123653) 1000000), (mkRat (200989) 500000)), ((mkRat (63661) 250000), (mkRat (119599) 200000)), ((mkRat (67989) 125000), (mkRat (158709) 200000)), ((mkRat (401517) 500000), 1), ((mkRat (399321) 500000), (mkRat (220017) 250000)), ((mkRat (113301) 200000), (mkRat (35203) 40000)), ((mkRat (918239) 1000000), 1), ((mkRat (628001) 1000000), (mkRat (85659) 100000)), ((mkRat (40047) 100000), (mkRat (289653) 500000))]
theorem bittt_node_rpmpmmpppmmmmppmStage1Cut5_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppmStage1CutBox4 bittt_node_rpmpmmpppmmmmppmStage1CutData5 = some bittt_node_rpmpmmpppmmmmppmStage1CutBox5 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmStage1CutData6 : List Cut := (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.updates.drop 25).take 5
def bittt_node_rpmpmmpppmmmmppmStage1CutBox6 : Box := [((mkRat (518319) 1000000), (mkRat (888553) 1000000)), ((mkRat (64889) 125000), (mkRat (888739) 1000000)), ((mkRat (52321) 500000), (mkRat (93061) 500000)), ((mkRat (52321) 500000), (mkRat (98711) 250000)), ((mkRat (147067) 500000), (mkRat (3) 5)), ((mkRat (61889) 500000), (mkRat (200989) 500000)), ((mkRat (51081) 200000), (mkRat (119599) 200000)), ((mkRat (67989) 125000), (mkRat (158709) 200000)), ((mkRat (401517) 500000), 1), ((mkRat (399321) 500000), (mkRat (220017) 250000)), ((mkRat (113301) 200000), (mkRat (35203) 40000)), ((mkRat (918239) 1000000), 1), ((mkRat (125841) 200000), (mkRat (214127) 250000)), ((mkRat (40047) 100000), (mkRat (289653) 500000))]
theorem bittt_node_rpmpmmpppmmmmppmStage1Cut6_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppmStage1CutBox5 bittt_node_rpmpmmpppmmmmppmStage1CutData6 = some bittt_node_rpmpmmpppmmmmppmStage1CutBox6 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmStage1CutData7 : List Cut := (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.updates.drop 30).take 5
def bittt_node_rpmpmmpppmmmmppmStage1CutBox7 : Box := [((mkRat (518319) 1000000), (mkRat (888553) 1000000)), ((mkRat (64889) 125000), (mkRat (888739) 1000000)), ((mkRat (52321) 500000), (mkRat (93061) 500000)), ((mkRat (52321) 500000), (mkRat (98711) 250000)), ((mkRat (4609) 15625), (mkRat (3) 5)), ((mkRat (61889) 500000), (mkRat (200949) 500000)), ((mkRat (51081) 200000), (mkRat (119599) 200000)), ((mkRat (544619) 1000000), (mkRat (396693) 500000)), ((mkRat (401517) 500000), 1), ((mkRat (399321) 500000), (mkRat (220017) 250000)), ((mkRat (113301) 200000), (mkRat (35203) 40000)), ((mkRat (918239) 1000000), 1), ((mkRat (125841) 200000), (mkRat (214127) 250000)), ((mkRat (40047) 100000), (mkRat (579193) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppmStage1Cut7_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppmStage1CutBox6 bittt_node_rpmpmmpppmmmmppmStage1CutData7 = some bittt_node_rpmpmmpppmmmmppmStage1CutBox7 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmStage1CutData8 : List Cut := (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.updates.drop 35).take 5
def bittt_node_rpmpmmpppmmmmppmStage1CutBox8 : Box := [((mkRat (64889) 125000), (mkRat (888553) 1000000)), ((mkRat (64889) 125000), (mkRat (888553) 1000000)), ((mkRat (52321) 500000), (mkRat (93061) 500000)), ((mkRat (52321) 500000), (mkRat (98663) 250000)), ((mkRat (4609) 15625), (mkRat (3) 5)), ((mkRat (61889) 500000), (mkRat (200949) 500000)), ((mkRat (51081) 200000), (mkRat (597789) 1000000)), ((mkRat (544619) 1000000), (mkRat (396693) 500000)), ((mkRat (401517) 500000), 1), ((mkRat (399321) 500000), (mkRat (220017) 250000)), ((mkRat (113301) 200000), (mkRat (35203) 40000)), ((mkRat (918239) 1000000), 1), ((mkRat (125841) 200000), (mkRat (214127) 250000)), ((mkRat (400729) 1000000), (mkRat (579193) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppmStage1Cut8_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppmStage1CutBox7 bittt_node_rpmpmmpppmmmmppmStage1CutData8 = some bittt_node_rpmpmmpppmmmmppmStage1CutBox8 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmStage1CutData9 : List Cut := (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.updates.drop 40).take 5
def bittt_node_rpmpmmpppmmmmppmStage1CutBox9 : Box := [((mkRat (64889) 125000), (mkRat (888553) 1000000)), ((mkRat (64889) 125000), (mkRat (888553) 1000000)), ((mkRat (13083) 125000), (mkRat (93061) 500000)), ((mkRat (13083) 125000), (mkRat (98663) 250000)), ((mkRat (4609) 15625), (mkRat (599873) 1000000)), ((mkRat (61889) 500000), (mkRat (200949) 500000)), ((mkRat (51081) 200000), (mkRat (597789) 1000000)), ((mkRat (544619) 1000000), (mkRat (396693) 500000)), ((mkRat (401517) 500000), 1), ((mkRat (399321) 500000), (mkRat (220017) 250000)), ((mkRat (113301) 200000), (mkRat (880063) 1000000)), ((mkRat (459287) 500000), 1), ((mkRat (125841) 200000), (mkRat (214127) 250000)), ((mkRat (400729) 1000000), (mkRat (579193) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppmStage1Cut9_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppmStage1CutBox8 bittt_node_rpmpmmpppmmmmppmStage1CutData9 = some bittt_node_rpmpmmpppmmmmppmStage1CutBox9 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmStage1CutData10 : List Cut := (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.updates.drop 45).take 5
def bittt_node_rpmpmmpppmmmmppmStage1CutBox10 : Box := [((mkRat (64889) 125000), (mkRat (88851) 100000)), ((mkRat (64889) 125000), (mkRat (888553) 1000000)), ((mkRat (13083) 125000), (mkRat (46517) 250000)), ((mkRat (13083) 125000), (mkRat (98663) 250000)), ((mkRat (4609) 15625), (mkRat (599873) 1000000)), ((mkRat (61889) 500000), (mkRat (200949) 500000)), ((mkRat (51081) 200000), (mkRat (597789) 1000000)), ((mkRat (544619) 1000000), (mkRat (396693) 500000)), ((mkRat (12556) 15625), 1), ((mkRat (99833) 125000), (mkRat (220017) 250000)), ((mkRat (283289) 500000), (mkRat (880063) 1000000)), ((mkRat (459287) 500000), 1), ((mkRat (125841) 200000), (mkRat (214127) 250000)), ((mkRat (400729) 1000000), (mkRat (579193) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppmStage1Cut10_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppmStage1CutBox9 bittt_node_rpmpmmpppmmmmppmStage1CutData10 = some bittt_node_rpmpmmpppmmmmppmStage1CutBox10 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmStage1CutData11 : List Cut := (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.updates.drop 50).take 5
def bittt_node_rpmpmmpppmmmmppmStage1CutBox11 : Box := [((mkRat (64889) 125000), (mkRat (88851) 100000)), ((mkRat (519213) 1000000), (mkRat (888553) 1000000)), ((mkRat (13083) 125000), (mkRat (46517) 250000)), ((mkRat (13083) 125000), (mkRat (98663) 250000)), ((mkRat (4609) 15625), (mkRat (599873) 1000000)), ((mkRat (123873) 1000000), (mkRat (200949) 500000)), ((mkRat (255677) 1000000), (mkRat (597789) 1000000)), ((mkRat (544619) 1000000), (mkRat (396693) 500000)), ((mkRat (12556) 15625), 1), ((mkRat (99833) 125000), (mkRat (220017) 250000)), ((mkRat (283289) 500000), (mkRat (880063) 1000000)), ((mkRat (459287) 500000), 1), ((mkRat (314671) 500000), (mkRat (856469) 1000000)), ((mkRat (400729) 1000000), (mkRat (579193) 1000000))]
theorem bittt_node_rpmpmmpppmmmmppmStage1Cut11_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppmStage1CutBox10 bittt_node_rpmpmmpppmmmmppmStage1CutData11 = some bittt_node_rpmpmmpppmmmmppmStage1CutBox11 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmStage1CutData12 : List Cut := (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.updates.drop 55).take 5
def bittt_node_rpmpmmpppmmmmppmStage1CutBox12 : Box := [((mkRat (64889) 125000), (mkRat (88851) 100000)), ((mkRat (519213) 1000000), (mkRat (888553) 1000000)), ((mkRat (13083) 125000), (mkRat (46517) 250000)), ((mkRat (13083) 125000), (mkRat (98663) 250000)), ((mkRat (147583) 500000), (mkRat (599873) 1000000)), ((mkRat (123873) 1000000), (mkRat (200921) 500000)), ((mkRat (255677) 1000000), (mkRat (597789) 1000000)), ((mkRat (545069) 1000000), (mkRat (99169) 125000)), ((mkRat (12556) 15625), 1), ((mkRat (99833) 125000), (mkRat (220017) 250000)), ((mkRat (283289) 500000), (mkRat (880063) 1000000)), ((mkRat (459287) 500000), 1), ((mkRat (314671) 500000), (mkRat (856469) 1000000)), ((mkRat (400729) 1000000), (mkRat (72397) 125000))]
theorem bittt_node_rpmpmmpppmmmmppmStage1Cut12_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppmStage1CutBox11 bittt_node_rpmpmmpppmmmmppmStage1CutData12 = some bittt_node_rpmpmmpppmmmmppmStage1CutBox12 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmStage1CutData13 : List Cut := (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.updates.drop 60).take 5
def bittt_node_rpmpmmpppmmmmppmStage1CutBox13 : Box := [((mkRat (519213) 1000000), (mkRat (88851) 100000)), ((mkRat (519213) 1000000), (mkRat (88851) 100000)), ((mkRat (13083) 125000), (mkRat (46517) 250000)), ((mkRat (13083) 125000), (mkRat (394637) 1000000)), ((mkRat (147583) 500000), (mkRat (599873) 1000000)), ((mkRat (123873) 1000000), (mkRat (200921) 500000)), ((mkRat (255677) 1000000), (mkRat (149429) 250000)), ((mkRat (545069) 1000000), (mkRat (99169) 125000)), ((mkRat (12556) 15625), 1), ((mkRat (99833) 125000), (mkRat (220017) 250000)), ((mkRat (283289) 500000), (mkRat (880063) 1000000)), ((mkRat (459287) 500000), 1), ((mkRat (314671) 500000), (mkRat (856469) 1000000)), ((mkRat (400777) 1000000), (mkRat (72397) 125000))]
theorem bittt_node_rpmpmmpppmmmmppmStage1Cut13_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppmStage1CutBox12 bittt_node_rpmpmmpppmmmmppmStage1CutData13 = some bittt_node_rpmpmmpppmmmmppmStage1CutBox13 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmStage1CutData14 : List Cut := (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.updates.drop 65).take 2
def bittt_node_rpmpmmpppmmmmppmStage1CutBox14 : Box := [((mkRat (519213) 1000000), (mkRat (88851) 100000)), ((mkRat (519213) 1000000), (mkRat (88851) 100000)), ((mkRat (13083) 125000), (mkRat (46517) 250000)), ((mkRat (13083) 125000), (mkRat (394637) 1000000)), ((mkRat (147583) 500000), (mkRat (74969) 125000)), ((mkRat (123873) 1000000), (mkRat (200921) 500000)), ((mkRat (255677) 1000000), (mkRat (149429) 250000)), ((mkRat (545069) 1000000), (mkRat (99169) 125000)), ((mkRat (12556) 15625), 1), ((mkRat (99833) 125000), (mkRat (220017) 250000)), ((mkRat (283289) 500000), (mkRat (880063) 1000000)), ((mkRat (459301) 500000), 1), ((mkRat (314671) 500000), (mkRat (856469) 1000000)), ((mkRat (400777) 1000000), (mkRat (72397) 125000))]
theorem bittt_node_rpmpmmpppmmmmppmStage1Cut14_checked : fastRefineBox (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppmStage1CutBox13 bittt_node_rpmpmmpppmmmmppmStage1CutData14 = some bittt_node_rpmpmmpppmmmmppmStage1CutBox14 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmStage1Cuts_checked :
    fastRefineBox (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1.coordinate.updates = some bittt_node_rpmpmmpppmmmmppmStage1.coordinate.final := by
  let chunks := bittt_node_rpmpmmpppmmmmppmStage1CutData1 ++ (bittt_node_rpmpmmpppmmmmppmStage1CutData2 ++ (bittt_node_rpmpmmpppmmmmppmStage1CutData3 ++ (bittt_node_rpmpmmpppmmmmppmStage1CutData4 ++ (bittt_node_rpmpmmpppmmmmppmStage1CutData5 ++ (bittt_node_rpmpmmpppmmmmppmStage1CutData6 ++ (bittt_node_rpmpmmpppmmmmppmStage1CutData7 ++ (bittt_node_rpmpmmpppmmmmppmStage1CutData8 ++ (bittt_node_rpmpmmpppmmmmppmStage1CutData9 ++ (bittt_node_rpmpmmpppmmmmppmStage1CutData10 ++ (bittt_node_rpmpmmpppmmmmppmStage1CutData11 ++ (bittt_node_rpmpmmpppmmmmppmStage1CutData12 ++ (bittt_node_rpmpmmpppmmmmppmStage1CutData13 ++ (bittt_node_rpmpmmpppmmmmppmStage1CutData14)))))))))))))
  have hUpdates : chunks = bittt_node_rpmpmmpppmmmmppmStage1.coordinate.updates := by rfl
  have hFinal : bittt_node_rpmpmmpppmmmmppmStage1CutBox14 = bittt_node_rpmpmmpppmmmmppmStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppmStage1Input updates = some bittt_node_rpmpmmpppmmmmppmStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rpmpmmpppmmmmppmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rpmpmmpppmmmmppmStage1Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppmStage1Cut1_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppmStage1Cut2_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppmStage1Cut3_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppmStage1Cut4_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppmStage1Cut5_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppmStage1Cut6_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppmStage1Cut7_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppmStage1Cut8_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppmStage1Cut9_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppmStage1Cut10_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppmStage1Cut11_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppmStage1Cut12_checked (fastRefineBox_compose bittt_node_rpmpmmpppmmmmppmStage1Cut13_checked (bittt_node_rpmpmmpppmmmmppmStage1Cut14_checked)))))))))))))))

theorem bittt_node_rpmpmmpppmmmmppmStage1Coordinate_checked :
    bittt_node_rpmpmmpppmmmmppmStage1.coordinate.check .bittt bittt_node_rpmpmmpppmmmmppmStage1Input bittt_node_rpmpmmpppmmmmppmStage1Facts5 bittt_node_rpmpmmpppmmmmppmStage1Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rpmpmmpppmmmmppmStage1Factors_checked bittt_node_rpmpmmpppmmmmppmStage1Cuts_checked

theorem bittt_node_rpmpmmpppmmmmppmStage1_checked : bittt_node_rpmpmmpppmmmmppmStage1.check .bittt bittt_node_rpmpmmpppmmmmppmStage1Input (Bracket.fact (1, 6, 9) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rpmpmmpppmmmmppmStage1Signs_checked bittt_node_rpmpmmpppmmmmppmStage1Area_checked (bittt_node_rpmpmmpppmmmmppmStage1Records_eq ▸ bittt_node_rpmpmmpppmmmmppmStage1Coordinate_checked)

def bittt_node_rpmpmmpppmmmmppmEndInput : Box := [((mkRat (519213) 1000000), (mkRat (88851) 100000)), ((mkRat (519213) 1000000), (mkRat (88851) 100000)), ((mkRat (13083) 125000), (mkRat (46517) 250000)), ((mkRat (13083) 125000), (mkRat (394637) 1000000)), ((mkRat (147583) 500000), (mkRat (74969) 125000)), ((mkRat (123873) 1000000), (mkRat (200921) 500000)), ((mkRat (255677) 1000000), (mkRat (149429) 250000)), ((mkRat (545069) 1000000), (mkRat (99169) 125000)), ((mkRat (12556) 15625), 1), ((mkRat (99833) 125000), (mkRat (220017) 250000)), ((mkRat (283289) 500000), (mkRat (880063) 1000000)), ((mkRat (459301) 500000), 1), ((mkRat (314671) 500000), (mkRat (856469) 1000000)), ((mkRat (400777) 1000000), (mkRat (72397) 125000))]

def bittt_node_rpmpmmpppmmmmppmEndFacts0 : List SFact := (Bracket.fact (1, 6, 9) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt))))))))))))))))

def bittt_node_rpmpmmpppmmmmppmEndSignData1 : List SignStep := (bittt_node_rpmpmmpppmmmmppmEnd.signs.drop 0).take 8
def bittt_node_rpmpmmpppmmmmppmEndFacts1 : List SFact := bittt_node_rpmpmmpppmmmmppmEndSignData1.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmppmEndFacts0
theorem bittt_node_rpmpmmpppmmmmppmEndSigns1_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts0 bittt_node_rpmpmmpppmmmmppmEndSignData1 = some bittt_node_rpmpmmpppmmmmppmEndFacts1 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmEndSignData2 : List SignStep := (bittt_node_rpmpmmpppmmmmppmEnd.signs.drop 8).take 8
def bittt_node_rpmpmmpppmmmmppmEndFacts2 : List SFact := bittt_node_rpmpmmpppmmmmppmEndSignData2.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmppmEndFacts1
theorem bittt_node_rpmpmmpppmmmmppmEndSigns2_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts1 bittt_node_rpmpmmpppmmmmppmEndSignData2 = some bittt_node_rpmpmmpppmmmmppmEndFacts2 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmEndSignData3 : List SignStep := (bittt_node_rpmpmmpppmmmmppmEnd.signs.drop 16).take 8
def bittt_node_rpmpmmpppmmmmppmEndFacts3 : List SFact := bittt_node_rpmpmmpppmmmmppmEndSignData3.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmppmEndFacts2
theorem bittt_node_rpmpmmpppmmmmppmEndSigns3_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts2 bittt_node_rpmpmmpppmmmmppmEndSignData3 = some bittt_node_rpmpmmpppmmmmppmEndFacts3 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmEndSignData4 : List SignStep := (bittt_node_rpmpmmpppmmmmppmEnd.signs.drop 24).take 8
def bittt_node_rpmpmmpppmmmmppmEndFacts4 : List SFact := bittt_node_rpmpmmpppmmmmppmEndSignData4.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmppmEndFacts3
theorem bittt_node_rpmpmmpppmmmmppmEndSigns4_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts3 bittt_node_rpmpmmpppmmmmppmEndSignData4 = some bittt_node_rpmpmmpppmmmmppmEndFacts4 := by
  decide +kernel

def bittt_node_rpmpmmpppmmmmppmEndSignData5 : List SignStep := (bittt_node_rpmpmmpppmmmmppmEnd.signs.drop 32).take 7
def bittt_node_rpmpmmpppmmmmppmEndFacts5 : List SFact := bittt_node_rpmpmmpppmmmmppmEndSignData5.reverse.flatMap SignStep.facts ++ bittt_node_rpmpmmpppmmmmppmEndFacts4
theorem bittt_node_rpmpmmpppmmmmppmEndSigns5_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts4 bittt_node_rpmpmmpppmmmmppmEndSignData5 = some bittt_node_rpmpmmpppmmmmppmEndFacts5 := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmEndSigns_checked :
    replaySigns .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts0 bittt_node_rpmpmmpppmmmmppmEnd.signs = some bittt_node_rpmpmmpppmmmmppmEndFacts5 := by
  let chunks := bittt_node_rpmpmmpppmmmmppmEndSignData1 ++ (bittt_node_rpmpmmpppmmmmppmEndSignData2 ++ (bittt_node_rpmpmmpppmmmmppmEndSignData3 ++ (bittt_node_rpmpmmpppmmmmppmEndSignData4 ++ (bittt_node_rpmpmmpppmmmmppmEndSignData5))))
  have hSteps : chunks = bittt_node_rpmpmmpppmmmmppmEnd.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts0 steps = some bittt_node_rpmpmmpppmmmmppmEndFacts5)
    hSteps (replaySigns_compose bittt_node_rpmpmmpppmmmmppmEndSigns1_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmppmEndSigns2_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmppmEndSigns3_checked (replaySigns_compose bittt_node_rpmpmmpppmmmmppmEndSigns4_checked (bittt_node_rpmpmmpppmmmmppmEndSigns5_checked)))))

theorem bittt_node_rpmpmmpppmmmmppmEndSeeds0_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmEnd.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmEndSeeds1_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmEnd.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmEndSeeds2_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmEnd.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmEndSeeds3_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmEnd.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmEndSeeds4_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmEnd.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmEndSeeds5_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmEnd.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmEndSeeds6_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmEnd.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmEndSeeds7_checked :
    (listSlice bittt_node_rpmpmmpppmmmmppmEnd.area.seeds (56,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmEndSeeds_checked : bittt_node_rpmpmmpppmmmmppmEnd.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmppmEndSeeds0_checked, bittt_node_rpmpmmpppmmmmppmEndSeeds1_checked, bittt_node_rpmpmmpppmmmmppmEndSeeds2_checked, bittt_node_rpmpmmpppmmmmppmEndSeeds3_checked, bittt_node_rpmpmmpppmmmmppmEndSeeds4_checked, bittt_node_rpmpmmpppmmmmppmEndSeeds5_checked, bittt_node_rpmpmmpppmmmmppmEndSeeds6_checked, bittt_node_rpmpmmpppmmmmppmEndSeeds7_checked]

def bittt_node_rpmpmmpppmmmmppmEndRecords : Array Endpoint := #[⟨13, true, ((mkRat (519213) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (1629809607) 3906250000))⟩,
    ⟨19, true, ((mkRat (163381273923) 500000000000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨25, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (231642670671) 250000000000))⟩,
    ⟨35, true, ((mkRat (93) 1000))⟩,
    ⟨36, true, ((mkRat (27115823707) 62500000000))⟩,
    ⟨37, true, ((mkRat (347) 500))⟩,
    ⟨38, true, ((mkRat (188712609429) 250000000000))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨47, true, ((mkRat (114069151171) 250000000000))⟩,
    ⟨49, true, ((mkRat (50097215111) 125000000000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (15088206801) 100000000000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨137, true, ((mkRat (347) 500))⟩,
    ⟨138, true, ((mkRat (347) 500))⟩,
    ⟨139, true, ((mkRat (93) 1000))⟩,
    ⟨146, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (279) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨169, true, ((mkRat (93) 1000))⟩,
    ⟨178, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (279) 1000))⟩,
    ⟨235, true, ((mkRat (93) 1000))⟩,
    ⟨239, true, ((mkRat (93) 1000))⟩,
    ⟨345, true, ((mkRat (279) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨456, true, ((mkRat (93) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨13, false, ((mkRat (88851) 100000))⟩,
    ⟨18, false, ((mkRat (78194477613) 100000000000))⟩,
    ⟨23, false, ((mkRat (4133081967) 25000000000))⟩,
    ⟨24, false, ((mkRat (88851) 100000))⟩,
    ⟨27, false, ((mkRat (19548730467) 25000000000))⟩,
    ⟨34, false, ((mkRat (15453835111) 15625000000))⟩,
    ⟨38, false, ((mkRat (58793730013) 62500000000))⟩,
    ⟨39, false, ((mkRat (32081659307) 62500000000))⟩,
    ⟨48, false, ((mkRat (48994902517) 62500000000))⟩,
    ⟨49, false, ((mkRat (101815259509) 125000000000))⟩,
    ⟨134, false, ((mkRat (644383373713) 1000000000000))⟩,
    ⟨137, false, ((mkRat (193851) 250000))⟩,
    ⟨138, false, ((mkRat (845616236587) 1000000000000))⟩,
    ⟨149, false, ((mkRat (91703677767) 200000000000))⟩,
    ⟨179, false, ((mkRat (120605023709) 250000000000))⟩,
    ⟨237, false, ((mkRat (98340461793) 250000000000))⟩,
    ⟨345, false, ((mkRat (39335773113) 62500000000))⟩,
    ⟨347, false, ((mkRat (21695222367) 31250000000))⟩,
    ⟨367, false, ((mkRat (144287757873) 250000000000))⟩,
    ⟨359, false, ((mkRat (327307) 1000000))⟩,
    ⟨146, false, ((mkRat (272519) 1000000))⟩,
    ⟨15, true, ((mkRat (19159) 125000))⟩,
    ⟨45, true, ((mkRat (120243) 500000))⟩,
    ⟨57, true, ((mkRat (142587) 1000000))⟩,
    ⟨16, true, ((mkRat (5737) 40000))⟩,
    ⟨147, true, ((mkRat (107009) 1000000))⟩,
    ⟨168, true, ((mkRat (9439) 100000))⟩,
    ⟨136, true, ((mkRat (37929) 250000))⟩,
    ⟨347, true, ((mkRat (59487) 200000))⟩,
    ⟨348, true, ((mkRat (76159) 250000))⟩,
    ⟨379, true, ((mkRat (96193) 1000000))⟩,
    ⟨139, true, ((mkRat (68557) 500000))⟩,
    ⟨134, true, ((mkRat (163999) 500000))⟩,
    ⟨46, true, ((mkRat (172451) 1000000))⟩,
    ⟨78, true, ((mkRat (19261) 125000))⟩,
    ⟨178, true, ((mkRat (107301) 1000000))⟩,
    ⟨58, true, ((mkRat (15887) 100000))⟩,
    ⟨135, true, ((mkRat (6387) 40000))⟩,
    ⟨356, true, ((mkRat (70749) 500000))⟩,
    ⟨67, true, ((mkRat (161073) 1000000))⟩,
    ⟨136, true, ((mkRat (19253) 125000))⟩,
    ⟨245, true, ((mkRat (141049) 1000000))⟩,
    ⟨257, true, ((mkRat (23619) 125000))⟩,
    ⟨89, true, ((mkRat (185571) 1000000))⟩,
    ⟨679, true, ((mkRat (19323) 200000))⟩,
    ⟨489, true, ((mkRat (68797) 500000))⟩,
    ⟨69, true, ((mkRat (222083) 1000000))⟩,
    ⟨49, true, ((mkRat (63283) 125000))⟩,
    ⟨367, false, ((mkRat (26419) 50000))⟩,
    ⟨179, true, ((mkRat (56523) 200000))⟩,
    ⟨345, true, ((mkRat (163749) 500000))⟩,
    ⟨348, true, ((mkRat (161797) 500000))⟩,
    ⟨39, true, ((mkRat (70919) 250000))⟩,
    ⟨147, true, ((mkRat (14743) 100000))⟩,
    ⟨679, true, ((mkRat (115551) 1000000))⟩,
    ⟨359, true, ((mkRat (123269) 1000000))⟩,
    ⟨26, false, ((mkRat (169717) 250000))⟩,
    ⟨379, true, ((mkRat (19331) 200000))⟩,
    ⟨45, true, ((mkRat (129799) 500000))⟩,
    ⟨345, false, ((mkRat (613809) 1000000))⟩,
    ⟨678, true, ((mkRat (49987) 500000))⟩,
    ⟨259, true, ((mkRat (109967) 1000000))⟩,
    ⟨489, true, ((mkRat (35409) 200000))⟩,
    ⟨36, true, ((mkRat (92369) 200000))⟩,
    ⟨56, true, ((mkRat (27803) 200000))⟩,
    ⟨356, true, ((mkRat (43019) 250000))⟩,
    ⟨136, true, ((mkRat (8011) 50000))⟩,
    ⟨256, true, ((mkRat (7173) 62500))⟩,
    ⟨16, true, ((mkRat (41677) 250000))⟩,
    ⟨46, true, ((mkRat (179719) 1000000))⟩,
    ⟨139, true, ((mkRat (151459) 1000000))⟩,
    ⟨259, true, ((mkRat (11387) 100000))⟩,
    ⟨127, true, ((mkRat (568861) 1000000))⟩,
    ⟨17, true, ((mkRat (420781) 1000000))⟩,
    ⟨39, true, ((mkRat (309269) 1000000))⟩,
    ⟨134, true, ((mkRat (17311) 50000))⟩,
    ⟨367, false, ((mkRat (65273) 125000))⟩,
    ⟨179, true, ((mkRat (301551) 1000000))⟩,
    ⟨348, true, ((mkRat (72609) 200000))⟩,
    ⟨168, true, ((mkRat (105407) 1000000))⟩,
    ⟨136, true, ((mkRat (32597) 200000))⟩,
    ⟨139, true, ((mkRat (78541) 500000))⟩,
    ⟨379, true, ((mkRat (19837) 200000))⟩,
    ⟨78, true, ((mkRat (32311) 200000))⟩,
    ⟨178, true, ((mkRat (28179) 250000))⟩,
    ⟨67, true, ((mkRat (10553) 62500))⟩,
    ⟨257, true, ((mkRat (47331) 250000))⟩,
    ⟨17, true, ((mkRat (107139) 250000))⟩,
    ⟨367, false, ((mkRat (519419) 1000000))⟩,
    ⟨679, true, ((mkRat (117803) 1000000))⟩,
    ⟨359, true, ((mkRat (129561) 1000000))⟩,
    ⟨26, false, ((mkRat (336777) 500000))⟩,
    ⟨678, true, ((mkRat (100827) 1000000))⟩,
    ⟨489, true, ((mkRat (198019) 1000000))⟩,
    ⟨136, true, ((mkRat (164069) 1000000))⟩,
    ⟨256, true, ((mkRat (14449) 125000))⟩,
    ⟨259, true, ((mkRat (358) 3125))⟩,
    ⟨39, true, ((mkRat (315561) 1000000))⟩,
    ⟨134, true, ((mkRat (350069) 1000000))⟩,
    ⟨367, false, ((mkRat (103667) 200000))⟩,
    ⟨179, true, ((mkRat (303803) 1000000))⟩,
    ⟨348, true, ((mkRat (384019) 1000000))⟩,
    ⟨168, true, ((mkRat (53543) 500000))⟩,
    ⟨139, true, ((mkRat (160513) 1000000))⟩,
    ⟨379, true, ((mkRat (99807) 1000000))⟩,
    ⟨78, true, ((mkRat (41323) 250000))⟩,
    ⟨67, true, ((mkRat (2661) 15625))⟩,
    ⟨257, true, ((mkRat (95069) 500000))⟩,
    ⟨17, true, ((mkRat (107503) 250000))⟩,
    ⟨679, true, ((mkRat (118071) 1000000))⟩,
    ⟨359, true, ((mkRat (65597) 500000))⟩,
    ⟨678, true, ((mkRat (50627) 500000))⟩,
    ⟨489, true, ((mkRat (207021) 1000000))⟩,
    ⟨136, true, ((mkRat (164731) 1000000))⟩,
    ⟨256, true, ((mkRat (57941) 500000))⟩,
    ⟨259, true, ((mkRat (57417) 500000))⟩,
    ⟨39, true, ((mkRat (158597) 500000))⟩,
    ⟨134, true, ((mkRat (350731) 1000000))⟩,
    ⟨367, false, ((mkRat (517673) 1000000))⟩,
    ⟨179, true, ((mkRat (304071) 1000000))⟩,
    ⟨348, true, ((mkRat (393021) 1000000))⟩,
    ⟨168, true, ((mkRat (53591) 500000))⟩,
    ⟨139, true, ((mkRat (161303) 1000000))⟩,
    ⟨379, true, ((mkRat (99969) 1000000))⟩,
    ⟨78, true, ((mkRat (166337) 1000000))⟩,
    ⟨67, true, ((mkRat (170899) 1000000))⟩,
    ⟨257, true, ((mkRat (19029) 100000))⟩,
    ⟨17, true, ((mkRat (430607) 1000000))⟩,
    ⟨679, true, ((mkRat (118103) 1000000))⟩,
    ⟨359, true, ((mkRat (131571) 1000000))⟩,
    ⟨678, true, ((mkRat (101373) 1000000))⟩,
    ⟨489, true, ((mkRat (210651) 1000000))⟩,
    ⟨136, true, ((mkRat (164883) 1000000))⟩,
    ⟨256, true, ((mkRat (28991) 250000))⟩,
    ⟨259, true, ((mkRat (3591) 31250))⟩,
    ⟨39, true, ((mkRat (317571) 1000000))⟩,
    ⟨134, true, ((mkRat (350883) 1000000))⟩,
    ⟨367, false, ((mkRat (517521) 1000000))⟩,
    ⟨179, true, ((mkRat (304103) 1000000))⟩,
    ⟨348, true, ((mkRat (396651) 1000000))⟩,
    ⟨168, true, ((mkRat (26801) 250000))⟩,
    ⟨139, true, ((mkRat (80743) 500000))⟩,
    ⟨379, true, ((mkRat (50003) 500000))⟩,
    ⟨78, true, ((mkRat (166653) 1000000))⟩,
    ⟨67, true, ((mkRat (171063) 1000000))⟩,
    ⟨257, true, ((mkRat (11897) 62500))⟩,
    ⟨17, true, ((mkRat (430771) 1000000))⟩,
    ⟨679, true, ((mkRat (118107) 1000000))⟩,
    ⟨359, true, ((mkRat (131663) 1000000))⟩,
    ⟨678, true, ((mkRat (101409) 1000000))⟩,
    ⟨489, true, ((mkRat (212087) 1000000))⟩,
    ⟨136, true, ((mkRat (82459) 500000))⟩,
    ⟨256, true, ((mkRat (115991) 1000000))⟩,
    ⟨259, true, ((mkRat (114937) 1000000))⟩,
    ⟨39, true, ((mkRat (317663) 1000000))⟩,
    ⟨134, true, ((mkRat (175459) 500000))⟩,
    ⟨367, false, ((mkRat (258743) 500000))⟩,
    ⟨179, true, ((mkRat (304107) 1000000))⟩,
    ⟨348, true, ((mkRat (398087) 1000000))⟩,
    ⟨139, true, ((mkRat (161529) 1000000))⟩,
    ⟨379, true, ((mkRat (20003) 200000))⟩,
    ⟨78, true, ((mkRat (83371) 500000))⟩,
    ⟨67, true, ((mkRat (17111) 100000))⟩,
    ⟨257, true, ((mkRat (19037) 100000))⟩,
    ⟨17, true, ((mkRat (215409) 500000))⟩,
    ⟨359, true, ((mkRat (16461) 125000))⟩,
    ⟨678, true, ((mkRat (101419) 1000000))⟩,
    ⟨489, true, ((mkRat (53163) 250000))⟩,
    ⟨136, true, ((mkRat (164927) 1000000))⟩,
    ⟨256, true, ((mkRat (115999) 1000000))⟩,
    ⟨259, true, ((mkRat (114943) 1000000))⟩,
    ⟨39, true, ((mkRat (39711) 125000))⟩,
    ⟨134, true, ((mkRat (350927) 1000000))⟩,
    ⟨367, false, ((mkRat (517477) 1000000))⟩,
    ⟨348, true, ((mkRat (99663) 250000))⟩,
    ⟨168, true, ((mkRat (107211) 1000000))⟩,
    ⟨139, true, ((mkRat (161541) 1000000))⟩,
    ⟨379, true, ((mkRat (50009) 500000))⟩,
    ⟨78, true, ((mkRat (83383) 500000))⟩,
    ⟨67, true, ((mkRat (85561) 500000))⟩,
    ⟨257, true, ((mkRat (95187) 500000))⟩,
    ⟨17, true, ((mkRat (43083) 100000))⟩,
    ⟨18, true, ((mkRat (366919) 1000000))⟩,
    ⟨367, true, ((mkRat (2489) 8000))⟩,
    ⟨359, true, ((mkRat (26339) 200000))⟩,
    ⟨678, true, ((mkRat (50711) 500000))⟩,
    ⟨489, true, ((mkRat (106437) 500000))⟩,
    ⟨136, true, ((mkRat (164929) 1000000))⟩,
    ⟨256, true, ((mkRat (116001) 1000000))⟩,
    ⟨259, true, ((mkRat (22989) 200000))⟩,
    ⟨39, true, ((mkRat (63539) 200000))⟩,
    ⟨134, true, ((mkRat (350929) 1000000))⟩,
    ⟨367, false, ((mkRat (20699) 40000))⟩,
    ⟨348, true, ((mkRat (199437) 500000))⟩,
    ⟨139, true, ((mkRat (20193) 125000))⟩,
    ⟨78, true, ((mkRat (166773) 1000000))⟩,
    ⟨67, true, ((mkRat (85563) 500000))⟩,
    ⟨257, true, ((mkRat (23797) 125000))⟩,
    ⟨359, true, ((mkRat (131697) 1000000))⟩,
    ⟨678, true, ((mkRat (101423) 1000000))⟩,
    ⟨489, true, ((mkRat (212961) 1000000))⟩,
    ⟨136, true, ((mkRat (16493) 100000))⟩,
    ⟨256, true, ((mkRat (58001) 500000))⟩,
    ⟨259, true, ((mkRat (57473) 500000))⟩,
    ⟨29, true, ((mkRat (150473) 500000))⟩,
    ⟨39, true, ((mkRat (317697) 1000000))⟩,
    ⟨134, true, ((mkRat (35093) 100000))⟩,
    ⟨367, false, ((mkRat (258737) 500000))⟩,
    ⟨348, true, ((mkRat (398961) 1000000))⟩,
    ⟨139, true, ((mkRat (32309) 200000))⟩,
    ⟨78, true, ((mkRat (20847) 125000))⟩,
    ⟨67, true, ((mkRat (171127) 1000000))⟩,
    ⟨17, true, ((mkRat (86167) 200000))⟩,
    ⟨359, true, ((mkRat (65849) 500000))⟩,
    ⟨468, true, ((mkRat (4053) 31250))⟩,
    ⟨489, true, ((mkRat (42599) 200000))⟩,
    ⟨39, true, ((mkRat (158849) 500000))⟩,
    ⟨48, true, ((mkRat (80483) 200000))⟩,
    ⟨348, true, ((mkRat (79799) 200000))⟩,
    ⟨379, true, ((mkRat (100019) 1000000))⟩,
    ⟨479, true, ((mkRat (48271) 250000))⟩,
    ⟨139, false, ((mkRat (185639) 500000))⟩]
theorem bittt_node_rpmpmmpppmmmmppmEndRecords_eq : bittt_node_rpmpmmpppmmmmppmEndRecords = bittt_node_rpmpmmpppmmmmppmEnd.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rpmpmmpppmmmmppmEndArea0_checked :
    bittt_node_rpmpmmpppmmmmppmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts5 bittt_node_rpmpmmpppmmmmppmEndRecords (0,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmEndArea1_checked :
    bittt_node_rpmpmmpppmmmmppmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts5 bittt_node_rpmpmmpppmmmmppmEndRecords (12,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmEndArea2_checked :
    bittt_node_rpmpmmpppmmmmppmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts5 bittt_node_rpmpmmpppmmmmppmEndRecords (24,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmEndArea3_checked :
    bittt_node_rpmpmmpppmmmmppmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts5 bittt_node_rpmpmmpppmmmmppmEndRecords (36,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmEndArea4_checked :
    bittt_node_rpmpmmpppmmmmppmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts5 bittt_node_rpmpmmpppmmmmppmEndRecords (48,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmEndArea5_checked :
    bittt_node_rpmpmmpppmmmmppmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts5 bittt_node_rpmpmmpppmmmmppmEndRecords (60,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmEndArea6_checked :
    bittt_node_rpmpmmpppmmmmppmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts5 bittt_node_rpmpmmpppmmmmppmEndRecords (72,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmEndArea7_checked :
    bittt_node_rpmpmmpppmmmmppmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts5 bittt_node_rpmpmmpppmmmmppmEndRecords (84,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmEndArea8_checked :
    bittt_node_rpmpmmpppmmmmppmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts5 bittt_node_rpmpmmpppmmmmppmEndRecords (96,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmEndArea9_checked :
    bittt_node_rpmpmmpppmmmmppmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts5 bittt_node_rpmpmmpppmmmmppmEndRecords (108,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmEndArea10_checked :
    bittt_node_rpmpmmpppmmmmppmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts5 bittt_node_rpmpmmpppmmmmppmEndRecords (120,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmEndArea11_checked :
    bittt_node_rpmpmmpppmmmmppmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts5 bittt_node_rpmpmmpppmmmmppmEndRecords (132,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmEndArea12_checked :
    bittt_node_rpmpmmpppmmmmppmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts5 bittt_node_rpmpmmpppmmmmppmEndRecords (144,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmEndArea13_checked :
    bittt_node_rpmpmmpppmmmmppmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts5 bittt_node_rpmpmmpppmmmmppmEndRecords (156,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmEndArea14_checked :
    bittt_node_rpmpmmpppmmmmppmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts5 bittt_node_rpmpmmpppmmmmppmEndRecords (168,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmEndArea15_checked :
    bittt_node_rpmpmmpppmmmmppmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts5 bittt_node_rpmpmmpppmmmmppmEndRecords (180,12) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmEndArea16_checked :
    bittt_node_rpmpmmpppmmmmppmEnd.area.checkSlice .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts5 bittt_node_rpmpmmpppmmmmppmEndRecords (192,11) = true := by
  decide +kernel

theorem bittt_node_rpmpmmpppmmmmppmEndArea_checked :
    bittt_node_rpmpmmpppmmmmppmEnd.area.check .bittt bittt_node_rpmpmmpppmmmmppmEndInput bittt_node_rpmpmmpppmmmmppmEndFacts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rpmpmmpppmmmmppmEndRecords [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 12), (132, 12), (144, 12), (156, 12), (168, 12), (180, 12), (192, 11)] bittt_node_rpmpmmpppmmmmppmEndRecords_eq (by decide +kernel) bittt_node_rpmpmmpppmmmmppmEndSeeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rpmpmmpppmmmmppmEndArea0_checked, bittt_node_rpmpmmpppmmmmppmEndArea1_checked, bittt_node_rpmpmmpppmmmmppmEndArea2_checked, bittt_node_rpmpmmpppmmmmppmEndArea3_checked, bittt_node_rpmpmmpppmmmmppmEndArea4_checked, bittt_node_rpmpmmpppmmmmppmEndArea5_checked, bittt_node_rpmpmmpppmmmmppmEndArea6_checked, bittt_node_rpmpmmpppmmmmppmEndArea7_checked, bittt_node_rpmpmmpppmmmmppmEndArea8_checked, bittt_node_rpmpmmpppmmmmppmEndArea9_checked, bittt_node_rpmpmmpppmmmmppmEndArea10_checked, bittt_node_rpmpmmpppmmmmppmEndArea11_checked, bittt_node_rpmpmmpppmmmmppmEndArea12_checked, bittt_node_rpmpmmpppmmmmppmEndArea13_checked, bittt_node_rpmpmmpppmmmmppmEndArea14_checked, bittt_node_rpmpmmpppmmmmppmEndArea15_checked, bittt_node_rpmpmmpppmmmmppmEndArea16_checked]

theorem bittt_node_rpmpmmpppmmmmppmEnd_checked : bittt_node_rpmpmmpppmmmmppmEnd.check .bittt bittt_node_rpmpmmpppmmmmppmEndInput (Bracket.fact (1, 6, 9) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))) = true := by
  apply WeightedLeaf.check_of_parts bittt_node_rpmpmmpppmmmmppmEndSigns_checked bittt_node_rpmpmmpppmmmmppmEndArea_checked
  rw [← bittt_node_rpmpmmpppmmmmppmEndRecords_eq]
  decide +kernel

def bittt_node_rpmpmmpppmmmmppm : Branch :=
  .refine bittt_node_rpmpmmpppmmmmppmStage0 (.refine bittt_node_rpmpmmpppmmmmppmStage1 (.weighted bittt_node_rpmpmmpppmmmmppmEnd))

theorem bittt_node_rpmpmmpppmmmmppm_checked : bittt_node_rpmpmmpppmmmmppm.check .bittt [((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (62459) 125000), (mkRat (11139) 12500)), ((mkRat (104357) 1000000), (mkRat (93061) 500000)), ((mkRat (104357) 1000000), (mkRat (98711) 250000)), ((mkRat (122121) 500000), (mkRat (75527) 125000)), ((mkRat (29621) 250000), (mkRat (24903) 50000)), ((mkRat (2423) 10000), (mkRat (621027) 1000000)), ((mkRat (366619) 1000000), (mkRat (159093) 200000)), ((mkRat (198291) 250000), 1), ((mkRat (798357) 1000000), (mkRat (440061) 500000)), ((mkRat (8837) 15625), (mkRat (880119) 1000000)), ((mkRat (918239) 1000000), 1), ((mkRat (491833) 1000000), (mkRat (214997) 250000)), ((mkRat (374679) 1000000), (mkRat (731593) 1000000))] (Bracket.fact (1, 6, 9) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))) = true := by
  change bittt_node_rpmpmmpppmmmmppmStage0.check .bittt bittt_node_rpmpmmpppmmmmppmStage0Input (Bracket.fact (1, 6, 9) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))) && (bittt_node_rpmpmmpppmmmmppmStage1.check .bittt bittt_node_rpmpmmpppmmmmppmStage1Input (Bracket.fact (1, 6, 9) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))) && (bittt_node_rpmpmmpppmmmmppmEnd.check .bittt bittt_node_rpmpmmpppmmmmppmEndInput (Bracket.fact (1, 6, 9) false :: (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 7, 9) false :: (Bracket.fact (0, 6, 9) false :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (Bracket.fact (0, 5, 9) true :: (Bracket.fact (0, 5, 7) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (9, 5, 6) false :: (Bracket.fact (8, 5, 6) false :: (Bracket.fact (4, 5, 6) true :: (Bracket.fact (3, 5, 6) false :: (Bracket.fact (0, 5, 6) true :: (initial .bittt)))))))))))))))))) = true
  rw [bittt_node_rpmpmmpppmmmmppmStage0_checked, bittt_node_rpmpmmpppmmmmppmStage1_checked, bittt_node_rpmpmmpppmmmmppmEnd_checked] <;> decide +kernel

end Heilbronn.Ten.OneCorner.TopTriple
