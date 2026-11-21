module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmpppmmmmpppmm in the bittt table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def bittt_node_rmpppmmmmpppmmStage0 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (-1938775093) 45350000000)),
    .box (0, 4, 9) false ((mkRat (3196277347) 226750000000)),
    .box (1, 5, 8) true ((mkRat (40225253187) 500000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .support ⟨(6, 7, 8), [], 1, ((1, 6, 8), true)⟩ 4 1 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true)],
   ⟨[(.cost (0, 1, 3) false [5, 6], ((mkRat (347) 500))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 1, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 1, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (302993) 1000000))),
    (.floor (0, 3, 4) true, ((mkRat (43089182499) 51415562500))),
    (.cost (0, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (0, 3, 7) true [6], ((mkRat (279) 1000))),
    (.cost (0, 3, 8) true [6, 9], ((mkRat (347) 500))),
    (.cost (0, 3, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (0, 4, 7) false [5, 9], ((mkRat (347) 500))),
    (.cost (0, 4, 8) false [5], ((mkRat (279) 1000))),
    (.cost (0, 4, 9) false [5], ((mkRat (279) 1000))),
    (.cost (0, 5, 6) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 5, 9) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 2, 3) true [6], ((mkRat (279) 1000))),
    (.cost (1, 2, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 2, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 3, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 3, 8) true [9], ((mkRat (279) 1000))),
    (.cost (1, 4, 5) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 8) false [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 5, 9) true [], ((mkRat (93) 1000))),
    (.cost (1, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (2, 3, 5) true [6], ((mkRat (279) 1000))),
    (.cost (2, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 8) false [9], ((mkRat (279) 1000))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 5, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 6, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 9) true [], ((mkRat (93) 1000))),
    (.cost (3, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 7, 9) false [], ((mkRat (93) 1000))),
    (.cost (5, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 9) true [], ((mkRat (93) 1000))),
    (.cap (0, 1, 2) false .unit, (1)),
    (.cap (0, 1, 3) false .unit, (1)),
    (.cap (0, 1, 8) false .box, ((mkRat (441077) 500000))),
    (.cap (0, 2, 4) true .unit, (1)),
    (.cap (0, 3, 4) true .box, ((mkRat (991351) 1000000))),
    (.cap (0, 3, 5) true .box, ((mkRat (387929837) 500000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (962743549) 1000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (101768399) 125000000))),
    (.cap (1, 2, 3) true .box, ((mkRat (185694145507) 226750000000))),
    (.cap (1, 2, 7) true .box, ((mkRat (12053691311) 12500000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (19729) 25000))),
    (.cap (3, 4, 7) false .box, ((mkRat (17894203) 25000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (357881339) 500000000))),
    (.cap (3, 5, 8) false .box, ((mkRat (193735511083) 250000000000)))], #[⟨.relation (.fan (0, 3, 4) 5), [50, 8, 13], ⟨areaIndex (3, 4, 5), false, ((mkRat (619351) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 5⟩), [5, 13, 6, 8, 50], ⟨areaIndex (0, 2, 5), true, ((mkRat (93997) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨1, 0, 3, 4, 8⟩), [25, 1, 27, 0, 48], ⟨areaIndex (1, 3, 4), true, ((mkRat (102577) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 4, 5⟩), [62, 8, 24, 7, 47], ⟨areaIndex (3, 4, 5), true, ((mkRat (53279) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 1, 5, 6⟩), [38, 0, 24, 9, 51], ⟨areaIndex (1, 3, 6), true, ((mkRat (18867) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨3, 0, 4, 5, 6⟩), [63, 9, 38, 7, 51], ⟨areaIndex (3, 4, 6), true, ((mkRat (28307) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [36, 1, 27, 7, 53], ⟨areaIndex (1, 3, 4), true, ((mkRat (127601) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [21, 13, 32, 1, 22, 7, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (129833) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [66, 20, 37, 3, 28, 10, 52], ⟨areaIndex (1, 3, 9), true, ((mkRat (26579) 250000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 7), [35, 2, 14, 67, 10, 26, 50], ⟨areaIndex (1, 5, 7), true, ((mkRat (35809) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [66, 61, 7, 22, 1, 32, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (2897) 25000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [66, 17, 7, 29, 1, 38, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (19691) 200000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 6)), [64, 9, 47], ⟨areaIndex (0, 1, 6), false, ((mkRat (162533) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 6)), [65, 50, 9], ⟨areaIndex (0, 4, 6), false, ((mkRat (785123) 1000000))⟩⟩,
    ⟨.relation (.affine (1, 2, 3, 6)), [33, 23, 64], ⟨areaIndex (1, 2, 3), true, ((mkRat (56067) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 67, 8, 2, 15, 27, 36], ⟨areaIndex (4, 5, 8), true, ((mkRat (67223) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 9, true⟩, [47, 67, 8, 2, 16, 28, 37], ⟨areaIndex (4, 5, 9), true, ((mkRat (29287) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [72, 29, 17, 2, 7, 66, 65], ⟨areaIndex (3, 4, 5), true, ((mkRat (197821) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [50, 77, 13, 8, 50], ⟨areaIndex (0, 3, 5), false, ((mkRat (70053) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [78, 38, 17, 9, 0, 67], ⟨areaIndex (1, 3, 6), true, ((mkRat (109369) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [78, 38, 17, 9, 4, 68, 30], ⟨areaIndex (1, 6, 9), true, ((mkRat (5973) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [78, 38, 17, 9, 7, 77], ⟨areaIndex (3, 4, 6), true, ((mkRat (137519) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [78, 38, 17, 9, 16, 37, 76], ⟨areaIndex (4, 6, 9), true, ((mkRat (60449) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 4), 5, 3, 9, false⟩, [73, 71, 17, 13, 12, 37, 39], ⟨areaIndex (3, 5, 9), true, ((mkRat (29081) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 2, 3), 6, 1, 7, false⟩, [54, 33, 79, 23, 55, 56], ⟨areaIndex (1, 6, 7), false, ((mkRat (8349) 10000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [56, 40, 31, 68, 27, 36, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (114919) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [84, 45, 31, 80, 74, 33, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (113867) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 9, 1, 5, false⟩, [57, 43, 40, 37, 67, 26, 69], ⟨areaIndex (1, 5, 9), true, ((mkRat (13039) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [59, 44, 41, 83, 66, 26, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (1518) 15625))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [47, 79, 9], ⟨areaIndex (0, 1, 6), false, ((mkRat (797631) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [87, 2, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (36289) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [75, 13, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (160223) 500000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [76, 13, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (75787) 250000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [33, 23, 79], ⟨areaIndex (1, 2, 3), true, ((mkRat (295369) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 41, 85], ⟨areaIndex (3, 4, 8), true, ((mkRat (300919) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [94, 1, 27, 7, 53], ⟨areaIndex (1, 3, 4), true, ((mkRat (26021) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [32, 13, 70, 8, 60], ⟨areaIndex (0, 2, 5), true, ((mkRat (47047) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [93, 13, 32, 1, 22, 7, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (26271) 200000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [95, 20, 37, 3, 88, 10, 52], ⟨areaIndex (1, 3, 9), true, ((mkRat (53881) 500000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [94, 2, 91, 97, 11, 26, 50], ⟨areaIndex (1, 5, 8), true, ((mkRat (67897) 500000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [95, 96, 7, 22, 1, 32, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (3629) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [46, 22, 96, 2, 12, 98, 86], ⟨areaIndex (3, 5, 9), true, ((mkRat (62127) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 1), 5, 4, 8, true⟩, [47, 97, 8, 2, 91, 27, 94], ⟨areaIndex (4, 5, 8), true, ((mkRat (35553) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [89, 29, 17, 2, 7, 95, 81], ⟨areaIndex (3, 4, 5), true, ((mkRat (213513) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [89, 29, 17, 2, 92, 88, 82], ⟨areaIndex (4, 5, 9), true, ((mkRat (61969) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [50, 103, 13, 8, 50], ⟨areaIndex (0, 3, 5), false, ((mkRat (342419) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [105, 38, 17, 9, 0, 97], ⟨areaIndex (1, 3, 6), true, ((mkRat (56041) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [105, 38, 17, 9, 90, 98, 87], ⟨areaIndex (1, 6, 9), true, ((mkRat (130039) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [105, 38, 17, 9, 7, 103], ⟨areaIndex (3, 4, 6), true, ((mkRat (142801) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [105, 38, 17, 9, 92, 37, 104], ⟨areaIndex (4, 6, 9), true, ((mkRat (125739) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [56, 40, 31, 98, 27, 94, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (58751) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [84, 45, 31, 107, 93, 33, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (57771) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [58, 110, 41, 37, 97, 26, 99], ⟨areaIndex (1, 5, 9), true, ((mkRat (13107) 125000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [59, 44, 41, 101, 95, 26, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (24363) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [47, 106, 9], ⟨areaIndex (0, 1, 6), false, ((mkRat (397459) 500000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [112, 2, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (36357) 125000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 5), [102, 13, 18], ⟨areaIndex (0, 4, 8), true, ((mkRat (82053) 250000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [104, 13, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (154969) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [33, 23, 106], ⟨areaIndex (1, 2, 3), true, ((mkRat (149041) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 41, 110], ⟨areaIndex (3, 4, 8), true, ((mkRat (151751) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [119, 1, 27, 7, 53], ⟨areaIndex (1, 3, 4), true, ((mkRat (163) 1250))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [32, 13, 100, 8, 60], ⟨areaIndex (0, 2, 5), true, ((mkRat (47103) 500000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [118, 13, 32, 1, 22, 7, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (131607) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [120, 20, 37, 3, 113, 10, 52], ⟨areaIndex (1, 3, 9), true, ((mkRat (107877) 1000000))⟩⟩,
    ⟨.relation (.six 1 5 0 3 4 8), [119, 2, 116, 122, 11, 26, 50], ⟨areaIndex (1, 5, 8), true, ((mkRat (34287) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [120, 121, 7, 22, 1, 32, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (11617) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [46, 22, 121, 2, 12, 123, 111], ⟨areaIndex (3, 5, 9), true, ((mkRat (15563) 125000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [114, 29, 17, 2, 7, 120, 108], ⟨areaIndex (3, 4, 5), true, ((mkRat (214641) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [114, 29, 17, 2, 117, 113, 109], ⟨areaIndex (4, 5, 9), true, ((mkRat (6281) 50000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [50, 127, 13, 8, 50], ⟨areaIndex (0, 3, 5), false, ((mkRat (68371) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [129, 38, 17, 9, 0, 122], ⟨areaIndex (1, 3, 6), true, ((mkRat (112301) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [129, 38, 17, 9, 115, 123, 112], ⟨areaIndex (1, 6, 9), true, ((mkRat (130567) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [129, 38, 17, 9, 7, 127], ⟨areaIndex (3, 4, 6), true, ((mkRat (14319) 100000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [129, 38, 17, 9, 117, 37, 128], ⟨areaIndex (4, 6, 9), true, ((mkRat (25389) 200000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [56, 40, 31, 123, 27, 119, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (58903) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [84, 45, 31, 131, 118, 33, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (28961) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 1, 5, false⟩, [58, 134, 41, 37, 122, 26, 124], ⟨areaIndex (1, 5, 9), true, ((mkRat (10509) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [59, 44, 41, 126, 120, 26, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (6093) 62500))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [47, 130, 9], ⟨areaIndex (0, 1, 6), false, ((mkRat (794699) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 9) 5), [136, 2, 19], ⟨areaIndex (0, 1, 9), true, ((mkRat (29109) 100000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [128, 13, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (15581) 50000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [33, 23, 130], ⟨areaIndex (1, 2, 3), true, ((mkRat (298301) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 41, 134], ⟨areaIndex (3, 4, 8), true, ((mkRat (151903) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [142, 1, 27, 7, 53], ⟨areaIndex (1, 3, 4), true, ((mkRat (65217) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [32, 13, 125, 8, 60], ⟨areaIndex (0, 2, 5), true, ((mkRat (3769) 40000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [141, 13, 32, 1, 22, 7, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (32907) 250000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [143, 20, 37, 3, 137, 10, 52], ⟨areaIndex (1, 3, 9), true, ((mkRat (107891) 1000000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [143, 144, 7, 22, 1, 32, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (7261) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [46, 22, 144, 2, 12, 146, 135], ⟨areaIndex (3, 5, 9), true, ((mkRat (124543) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [138, 29, 17, 2, 7, 143, 132], ⟨areaIndex (3, 4, 5), true, ((mkRat (13421) 62500))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [138, 29, 17, 2, 140, 137, 133], ⟨areaIndex (4, 5, 9), true, ((mkRat (62997) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [50, 149, 13, 8, 50], ⟨areaIndex (0, 3, 5), false, ((mkRat (136723) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [151, 38, 17, 9, 0, 145], ⟨areaIndex (1, 3, 6), true, ((mkRat (112319) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 9, true⟩, [151, 38, 17, 9, 139, 146, 136], ⟨areaIndex (1, 6, 9), true, ((mkRat (65387) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 3, 4, false⟩, [151, 38, 17, 9, 7, 149], ⟨areaIndex (3, 4, 6), true, ((mkRat (143223) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [151, 38, 17, 9, 140, 37, 150], ⟨areaIndex (4, 6, 9), true, ((mkRat (127229) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [56, 40, 31, 146, 27, 142, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (58921) 500000))⟩⟩,
    ⟨.barycentric ⟨(1, 6, 7), 9, 2, 3, false⟩, [84, 45, 31, 153, 141, 33, 34], ⟨areaIndex (2, 3, 9), true, ((mkRat (28967) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [59, 44, 41, 148, 143, 26, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (24373) 250000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [47, 152, 9], ⟨areaIndex (0, 1, 6), false, ((mkRat (794681) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [150, 13, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (155997) 500000))⟩⟩,
    ⟨.relation (.fan (1, 2, 3) 6), [33, 23, 152], ⟨areaIndex (1, 2, 3), true, ((mkRat (298319) 1000000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 41, 156], ⟨areaIndex (3, 4, 8), true, ((mkRat (151921) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 1, 3, 8⟩), [162, 1, 27, 7, 53], ⟨areaIndex (1, 3, 4), true, ((mkRat (130439) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [32, 13, 147, 8, 60], ⟨areaIndex (0, 2, 5), true, ((mkRat (94227) 1000000))⟩⟩,
    ⟨.relation (.six 0 4 1 2 3 5), [161, 13, 32, 1, 22, 7, 49], ⟨areaIndex (1, 3, 5), true, ((mkRat (131629) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 1 3 4 9), [163, 20, 37, 3, 158, 10, 52], ⟨areaIndex (1, 3, 9), true, ((mkRat (26973) 250000))⟩⟩,
    ⟨.relation (.six 2 5 0 1 3 4), [163, 164, 7, 22, 1, 32, 47], ⟨areaIndex (2, 4, 5), true, ((mkRat (116177) 1000000))⟩⟩,
    ⟨.relation (.six 5 6 0 1 3 4), [163, 17, 7, 29, 1, 38, 47], ⟨areaIndex (4, 5, 6), true, ((mkRat (98719) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 4, 5, 6)), [168, 13, 17], ⟨areaIndex (0, 4, 6), true, ((mkRat (284719) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 2, 1), 5, 3, 9, false⟩, [46, 22, 164, 2, 12, 166, 157], ⟨areaIndex (3, 5, 9), true, ((mkRat (62273) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 3, 4, false⟩, [159, 29, 17, 2, 7, 163, 154], ⟨areaIndex (3, 4, 5), true, ((mkRat (107373) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [159, 29, 17, 2, 160, 158, 155], ⟨areaIndex (4, 5, 9), true, ((mkRat (63037) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 4), 5, 0, 3, true⟩, [50, 171, 13, 8, 50], ⟨areaIndex (0, 3, 5), false, ((mkRat (136721) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 1, 3, true⟩, [173, 38, 17, 9, 0, 165], ⟨areaIndex (1, 3, 6), true, ((mkRat (112321) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [173, 38, 17, 9, 160, 37, 172], ⟨areaIndex (4, 6, 9), true, ((mkRat (31823) 250000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 9, 4, 8, true⟩, [56, 40, 31, 166, 27, 162, 42], ⟨areaIndex (4, 8, 9), true, ((mkRat (117847) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 5), 9, 1, 4, true⟩, [59, 44, 41, 170, 163, 26, 27], ⟨areaIndex (1, 4, 9), true, ((mkRat (97493) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 1, 3) 6), [47, 174, 9], ⟨areaIndex (0, 1, 6), false, ((mkRat (794679) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [172, 13, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (156037) 500000))⟩⟩,
    ⟨.relation (.fan (3, 4, 8) 9), [37, 41, 176], ⟨areaIndex (3, 4, 8), true, ((mkRat (303847) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨5, 0, 2, 3, 4⟩), [32, 13, 167, 8, 60], ⟨areaIndex (0, 2, 5), true, ((mkRat (23557) 250000))⟩⟩,
    ⟨.relation (.affine (0, 2, 4, 5)), [167, 181, 13], ⟨areaIndex (0, 2, 4), true, ((mkRat (60681) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [178, 29, 17, 2, 179, 177, 175], ⟨areaIndex (4, 5, 9), true, ((mkRat (31523) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [173, 38, 17, 9, 179, 37, 183], ⟨areaIndex (4, 6, 9), true, ((mkRat (25461) 200000))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [183, 13, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (78023) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 6, 1), 5, 4, 9, true⟩, [178, 29, 17, 2, 185, 177, 184], ⟨areaIndex (4, 5, 9), true, ((mkRat (7881) 62500))⟩⟩,
    ⟨.relation (.fan (0, 4, 9) 5), [186, 13, 19], ⟨areaIndex (0, 4, 9), true, ((mkRat (9753) 31250))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 5), 6, 4, 9, true⟩, [173, 38, 17, 9, 187, 37, 186], ⟨areaIndex (4, 6, 9), true, ((mkRat (127309) 1000000))⟩⟩,
    ⟨.relation (.fan (4, 6, 7) 9), [43, 188, 45], ⟨areaIndex (4, 6, 7), true, ((mkRat (313309) 1000000))⟩⟩]⟩,
   ⟨[⟨.endpoint 182 (0, 2, 4) true, [((mkRat (-60681) 200000), []), (1, [1])]⟩,
    ⟨.endpoint 180 (3, 4, 8) false, [((mkRat (-1303847) 1000000), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 176 (4, 8, 9) false, [((mkRat (-117847) 1000000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 37 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 169 (0, 4, 6) false, [((mkRat (-284719) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 189 (4, 6, 7) true, [((mkRat (-313309) 1000000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 11 (0, 3, 8) true, [((mkRat (-347) 500), []), (-1, [2, 10]), (1, [11])]⟩,
    ⟨.endpoint 9 (0, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [2, 6]), (1, [7])]⟩],
    [⟨0, 1, true, ((mkRat (60681) 200000))⟩,
    ⟨1, 10, true, ((mkRat (214001) 500000))⟩,
    ⟨2, 13, false, ((mkRat (850667) 1000000))⟩,
    ⟨3, 12, true, ((mkRat (86217) 250000))⟩,
    ⟨4, 6, true, ((mkRat (11837) 40000))⟩,
    ⟨5, 7, false, ((mkRat (314101) 500000))⟩,
    ⟨6, 11, true, ((mkRat (183451) 250000))⟩,
    ⟨7, 7, true, ((mkRat (120521) 1000000))⟩],
    [((mkRat (347) 500), 1), ((mkRat (60681) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (11837) 40000), (mkRat (907) 1000)), ((mkRat (120521) 1000000), (mkRat (314101) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (214001) 500000), (mkRat (441077) 500000)), ((mkRat (183451) 250000), 1), ((mkRat (86217) 250000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (850667) 1000000))]⟩⟩

def bittt_node_rmpppmmmmpppmmStage1 : Stage :=
  ⟨[.box (0, 3, 9) true ((mkRat (2359132149) 56687500000)),
    .box (0, 4, 6) false ((mkRat (-2444547363) 56687500000)),
    .box (0, 4, 9) false ((mkRat (-576305917) 226750000000)),
    .box (1, 5, 8) true ((mkRat (19320109311) 250000000000)),
    .box (1, 6, 8) true ((mkRat (20577371101) 250000000000)),
    .support ⟨(0, 1, 6), [], 7, ((1, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 1, 9), [], 8, ((1, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 2, 5), [], 7, ((2, 5, 7), false)⟩ 3 7 true,
    .support ⟨(0, 2, 5), [], 8, ((2, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 2, 9), [], 7, ((2, 7, 9), true)⟩ 3 7 true,
    .support ⟨(0, 3, 5), [], 8, ((3, 5, 8), false)⟩ 7 8 true,
    .support ⟨(0, 4, 6), [], 7, ((4, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 6), [], 7, ((5, 6, 7), true)⟩ 3 7 true,
    .support ⟨(0, 5, 9), [], 8, ((5, 8, 9), false)⟩ 7 8 true,
    .support ⟨(0, 6, 9), [], 7, ((6, 7, 9), true)⟩ 3 7 true,
    .support ⟨(1, 4, 5), [], 2, ((2, 4, 5), true)⟩ 0 2 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 5), [], 4, ((3, 4, 5), true)⟩ 8 4 true,
    .support ⟨(2, 3, 5), [], 1, ((1, 3, 5), false)⟩ 4 1 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 8 4 true,
    .support ⟨(2, 3, 9), [], 1, ((1, 2, 9), true)⟩ 4 1 true,
    .support ⟨(2, 5, 7), [], 4, ((4, 5, 7), true)⟩ 8 4 true,
    .support ⟨(2, 5, 7), [], 1, ((1, 5, 7), true)⟩ 4 1 true,
    .support ⟨(4, 6, 8), [], 3, ((3, 6, 8), false)⟩ 2 3 true,
    .support ⟨(6, 7, 8), [], 0, ((0, 6, 8), true)⟩ 0 2 true,
    .line ⟨1, 5, 6, .quad (1, 2, 3, 4), 6, true⟩,
    .line ⟨1, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨2, 5, 6, .quad (1, 2, 3, 4), 6, false⟩,
    .line ⟨2, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 5, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨3, 6, 5, .triangle (0, 1, 2), 1, false⟩,
    .line ⟨3, 6, 9, .quad (3, 7, 8, 4), 9, false⟩,
    .line ⟨4, 5, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .line ⟨4, 6, 9, .quad (3, 7, 8, 4), 9, true⟩,
    .plucker ⟨1, 0, 3, 6, 9⟩ ((1, 6, 9), true),
    .plucker ⟨5, 0, 1, 4, 6⟩ ((4, 5, 6), true),
    .plucker ⟨5, 0, 3, 6, 8⟩ ((5, 6, 8), true),
    .plucker ⟨5, 0, 3, 6, 9⟩ ((5, 6, 9), true)],
   ⟨[], #[]⟩,
   ⟨[],
    [],
    [((mkRat (347) 500), 1), ((mkRat (60681) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (11837) 40000), (mkRat (907) 1000)), ((mkRat (120521) 1000000), (mkRat (314101) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (214001) 500000), (mkRat (441077) 500000)), ((mkRat (183451) 250000), 1), ((mkRat (86217) 250000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (850667) 1000000))]⟩⟩

def bittt_node_rmpppmmmmpppmmStage0Input : Box := [((mkRat (347) 500), 1), ((mkRat (302993) 1000000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (295659) 1000000), (mkRat (907) 1000)), ((mkRat (7531) 62500), (mkRat (125693) 200000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (400607) 1000000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (340901) 1000000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (882153) 1000000))]

def bittt_node_rmpppmmmmpppmmStage0Facts0 : List SFact := (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))

def bittt_node_rmpppmmmmpppmmStage0SignData1 : List SignStep := (bittt_node_rmpppmmmmpppmmStage0.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmmStage0Facts1 : List SFact := bittt_node_rmpppmmmmpppmmStage0SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmStage0Facts0
theorem bittt_node_rmpppmmmmpppmmStage0Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts0 bittt_node_rmpppmmmmpppmmStage0SignData1 = some bittt_node_rmpppmmmmpppmmStage0Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmStage0SignData2 : List SignStep := (bittt_node_rmpppmmmmpppmmStage0.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmmStage0Facts2 : List SFact := bittt_node_rmpppmmmmpppmmStage0SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmStage0Facts1
theorem bittt_node_rmpppmmmmpppmmStage0Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts1 bittt_node_rmpppmmmmpppmmStage0SignData2 = some bittt_node_rmpppmmmmpppmmStage0Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmStage0SignData3 : List SignStep := (bittt_node_rmpppmmmmpppmmStage0.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmmStage0Facts3 : List SFact := bittt_node_rmpppmmmmpppmmStage0SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmStage0Facts2
theorem bittt_node_rmpppmmmmpppmmStage0Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts2 bittt_node_rmpppmmmmpppmmStage0SignData3 = some bittt_node_rmpppmmmmpppmmStage0Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmStage0SignData4 : List SignStep := (bittt_node_rmpppmmmmpppmmStage0.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmmStage0Facts4 : List SFact := bittt_node_rmpppmmmmpppmmStage0SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmStage0Facts3
theorem bittt_node_rmpppmmmmpppmmStage0Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts3 bittt_node_rmpppmmmmpppmmStage0SignData4 = some bittt_node_rmpppmmmmpppmmStage0Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmStage0SignData5 : List SignStep := (bittt_node_rmpppmmmmpppmmStage0.signs.drop 32).take 6
def bittt_node_rmpppmmmmpppmmStage0Facts5 : List SFact := bittt_node_rmpppmmmmpppmmStage0SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmStage0Facts4
theorem bittt_node_rmpppmmmmpppmmStage0Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts4 bittt_node_rmpppmmmmpppmmStage0SignData5 = some bittt_node_rmpppmmmmpppmmStage0Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmStage0Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts0 bittt_node_rmpppmmmmpppmmStage0.signs = some bittt_node_rmpppmmmmpppmmStage0Facts5 := by
  let chunks := bittt_node_rmpppmmmmpppmmStage0SignData1 ++ (bittt_node_rmpppmmmmpppmmStage0SignData2 ++ (bittt_node_rmpppmmmmpppmmStage0SignData3 ++ (bittt_node_rmpppmmmmpppmmStage0SignData4 ++ (bittt_node_rmpppmmmmpppmmStage0SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmmStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts0 steps = some bittt_node_rmpppmmmmpppmmStage0Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmmStage0Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmStage0Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmStage0Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmStage0Signs4_checked (bittt_node_rmpppmmmmpppmmStage0Signs5_checked)))))

theorem bittt_node_rmpppmmmmpppmmStage0Seeds0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmStage0Seeds1_checked :
    (listSlice bittt_node_rmpppmmmmpppmmStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmStage0Seeds2_checked :
    (listSlice bittt_node_rmpppmmmmpppmmStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmStage0Seeds3_checked :
    (listSlice bittt_node_rmpppmmmmpppmmStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmStage0Seeds4_checked :
    (listSlice bittt_node_rmpppmmmmpppmmStage0.area.seeds (32,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmStage0Seeds5_checked :
    (listSlice bittt_node_rmpppmmmmpppmmStage0.area.seeds (40,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmStage0Seeds6_checked :
    (listSlice bittt_node_rmpppmmmmpppmmStage0.area.seeds (48,8)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmStage0Seeds7_checked :
    (listSlice bittt_node_rmpppmmmmpppmmStage0.area.seeds (56,4)).all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts5 v kind) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmStage0Seeds_checked : bittt_node_rmpppmmmmpppmmStage0.area.seeds.all (fun (kind,v) => seedCheck .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts5 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 8), (40, 8), (48, 8), (56, 4)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmStage0Seeds0_checked, bittt_node_rmpppmmmmpppmmStage0Seeds1_checked, bittt_node_rmpppmmmmpppmmStage0Seeds2_checked, bittt_node_rmpppmmmmpppmmStage0Seeds3_checked, bittt_node_rmpppmmmmpppmmStage0Seeds4_checked, bittt_node_rmpppmmmmpppmmStage0Seeds5_checked, bittt_node_rmpppmmmmpppmmStage0Seeds6_checked, bittt_node_rmpppmmmmpppmmStage0Seeds7_checked]

def bittt_node_rmpppmmmmpppmmStage0Records : Array Endpoint := #[⟨13, true, ((mkRat (347) 500))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨15, true, ((mkRat (93) 1000))⟩,
    ⟨17, true, ((mkRat (347) 500))⟩,
    ⟨19, true, ((mkRat (279) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (302993) 1000000))⟩,
    ⟨34, true, ((mkRat (43089182499) 51415562500))⟩,
    ⟨35, true, ((mkRat (279) 1000))⟩,
    ⟨36, true, ((mkRat (93) 1000))⟩,
    ⟨37, true, ((mkRat (279) 1000))⟩,
    ⟨38, true, ((mkRat (347) 500))⟩,
    ⟨39, true, ((mkRat (279) 1000))⟩,
    ⟨45, true, ((mkRat (93) 1000))⟩,
    ⟨47, true, ((mkRat (347) 500))⟩,
    ⟨48, true, ((mkRat (279) 1000))⟩,
    ⟨49, true, ((mkRat (279) 1000))⟩,
    ⟨56, true, ((mkRat (93) 1000))⟩,
    ⟨58, true, ((mkRat (93) 1000))⟩,
    ⟨59, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (93) 1000))⟩,
    ⟨123, true, ((mkRat (279) 1000))⟩,
    ⟨125, true, ((mkRat (93) 1000))⟩,
    ⟨126, true, ((mkRat (93) 1000))⟩,
    ⟨135, true, ((mkRat (93) 1000))⟩,
    ⟨138, true, ((mkRat (279) 1000))⟩,
    ⟨145, true, ((mkRat (93) 1000))⟩,
    ⟨148, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨156, true, ((mkRat (93) 1000))⟩,
    ⟨159, true, ((mkRat (93) 1000))⟩,
    ⟨179, true, ((mkRat (93) 1000))⟩,
    ⟨235, true, ((mkRat (279) 1000))⟩,
    ⟨236, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (279) 1000))⟩,
    ⟨348, true, ((mkRat (279) 1000))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨356, true, ((mkRat (93) 1000))⟩,
    ⟨369, true, ((mkRat (93) 1000))⟩,
    ⟨379, true, ((mkRat (93) 1000))⟩,
    ⟨389, true, ((mkRat (93) 1000))⟩,
    ⟨478, true, ((mkRat (93) 1000))⟩,
    ⟨479, true, ((mkRat (93) 1000))⟩,
    ⟨589, true, ((mkRat (93) 1000))⟩,
    ⟨679, true, ((mkRat (93) 1000))⟩,
    ⟨12, false, (1)⟩,
    ⟨13, false, (1)⟩,
    ⟨18, false, ((mkRat (441077) 500000))⟩,
    ⟨24, false, (1)⟩,
    ⟨34, false, ((mkRat (991351) 1000000))⟩,
    ⟨35, false, ((mkRat (387929837) 500000000))⟩,
    ⟨47, false, ((mkRat (962743549) 1000000000))⟩,
    ⟨48, false, ((mkRat (101768399) 125000000))⟩,
    ⟨123, false, ((mkRat (185694145507) 226750000000))⟩,
    ⟨127, false, ((mkRat (12053691311) 12500000000))⟩,
    ⟨137, false, ((mkRat (19729) 25000))⟩,
    ⟨347, false, ((mkRat (17894203) 25000000))⟩,
    ⟨348, false, ((mkRat (357881339) 500000000))⟩,
    ⟨358, false, ((mkRat (193735511083) 250000000000))⟩,
    ⟨345, false, ((mkRat (619351) 1000000))⟩,
    ⟨25, true, ((mkRat (93997) 1000000))⟩,
    ⟨134, true, ((mkRat (102577) 1000000))⟩,
    ⟨345, true, ((mkRat (53279) 500000))⟩,
    ⟨136, true, ((mkRat (18867) 200000))⟩,
    ⟨346, true, ((mkRat (28307) 250000))⟩,
    ⟨134, true, ((mkRat (127601) 1000000))⟩,
    ⟨135, true, ((mkRat (129833) 1000000))⟩,
    ⟨139, true, ((mkRat (26579) 250000))⟩,
    ⟨157, true, ((mkRat (35809) 250000))⟩,
    ⟨245, true, ((mkRat (2897) 25000))⟩,
    ⟨456, true, ((mkRat (19691) 200000))⟩,
    ⟨16, false, ((mkRat (162533) 200000))⟩,
    ⟨46, false, ((mkRat (785123) 1000000))⟩,
    ⟨123, true, ((mkRat (56067) 200000))⟩,
    ⟨458, true, ((mkRat (67223) 500000))⟩,
    ⟨459, true, ((mkRat (29287) 250000))⟩,
    ⟨345, true, ((mkRat (197821) 1000000))⟩,
    ⟨35, false, ((mkRat (70053) 100000))⟩,
    ⟨136, true, ((mkRat (109369) 1000000))⟩,
    ⟨169, true, ((mkRat (5973) 50000))⟩,
    ⟨346, true, ((mkRat (137519) 1000000))⟩,
    ⟨469, true, ((mkRat (60449) 500000))⟩,
    ⟨359, true, ((mkRat (29081) 250000))⟩,
    ⟨167, false, ((mkRat (8349) 10000))⟩,
    ⟨489, true, ((mkRat (114919) 1000000))⟩,
    ⟨239, true, ((mkRat (113867) 1000000))⟩,
    ⟨159, true, ((mkRat (13039) 125000))⟩,
    ⟨149, true, ((mkRat (1518) 15625))⟩,
    ⟨16, false, ((mkRat (797631) 1000000))⟩,
    ⟨19, true, ((mkRat (36289) 125000))⟩,
    ⟨48, true, ((mkRat (160223) 500000))⟩,
    ⟨49, true, ((mkRat (75787) 250000))⟩,
    ⟨123, true, ((mkRat (295369) 1000000))⟩,
    ⟨348, true, ((mkRat (300919) 1000000))⟩,
    ⟨134, true, ((mkRat (26021) 200000))⟩,
    ⟨25, true, ((mkRat (47047) 500000))⟩,
    ⟨135, true, ((mkRat (26271) 200000))⟩,
    ⟨139, true, ((mkRat (53881) 500000))⟩,
    ⟨158, true, ((mkRat (67897) 500000))⟩,
    ⟨245, true, ((mkRat (3629) 31250))⟩,
    ⟨359, true, ((mkRat (62127) 500000))⟩,
    ⟨458, true, ((mkRat (35553) 250000))⟩,
    ⟨345, true, ((mkRat (213513) 1000000))⟩,
    ⟨459, true, ((mkRat (61969) 500000))⟩,
    ⟨35, false, ((mkRat (342419) 500000))⟩,
    ⟨136, true, ((mkRat (56041) 500000))⟩,
    ⟨169, true, ((mkRat (130039) 1000000))⟩,
    ⟨346, true, ((mkRat (142801) 1000000))⟩,
    ⟨469, true, ((mkRat (125739) 1000000))⟩,
    ⟨489, true, ((mkRat (58751) 500000))⟩,
    ⟨239, true, ((mkRat (57771) 500000))⟩,
    ⟨159, true, ((mkRat (13107) 125000))⟩,
    ⟨149, true, ((mkRat (24363) 250000))⟩,
    ⟨16, false, ((mkRat (397459) 500000))⟩,
    ⟨19, true, ((mkRat (36357) 125000))⟩,
    ⟨48, true, ((mkRat (82053) 250000))⟩,
    ⟨49, true, ((mkRat (154969) 500000))⟩,
    ⟨123, true, ((mkRat (149041) 500000))⟩,
    ⟨348, true, ((mkRat (151751) 500000))⟩,
    ⟨134, true, ((mkRat (163) 1250))⟩,
    ⟨25, true, ((mkRat (47103) 500000))⟩,
    ⟨135, true, ((mkRat (131607) 1000000))⟩,
    ⟨139, true, ((mkRat (107877) 1000000))⟩,
    ⟨158, true, ((mkRat (34287) 250000))⟩,
    ⟨245, true, ((mkRat (11617) 100000))⟩,
    ⟨359, true, ((mkRat (15563) 125000))⟩,
    ⟨345, true, ((mkRat (214641) 1000000))⟩,
    ⟨459, true, ((mkRat (6281) 50000))⟩,
    ⟨35, false, ((mkRat (68371) 100000))⟩,
    ⟨136, true, ((mkRat (112301) 1000000))⟩,
    ⟨169, true, ((mkRat (130567) 1000000))⟩,
    ⟨346, true, ((mkRat (14319) 100000))⟩,
    ⟨469, true, ((mkRat (25389) 200000))⟩,
    ⟨489, true, ((mkRat (58903) 500000))⟩,
    ⟨239, true, ((mkRat (28961) 250000))⟩,
    ⟨159, true, ((mkRat (10509) 100000))⟩,
    ⟨149, true, ((mkRat (6093) 62500))⟩,
    ⟨16, false, ((mkRat (794699) 1000000))⟩,
    ⟨19, true, ((mkRat (29109) 100000))⟩,
    ⟨49, true, ((mkRat (15581) 50000))⟩,
    ⟨123, true, ((mkRat (298301) 1000000))⟩,
    ⟨348, true, ((mkRat (151903) 500000))⟩,
    ⟨134, true, ((mkRat (65217) 500000))⟩,
    ⟨25, true, ((mkRat (3769) 40000))⟩,
    ⟨135, true, ((mkRat (32907) 250000))⟩,
    ⟨139, true, ((mkRat (107891) 1000000))⟩,
    ⟨245, true, ((mkRat (7261) 62500))⟩,
    ⟨359, true, ((mkRat (124543) 1000000))⟩,
    ⟨345, true, ((mkRat (13421) 62500))⟩,
    ⟨459, true, ((mkRat (62997) 500000))⟩,
    ⟨35, false, ((mkRat (136723) 200000))⟩,
    ⟨136, true, ((mkRat (112319) 1000000))⟩,
    ⟨169, true, ((mkRat (65387) 500000))⟩,
    ⟨346, true, ((mkRat (143223) 1000000))⟩,
    ⟨469, true, ((mkRat (127229) 1000000))⟩,
    ⟨489, true, ((mkRat (58921) 500000))⟩,
    ⟨239, true, ((mkRat (28967) 250000))⟩,
    ⟨149, true, ((mkRat (24373) 250000))⟩,
    ⟨16, false, ((mkRat (794681) 1000000))⟩,
    ⟨49, true, ((mkRat (155997) 500000))⟩,
    ⟨123, true, ((mkRat (298319) 1000000))⟩,
    ⟨348, true, ((mkRat (151921) 500000))⟩,
    ⟨134, true, ((mkRat (130439) 1000000))⟩,
    ⟨25, true, ((mkRat (94227) 1000000))⟩,
    ⟨135, true, ((mkRat (131629) 1000000))⟩,
    ⟨139, true, ((mkRat (26973) 250000))⟩,
    ⟨245, true, ((mkRat (116177) 1000000))⟩,
    ⟨456, true, ((mkRat (98719) 1000000))⟩,
    ⟨46, true, ((mkRat (284719) 1000000))⟩,
    ⟨359, true, ((mkRat (62273) 500000))⟩,
    ⟨345, true, ((mkRat (107373) 500000))⟩,
    ⟨459, true, ((mkRat (63037) 500000))⟩,
    ⟨35, false, ((mkRat (136721) 200000))⟩,
    ⟨136, true, ((mkRat (112321) 1000000))⟩,
    ⟨469, true, ((mkRat (31823) 250000))⟩,
    ⟨489, true, ((mkRat (117847) 1000000))⟩,
    ⟨149, true, ((mkRat (97493) 1000000))⟩,
    ⟨16, false, ((mkRat (794679) 1000000))⟩,
    ⟨49, true, ((mkRat (156037) 500000))⟩,
    ⟨348, true, ((mkRat (303847) 1000000))⟩,
    ⟨25, true, ((mkRat (23557) 250000))⟩,
    ⟨24, true, ((mkRat (60681) 200000))⟩,
    ⟨459, true, ((mkRat (31523) 250000))⟩,
    ⟨469, true, ((mkRat (25461) 200000))⟩,
    ⟨49, true, ((mkRat (78023) 250000))⟩,
    ⟨459, true, ((mkRat (7881) 62500))⟩,
    ⟨49, true, ((mkRat (9753) 31250))⟩,
    ⟨469, true, ((mkRat (127309) 1000000))⟩,
    ⟨467, true, ((mkRat (313309) 1000000))⟩]
theorem bittt_node_rmpppmmmmpppmmStage0Records_eq : bittt_node_rmpppmmmmpppmmStage0Records = bittt_node_rmpppmmmmpppmmStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem bittt_node_rmpppmmmmpppmmStage0Area0_checked :
    bittt_node_rmpppmmmmpppmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts5 bittt_node_rmpppmmmmpppmmStage0Records (0,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmStage0Area1_checked :
    bittt_node_rmpppmmmmpppmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts5 bittt_node_rmpppmmmmpppmmStage0Records (12,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmStage0Area2_checked :
    bittt_node_rmpppmmmmpppmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts5 bittt_node_rmpppmmmmpppmmStage0Records (24,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmStage0Area3_checked :
    bittt_node_rmpppmmmmpppmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts5 bittt_node_rmpppmmmmpppmmStage0Records (36,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmStage0Area4_checked :
    bittt_node_rmpppmmmmpppmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts5 bittt_node_rmpppmmmmpppmmStage0Records (48,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmStage0Area5_checked :
    bittt_node_rmpppmmmmpppmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts5 bittt_node_rmpppmmmmpppmmStage0Records (60,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmStage0Area6_checked :
    bittt_node_rmpppmmmmpppmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts5 bittt_node_rmpppmmmmpppmmStage0Records (72,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmStage0Area7_checked :
    bittt_node_rmpppmmmmpppmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts5 bittt_node_rmpppmmmmpppmmStage0Records (84,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmStage0Area8_checked :
    bittt_node_rmpppmmmmpppmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts5 bittt_node_rmpppmmmmpppmmStage0Records (96,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmStage0Area9_checked :
    bittt_node_rmpppmmmmpppmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts5 bittt_node_rmpppmmmmpppmmStage0Records (108,12) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmStage0Area10_checked :
    bittt_node_rmpppmmmmpppmmStage0.area.checkSlice .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts5 bittt_node_rmpppmmmmpppmmStage0Records (120,10) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmStage0Area_checked :
    bittt_node_rmpppmmmmpppmmStage0.area.check .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts5 = true := by
  apply AreaStage.check_of_slices bittt_node_rmpppmmmmpppmmStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 12), (108, 12), (120, 10)] bittt_node_rmpppmmmmpppmmStage0Records_eq (by decide +kernel) bittt_node_rmpppmmmmpppmmStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmStage0Area0_checked, bittt_node_rmpppmmmmpppmmStage0Area1_checked, bittt_node_rmpppmmmmpppmmStage0Area2_checked, bittt_node_rmpppmmmmpppmmStage0Area3_checked, bittt_node_rmpppmmmmpppmmStage0Area4_checked, bittt_node_rmpppmmmmpppmmStage0Area5_checked, bittt_node_rmpppmmmmpppmmStage0Area6_checked, bittt_node_rmpppmmmmpppmmStage0Area7_checked, bittt_node_rmpppmmmmpppmmStage0Area8_checked, bittt_node_rmpppmmmmpppmmStage0Area9_checked, bittt_node_rmpppmmmmpppmmStage0Area10_checked]

theorem bittt_node_rmpppmmmmpppmmStage0Factors0_checked :
    (listSlice bittt_node_rmpppmmmmpppmmStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts5 bittt_node_rmpppmmmmpppmmStage0Records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmStage0Factors_checked : bittt_node_rmpppmmmmpppmmStage0.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts5 bittt_node_rmpppmmmmpppmmStage0Records) = true := by
  apply list_all_of_slices [(0, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, bittt_node_rmpppmmmmpppmmStage0Factors0_checked]

def bittt_node_rmpppmmmmpppmmStage0CutData1 : List Cut := (bittt_node_rmpppmmmmpppmmStage0.coordinate.updates.drop 0).take 5
def bittt_node_rmpppmmmmpppmmStage0CutBox1 : Box := [((mkRat (347) 500), 1), ((mkRat (60681) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (11837) 40000), (mkRat (907) 1000)), ((mkRat (7531) 62500), (mkRat (125693) 200000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (214001) 500000), (mkRat (441077) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (86217) 250000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (850667) 1000000))]
theorem bittt_node_rmpppmmmmpppmmStage0Cut1_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0CutData1 = some bittt_node_rmpppmmmmpppmmStage0CutBox1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmStage0CutData2 : List Cut := (bittt_node_rmpppmmmmpppmmStage0.coordinate.updates.drop 5).take 3
def bittt_node_rmpppmmmmpppmmStage0CutBox2 : Box := [((mkRat (347) 500), 1), ((mkRat (60681) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (11837) 40000), (mkRat (907) 1000)), ((mkRat (120521) 1000000), (mkRat (314101) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (214001) 500000), (mkRat (441077) 500000)), ((mkRat (183451) 250000), 1), ((mkRat (86217) 250000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (850667) 1000000))]
theorem bittt_node_rmpppmmmmpppmmStage0Cut2_checked : fastRefineBox (bittt_node_rmpppmmmmpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmStage0CutBox1 bittt_node_rmpppmmmmpppmmStage0CutData2 = some bittt_node_rmpppmmmmpppmmStage0CutBox2 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmStage0Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0.coordinate.updates = some bittt_node_rmpppmmmmpppmmStage0.coordinate.final := by
  let chunks := bittt_node_rmpppmmmmpppmmStage0CutData1 ++ (bittt_node_rmpppmmmmpppmmStage0CutData2)
  have hUpdates : chunks = bittt_node_rmpppmmmmpppmmStage0.coordinate.updates := by rfl
  have hFinal : bittt_node_rmpppmmmmpppmmStage0CutBox2 = bittt_node_rmpppmmmmpppmmStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (bittt_node_rmpppmmmmpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmStage0Input updates = some bittt_node_rmpppmmmmpppmmStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (bittt_node_rmpppmmmmpppmmStage0.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmStage0Input chunks = some final)
      hFinal (fastRefineBox_compose bittt_node_rmpppmmmmpppmmStage0Cut1_checked (bittt_node_rmpppmmmmpppmmStage0Cut2_checked)))

theorem bittt_node_rmpppmmmmpppmmStage0Coordinate_checked :
    bittt_node_rmpppmmmmpppmmStage0.coordinate.check .bittt bittt_node_rmpppmmmmpppmmStage0Input bittt_node_rmpppmmmmpppmmStage0Facts5 bittt_node_rmpppmmmmpppmmStage0Records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmpppmmStage0Factors_checked bittt_node_rmpppmmmmpppmmStage0Cuts_checked

theorem bittt_node_rmpppmmmmpppmmStage0_checked : bittt_node_rmpppmmmmpppmmStage0.check .bittt bittt_node_rmpppmmmmpppmmStage0Input (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmpppmmStage0Signs_checked bittt_node_rmpppmmmmpppmmStage0Area_checked (bittt_node_rmpppmmmmpppmmStage0Records_eq ▸ bittt_node_rmpppmmmmpppmmStage0Coordinate_checked)

def bittt_node_rmpppmmmmpppmmStage1Input : Box := [((mkRat (347) 500), 1), ((mkRat (60681) 200000), 1), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (93) 1000), (mkRat (91249) 226750)), ((mkRat (59991) 500000), (mkRat (308421) 500000)), ((mkRat (145079) 500000), (mkRat (393509) 500000)), ((mkRat (11837) 40000), (mkRat (907) 1000)), ((mkRat (120521) 1000000), (mkRat (314101) 500000)), ((mkRat (91407) 125000), 1), ((mkRat (400607) 1000000), (mkRat (11027) 12500)), ((mkRat (214001) 500000), (mkRat (441077) 500000)), ((mkRat (183451) 250000), 1), ((mkRat (86217) 250000), (mkRat (441077) 500000)), ((mkRat (313381) 1000000), (mkRat (850667) 1000000))]

def bittt_node_rmpppmmmmpppmmStage1Facts0 : List SFact := (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt))))))))))))))

def bittt_node_rmpppmmmmpppmmStage1SignData1 : List SignStep := (bittt_node_rmpppmmmmpppmmStage1.signs.drop 0).take 8
def bittt_node_rmpppmmmmpppmmStage1Facts1 : List SFact := bittt_node_rmpppmmmmpppmmStage1SignData1.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmStage1Facts0
theorem bittt_node_rmpppmmmmpppmmStage1Signs1_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmStage1Input bittt_node_rmpppmmmmpppmmStage1Facts0 bittt_node_rmpppmmmmpppmmStage1SignData1 = some bittt_node_rmpppmmmmpppmmStage1Facts1 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmStage1SignData2 : List SignStep := (bittt_node_rmpppmmmmpppmmStage1.signs.drop 8).take 8
def bittt_node_rmpppmmmmpppmmStage1Facts2 : List SFact := bittt_node_rmpppmmmmpppmmStage1SignData2.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmStage1Facts1
theorem bittt_node_rmpppmmmmpppmmStage1Signs2_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmStage1Input bittt_node_rmpppmmmmpppmmStage1Facts1 bittt_node_rmpppmmmmpppmmStage1SignData2 = some bittt_node_rmpppmmmmpppmmStage1Facts2 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmStage1SignData3 : List SignStep := (bittt_node_rmpppmmmmpppmmStage1.signs.drop 16).take 8
def bittt_node_rmpppmmmmpppmmStage1Facts3 : List SFact := bittt_node_rmpppmmmmpppmmStage1SignData3.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmStage1Facts2
theorem bittt_node_rmpppmmmmpppmmStage1Signs3_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmStage1Input bittt_node_rmpppmmmmpppmmStage1Facts2 bittt_node_rmpppmmmmpppmmStage1SignData3 = some bittt_node_rmpppmmmmpppmmStage1Facts3 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmStage1SignData4 : List SignStep := (bittt_node_rmpppmmmmpppmmStage1.signs.drop 24).take 8
def bittt_node_rmpppmmmmpppmmStage1Facts4 : List SFact := bittt_node_rmpppmmmmpppmmStage1SignData4.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmStage1Facts3
theorem bittt_node_rmpppmmmmpppmmStage1Signs4_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmStage1Input bittt_node_rmpppmmmmpppmmStage1Facts3 bittt_node_rmpppmmmmpppmmStage1SignData4 = some bittt_node_rmpppmmmmpppmmStage1Facts4 := by
  decide +kernel

def bittt_node_rmpppmmmmpppmmStage1SignData5 : List SignStep := (bittt_node_rmpppmmmmpppmmStage1.signs.drop 32).take 6
def bittt_node_rmpppmmmmpppmmStage1Facts5 : List SFact := bittt_node_rmpppmmmmpppmmStage1SignData5.reverse.flatMap SignStep.facts ++ bittt_node_rmpppmmmmpppmmStage1Facts4
theorem bittt_node_rmpppmmmmpppmmStage1Signs5_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmStage1Input bittt_node_rmpppmmmmpppmmStage1Facts4 bittt_node_rmpppmmmmpppmmStage1SignData5 = some bittt_node_rmpppmmmmpppmmStage1Facts5 := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmStage1Signs_checked :
    replaySigns .bittt bittt_node_rmpppmmmmpppmmStage1Input bittt_node_rmpppmmmmpppmmStage1Facts0 bittt_node_rmpppmmmmpppmmStage1.signs = some bittt_node_rmpppmmmmpppmmStage1Facts5 := by
  let chunks := bittt_node_rmpppmmmmpppmmStage1SignData1 ++ (bittt_node_rmpppmmmmpppmmStage1SignData2 ++ (bittt_node_rmpppmmmmpppmmStage1SignData3 ++ (bittt_node_rmpppmmmmpppmmStage1SignData4 ++ (bittt_node_rmpppmmmmpppmmStage1SignData5))))
  have hSteps : chunks = bittt_node_rmpppmmmmpppmmStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .bittt bittt_node_rmpppmmmmpppmmStage1Input bittt_node_rmpppmmmmpppmmStage1Facts0 steps = some bittt_node_rmpppmmmmpppmmStage1Facts5)
    hSteps (replaySigns_compose bittt_node_rmpppmmmmpppmmStage1Signs1_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmStage1Signs2_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmStage1Signs3_checked (replaySigns_compose bittt_node_rmpppmmmmpppmmStage1Signs4_checked (bittt_node_rmpppmmmmpppmmStage1Signs5_checked)))))

theorem bittt_node_rmpppmmmmpppmmStage1Area_checked : bittt_node_rmpppmmmmpppmmStage1.area.check .bittt bittt_node_rmpppmmmmpppmmStage1Input bittt_node_rmpppmmmmpppmmStage1Facts5 = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmStage1Factors_checked : bittt_node_rmpppmmmmpppmmStage1.coordinate.factors.all (CoordinateFactor.check .bittt bittt_node_rmpppmmmmpppmmStage1Input bittt_node_rmpppmmmmpppmmStage1Facts5 bittt_node_rmpppmmmmpppmmStage1.area.records) = true := by
  decide +kernel

theorem bittt_node_rmpppmmmmpppmmStage1Cuts_checked :
    fastRefineBox (bittt_node_rmpppmmmmpppmmStage1.coordinate.factors.map CoordinateFactor.polynomial) bittt_node_rmpppmmmmpppmmStage1Input bittt_node_rmpppmmmmpppmmStage1.coordinate.updates = some bittt_node_rmpppmmmmpppmmStage1.coordinate.final := by
  rfl

theorem bittt_node_rmpppmmmmpppmmStage1Coordinate_checked :
    bittt_node_rmpppmmmmpppmmStage1.coordinate.check .bittt bittt_node_rmpppmmmmpppmmStage1Input bittt_node_rmpppmmmmpppmmStage1Facts5 bittt_node_rmpppmmmmpppmmStage1.area.records = true := by
  exact CoordinateStage.check_of_parts bittt_node_rmpppmmmmpppmmStage1Factors_checked bittt_node_rmpppmmmmpppmmStage1Cuts_checked

theorem bittt_node_rmpppmmmmpppmmStage1_checked : bittt_node_rmpppmmmmpppmmStage1.check .bittt bittt_node_rmpppmmmmpppmmStage1Input (Bracket.fact (1, 7, 9) false :: (Bracket.fact (0, 8, 9) false :: (Bracket.fact (0, 7, 9) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 7) true :: (Bracket.fact (0, 5, 9) false :: (Bracket.fact (0, 5, 8) false :: (Bracket.fact (0, 5, 7) false :: (Bracket.fact (0, 4, 5) false :: (Bracket.fact (0, 3, 6) true :: (Bracket.fact (0, 3, 5) true :: (Bracket.fact (3, 5, 6) true :: (Bracket.fact (0, 5, 6) false :: (initial .bittt)))))))))))))) = true := by
  exact Stage.check_of_parts bittt_node_rmpppmmmmpppmmStage1Signs_checked bittt_node_rmpppmmmmpppmmStage1Area_checked (bittt_node_rmpppmmmmpppmmStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
