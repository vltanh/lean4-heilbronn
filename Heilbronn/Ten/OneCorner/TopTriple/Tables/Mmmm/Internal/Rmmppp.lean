module

public import Heilbronn.Ten.OneCorner.TopTriple.Branches

/-! Refinements at split rmmppp in the mmmm table. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.OneCorner.TopTriple

open Cover SignTrace IntervalCertificate
open LowerCentralSidePair (Endpoint areaIndex)

set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 65536

def mmmm_node_rmmpppStage0 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (4512376511) 50000000000)),
    .box (0, 3, 8) true ((mkRat (-1945793121) 6250000000)),
    .box (0, 3, 9) true ((mkRat (-2240285613) 6250000000)),
    .box (0, 4, 6) false ((mkRat (45127052383) 500000000000)),
    .box (0, 4, 8) false ((mkRat (-96980054881) 250000000000)),
    .box (0, 4, 9) false ((mkRat (-48003155567) 250000000000)),
    .box (1, 2, 8) true ((mkRat (-6469580279) 40000000000)),
    .box (1, 2, 9) true ((mkRat (988290331) 50000000000)),
    .box (1, 3, 8) true ((mkRat (9985691) 3125000000)),
    .box (2, 4, 8) false ((mkRat (-647739997) 40000000000)),
    .box (2, 7, 9) true ((mkRat (257490661) 6250000000)),
    .support ⟨(0, 2, 6), [], 7, ((2, 6, 7), false)⟩ 3 7 true,
    .support ⟨(1, 4, 9), [], 3, ((1, 3, 9), true)⟩ 2 3 true,
    .support ⟨(2, 3, 9), [], 4, ((2, 4, 9), false)⟩ 7 4 true,
    .line ⟨3, 6, 8, .triangle (3, 7, 4), 8, false⟩,
    .line ⟨3, 6, 9, .triangle (3, 7, 4), 9, false⟩,
    .line ⟨4, 6, 8, .triangle (3, 7, 4), 8, true⟩,
    .line ⟨4, 6, 9, .triangle (3, 7, 4), 9, true⟩,
    .plucker ⟨0, 1, 6, 7, 9⟩ ((0, 7, 9), true),
    .plucker ⟨0, 1, 6, 8, 9⟩ ((0, 8, 9), true),
    .plucker ⟨6, 0, 1, 3, 9⟩ ((1, 6, 9), true),
    .plucker ⟨6, 0, 1, 7, 9⟩ ((6, 7, 9), true),
    .plucker ⟨6, 0, 2, 3, 8⟩ ((2, 6, 8), false),
    .plucker ⟨6, 0, 3, 8, 9⟩ ((6, 8, 9), true),
    .plucker ⟨8, 0, 2, 3, 9⟩ ((2, 8, 9), true),
    .capacity ⟨(0, 7, 9), [6], 8, ((0, 7, 8), false)⟩ true ((mkRat (986153559) 2000000000)),
    .plucker ⟨7, 0, 1, 3, 8⟩ ((1, 7, 8), false),
    .plucker ⟨7, 0, 1, 6, 8⟩ ((6, 7, 8), false)],
   ⟨[(.floor (0, 1, 2) false, ((mkRat (166876335021) 1000000000000))),
    (.floor (0, 1, 3) false, ((mkRat (408507) 1000000))),
    (.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 2, 4) true, ((mkRat (408503) 1000000))),
    (.floor (0, 3, 4) true, ((mkRat (23704284493) 25000000000))),
    (.floor (0, 3, 7) true, ((mkRat (129223) 200000))),
    (.cost (0, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.floor (0, 4, 9) false, ((mkRat (48003155567) 250000000000))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 4) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (1, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (1, 6, 7) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 1, 4) false .box, ((mkRat (65224017) 312500000))),
    (.cap (0, 3, 4) true .box, ((mkRat (197942228729) 200000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (7290949063) 8000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (7864269583) 10000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (36454815217) 40000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (33768915839) 40000000000))),
    (.cap (0, 7, 9) true .box, ((mkRat (986153559) 2000000000))),
    (.cap (1, 3, 7) true .box, ((mkRat (179713) 200000))),
    (.cap (3, 4, 7) false .box, ((mkRat (161484171271) 200000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (565280619589) 1000000000000)))], #[⟨.relation (.fan (0, 3, 7) 8), [31, 23, 12], ⟨areaIndex (0, 3, 8), false, ((mkRat (725369) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [34, 26, 14], ⟨areaIndex (0, 4, 9), false, ((mkRat (472223) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 7, 9⟩), [5, 13, 6, 8, 33], ⟨areaIndex (0, 3, 9), true, ((mkRat (426393) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [6, 11, 41, 9, 35], ⟨areaIndex (0, 3, 6), true, ((mkRat (202287) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [22, 7, 26, 5, 40], ⟨areaIndex (3, 4, 8), true, ((mkRat (32341) 100000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [22, 7, 26, 5, 38], ⟨areaIndex (0, 4, 9), true, ((mkRat (27017) 100000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [20, 13, 25, 6, 22, 9, 33], ⟨areaIndex (3, 6, 9), true, ((mkRat (25973) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [43, 13, 26, 6, 22, 12, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (43607) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [9, 22, 13, 20, 11, 21, 30], ⟨areaIndex (6, 7, 9), true, ((mkRat (12521) 125000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [5, 28, 22, 12, 44, 23, 32], ⟨areaIndex (4, 7, 8), true, ((mkRat (77537) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [21, 5, 31], ⟨areaIndex (0, 4, 7), true, ((mkRat (365401) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [21, 5, 33], ⟨areaIndex (0, 3, 7), true, ((mkRat (1827) 2500))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [43, 5, 34], ⟨areaIndex (0, 3, 8), true, ((mkRat (213679) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [22, 5, 40], ⟨areaIndex (0, 3, 9), true, ((mkRat (142237) 250000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [9, 11, 47], ⟨areaIndex (0, 7, 9), true, ((mkRat (35771) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 46, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (90107) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 4, false⟩, [31, 23, 12, 51, 5, 37], ⟨areaIndex (3, 4, 8), false, ((mkRat (13647) 25000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [32, 45, 11, 42, 2, 15, 17], ⟨areaIndex (1, 4, 6), true, ((mkRat (22999) 200000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [55, 26, 46, 22, 30, 39], ⟨areaIndex (0, 3, 9), false, ((mkRat (388031) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [55, 26, 46, 22, 5, 7], ⟨areaIndex (0, 4, 9), true, ((mkRat (279771) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 7, true⟩, [55, 26, 46, 22, 50, 33, 12], ⟨areaIndex (0, 7, 9), false, ((mkRat (460487) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [55, 26, 46, 22, 21, 48], ⟨areaIndex (4, 7, 9), true, ((mkRat (72327) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [20, 16, 56], ⟨areaIndex (1, 3, 4), true, ((mkRat (60199) 200000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 2, 3, 4, 7⟩), [3, 49, 4, 50, 30], ⟨areaIndex (0, 2, 7), true, ((mkRat (92577) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [50, 11, 52, 9, 59], ⟨areaIndex (0, 3, 6), true, ((mkRat (262497) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [20, 53, 25, 50, 22, 9, 33], ⟨areaIndex (3, 6, 9), true, ((mkRat (22653) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [54, 53, 26, 50, 22, 12, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (197237) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [9, 22, 53, 20, 11, 21, 30], ⟨areaIndex (6, 7, 9), true, ((mkRat (50421) 500000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [5, 28, 22, 12, 58, 23, 57], ⟨areaIndex (4, 7, 8), true, ((mkRat (19787) 125000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [9, 11, 66], ⟨areaIndex (0, 7, 9), true, ((mkRat (143421) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 65, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (383237) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [60, 25, 66], ⟨areaIndex (4, 6, 7), true, ((mkRat (5289) 15625))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [57, 64, 11, 63, 5, 58], ⟨areaIndex (0, 4, 6), true, ((mkRat (41651) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [57, 64, 11, 63, 2, 61, 17], ⟨areaIndex (1, 4, 6), true, ((mkRat (4717) 40000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [33, 70, 9, 71, 5, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (65937) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [55, 26, 65, 22, 21, 67], ⟨areaIndex (4, 7, 9), true, ((mkRat (145203) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [20, 16, 72], ⟨areaIndex (1, 3, 4), true, ((mkRat (12157) 40000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [5, 11, 73, 58, 57], ⟨areaIndex (0, 4, 6), true, ((mkRat (104353) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [20, 68, 25, 50, 22, 9, 33], ⟨areaIndex (3, 6, 9), true, ((mkRat (56667) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [69, 68, 26, 50, 22, 12, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (102341) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [9, 22, 68, 20, 11, 21, 30], ⟨areaIndex (6, 7, 9), true, ((mkRat (20181) 200000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [9, 11, 79], ⟨areaIndex (0, 7, 9), true, ((mkRat (57381) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 78, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (195341) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [74, 25, 79], ⟨areaIndex (4, 6, 7), true, ((mkRat (84777) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [57, 77, 11, 73, 2, 75, 17], ⟨areaIndex (1, 4, 6), true, ((mkRat (29569) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [33, 82, 9, 76, 5, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (26411) 100000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [20, 16, 83], ⟨areaIndex (1, 3, 4), true, ((mkRat (76069) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [5, 11, 84, 58, 57], ⟨areaIndex (0, 4, 6), true, ((mkRat (52209) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [20, 80, 25, 50, 22, 9, 33], ⟨areaIndex (3, 6, 9), true, ((mkRat (5667) 50000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [81, 80, 26, 50, 22, 12, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (207053) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [9, 22, 80, 20, 11, 21, 30], ⟨areaIndex (6, 7, 9), true, ((mkRat (100911) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [9, 11, 89], ⟨areaIndex (0, 7, 9), true, ((mkRat (286911) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 88, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (393053) 1000000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [74, 25, 89], ⟨areaIndex (4, 6, 7), true, ((mkRat (169557) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [57, 87, 11, 84, 2, 85, 17], ⟨areaIndex (1, 4, 6), true, ((mkRat (59159) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [33, 92, 9, 86, 5, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (132107) 500000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [20, 16, 93], ⟨areaIndex (1, 3, 4), true, ((mkRat (152159) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [5, 11, 94, 58, 57], ⟨areaIndex (0, 4, 6), true, ((mkRat (104437) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [20, 90, 25, 50, 22, 9, 33], ⟨areaIndex (3, 6, 9), true, ((mkRat (113341) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [91, 90, 26, 50, 22, 12, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (103901) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 98, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (196901) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [57, 97, 11, 94, 2, 95, 17], ⟨areaIndex (1, 4, 6), true, ((mkRat (118323) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [33, 92, 9, 96, 5, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (66061) 250000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [20, 16, 100], ⟨areaIndex (1, 3, 4), true, ((mkRat (304323) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [5, 11, 101, 58, 57], ⟨areaIndex (0, 4, 6), true, ((mkRat (41777) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [99, 90, 26, 50, 22, 12, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (208037) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 104, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (394037) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 1, 4, true⟩, [57, 97, 11, 101, 2, 102, 17], ⟨areaIndex (1, 4, 6), true, ((mkRat (29581) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [33, 92, 9, 103, 5, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (264253) 1000000))⟩⟩,
    ⟨.relation (.fan (1, 3, 4) 6), [20, 16, 106], ⟨areaIndex (1, 3, 4), true, ((mkRat (76081) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [5, 11, 107, 58, 57], ⟨areaIndex (0, 4, 6), true, ((mkRat (26111) 125000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [105, 90, 26, 50, 22, 12, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (208111) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 1, 3, 4)), [108, 30, 29], ⟨areaIndex (0, 1, 3), false, ((mkRat (111763) 125000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 110, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (394111) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [33, 92, 9, 109, 5, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (4129) 15625))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [37, 67, 23, 112, 30, 33], ⟨areaIndex (0, 4, 8), false, ((mkRat (209369) 250000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [5, 11, 113, 58, 57], ⟨areaIndex (0, 4, 6), true, ((mkRat (208889) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [112, 90, 26, 50, 22, 12, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (41627) 200000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [112, 5, 114], ⟨areaIndex (0, 3, 8), true, ((mkRat (252403) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 116, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (78827) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 3, false⟩, [33, 92, 9, 115, 5, 50], ⟨areaIndex (0, 3, 6), true, ((mkRat (264257) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [37, 67, 23, 118, 30, 33], ⟨areaIndex (0, 4, 8), false, ((mkRat (418737) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 4, 8⟩), [117, 2, 7, 1, 30], ⟨areaIndex (0, 1, 8), true, ((mkRat (166943) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 6⟩), [118, 10, 24, 117, 120], ⟨areaIndex (3, 6, 8), true, ((mkRat (211941) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [118, 90, 26, 50, 22, 12, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (104071) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [118, 5, 120], ⟨areaIndex (0, 3, 8), true, ((mkRat (7888) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 123, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (197071) 500000))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [23, 122, 27], ⟨areaIndex (3, 6, 7), true, ((mkRat (397941) 1000000))⟩⟩,
    ⟨.barycentric ⟨(1, 3, 7), 6, 0, 2, false⟩, [36, 126, 18, 16, 0, 3, 62], ⟨areaIndex (0, 2, 6), true, ((mkRat (77209) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 7, 4), 8, 0, 4, false⟩, [37, 67, 23, 125, 30, 33], ⟨areaIndex (0, 4, 8), false, ((mkRat (837473) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 1, true⟩, [55, 26, 123, 22, 1, 2, 121], ⟨areaIndex (0, 1, 9), true, ((mkRat (187791) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 1, 3, 6, 9⟩), [119, 129, 1, 11, 57], ⟨areaIndex (0, 1, 6), true, ((mkRat (56449) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨8, 0, 3, 4, 6⟩), [125, 10, 24, 124, 128], ⟨areaIndex (3, 6, 8), true, ((mkRat (211951) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [125, 90, 26, 50, 22, 12, 33], ⟨areaIndex (3, 8, 9), true, ((mkRat (13009) 62500))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [22, 132, 26], ⟨areaIndex (3, 4, 8), true, ((mkRat (12317) 31250))⟩⟩,
    ⟨.relation (.affine (3, 6, 7, 8)), [23, 131, 27], ⟨areaIndex (3, 6, 7), true, ((mkRat (397951) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [23, 132, 28], ⟨areaIndex (3, 7, 9), true, ((mkRat (12317) 31250))⟩⟩]⟩,
   ⟨[⟨.endpoint 111 (0, 1, 3) false, [((mkRat (111763) 125000), []), (-1, [0])]⟩,
    ⟨.endpoint 2 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 21 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 108 (1, 3, 4) true, [((mkRat (173919) 250000), []), (-1, [0]), (1, [0, 3]), (-1, [2, 3])]⟩,
    ⟨.endpoint 127 (0, 2, 6) true, [((mkRat (-77209) 500000), []), (1, [1, 7])]⟩,
    ⟨.endpoint 134 (3, 6, 7) false, [((mkRat (-397951) 1000000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 92 (4, 6, 7) true, [((mkRat (-169557) 500000), []), (1, [3, 7]), (-1, [3, 9]), (-1, [6]), (1, [6, 9]), (-1, [7, 8]), (1, [8])]⟩,
    ⟨.endpoint 130 (0, 1, 6) false, [((mkRat (-56449) 500000), []), (1, [0, 6])]⟩,
    ⟨.endpoint 67 (4, 7, 8) false, [((mkRat (-19787) 125000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 133 (3, 4, 8) false, [((mkRat (-43567) 31250), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 135 (3, 7, 9) true, [((mkRat (-12317) 31250), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 22 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 26 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 9 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 11 (0, 6, 9) true, [((mkRat (-93) 1000), []), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.endpoint 16 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 115 (0, 4, 6) false, [((mkRat (-208889) 1000000), []), (-1, [3, 7]), (1, [6])]⟩,
    ⟨.endpoint 7 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 24 (4, 6, 8) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.relation (.quad (1, 3, 7, 4) [6, 8, 9] false), [((mkRat (-93) 91), []), (-1, [0]), (1, [0, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 3 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 19 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 28 (7, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [8, 11]), (1, [8, 13]), (1, [9, 10]), (-1, [9, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 23 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩],
    [⟨0, 0, false, ((mkRat (111763) 125000))⟩,
    ⟨1, 3, true, ((mkRat (52007) 500000))⟩,
    ⟨2, 2, false, ((mkRat (45087) 200000))⟩,
    ⟨2, 8, true, ((mkRat (219089) 250000))⟩,
    ⟨2, 9, true, ((mkRat (219) 250))⟩,
    ⟨3, 0, false, ((mkRat (870837) 1000000))⟩,
    ⟨4, 7, true, ((mkRat (168431) 1000000))⟩,
    ⟨5, 6, false, ((mkRat (557127) 1000000))⟩,
    ⟨6, 7, false, ((mkRat (77699) 125000))⟩,
    ⟨7, 6, true, ((mkRat (129643) 1000000))⟩,
    ⟨8, 11, false, ((mkRat (25729) 31250))⟩,
    ⟨9, 10, true, ((mkRat (22463) 31250))⟩,
    ⟨9, 11, true, ((mkRat (80641) 125000))⟩,
    ⟨10, 12, false, ((mkRat (561363) 1000000))⟩,
    ⟨11, 12, true, ((mkRat (76411) 200000))⟩,
    ⟨11, 13, true, ((mkRat (64513) 100000))⟩,
    ⟨12, 13, false, ((mkRat (102583) 125000))⟩,
    ⟨13, 7, true, ((mkRat (206567) 1000000))⟩,
    ⟨14, 6, true, ((mkRat (13093) 62500))⟩,
    ⟨15, 7, true, ((mkRat (82607) 250000))⟩,
    ⟨16, 6, true, ((mkRat (121629) 500000))⟩,
    ⟨17, 10, true, ((mkRat (380551) 500000))⟩,
    ⟨18, 7, false, ((mkRat (77113) 125000))⟩,
    ⟨19, 0, false, ((mkRat (862261) 1000000))⟩,
    ⟨20, 1, true, ((mkRat (82507) 200000))⟩,
    ⟨1, 3, true, ((mkRat (21571) 200000))⟩,
    ⟨21, 1, false, ((mkRat (915919) 1000000))⟩,
    ⟨2, 2, false, ((mkRat (2221) 10000))⟩,
    ⟨2, 8, true, ((mkRat (880197) 1000000))⟩,
    ⟨2, 9, true, ((mkRat (175867) 200000))⟩,
    ⟨8, 11, false, ((mkRat (822567) 1000000))⟩,
    ⟨9, 11, true, ((mkRat (647469) 1000000))⟩,
    ⟨11, 12, true, ((mkRat (12169) 31250))⟩,
    ⟨11, 13, true, ((mkRat (647471) 1000000))⟩,
    ⟨12, 13, false, ((mkRat (818733) 1000000))⟩,
    ⟨22, 11, false, ((mkRat (822223) 1000000))⟩,
    ⟨14, 6, true, ((mkRat (270749) 1000000))⟩,
    ⟨17, 10, true, ((mkRat (95479) 125000))⟩,
    ⟨18, 7, false, ((mkRat (609511) 1000000))⟩,
    ⟨19, 0, false, ((mkRat (215417) 250000))⟩,
    ⟨20, 1, true, ((mkRat (41873) 100000))⟩,
    ⟨20, 2, true, ((mkRat (101537) 1000000))⟩,
    ⟨1, 3, true, ((mkRat (10793) 100000))⟩,
    ⟨21, 1, false, ((mkRat (914653) 1000000))⟩,
    ⟨2, 2, false, ((mkRat (44407) 200000))⟩,
    ⟨2, 3, false, ((mkRat (22757) 100000))⟩,
    ⟨2, 8, true, ((mkRat (22009) 25000))⟩,
    ⟨2, 9, true, ((mkRat (439751) 500000))⟩,
    ⟨5, 6, false, ((mkRat (139269) 250000))⟩,
    ⟨23, 10, false, ((mkRat (89649) 100000))⟩,
    ⟨9, 11, true, ((mkRat (647619) 1000000))⟩,
    ⟨10, 12, false, ((mkRat (280657) 500000))⟩,
    ⟨11, 12, true, ((mkRat (391417) 1000000))⟩,
    ⟨11, 13, true, ((mkRat (323809) 500000))⟩,
    ⟨12, 13, false, ((mkRat (818153) 1000000))⟩,
    ⟨22, 11, false, ((mkRat (821419) 1000000))⟩,
    ⟨13, 7, true, ((mkRat (82781) 250000))⟩,
    ⟨14, 6, true, ((mkRat (54417) 200000))⟩,
    ⟨17, 10, true, ((mkRat (763897) 1000000))⟩,
    ⟨18, 7, false, ((mkRat (76127) 125000))⟩,
    ⟨19, 0, false, ((mkRat (430771) 500000))⟩],
    [((mkRat (408507) 1000000), (mkRat (430771) 500000)), ((mkRat (41873) 100000), (mkRat (914653) 1000000)), ((mkRat (101537) 1000000), (mkRat (44407) 200000)), ((mkRat (10793) 100000), (mkRat (22757) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (54417) 200000), (mkRat (139269) 250000)), ((mkRat (82781) 250000), (mkRat (76127) 125000)), ((mkRat (22009) 25000), 1), ((mkRat (439751) 500000), 1), ((mkRat (763897) 1000000), (mkRat (89649) 100000)), ((mkRat (647619) 1000000), (mkRat (821419) 1000000)), ((mkRat (391417) 1000000), (mkRat (280657) 500000)), ((mkRat (323809) 500000), (mkRat (818153) 1000000))]⟩⟩

def mmmm_node_rmmpppStage1 : Stage :=
  ⟨[.box (0, 3, 6) true ((mkRat (-10371681517) 50000000000)),
    .box (0, 3, 8) true ((mkRat (-8971336857) 20000000000)),
    .box (0, 3, 9) true ((mkRat (-52298664601) 100000000000)),
    .box (0, 4, 6) false ((mkRat (-1668640361) 12500000000)),
    .box (0, 4, 8) false ((mkRat (-57696667817) 100000000000)),
    .box (0, 4, 9) false ((mkRat (-20522992179) 100000000000)),
    .box (0, 7, 9) true ((mkRat (-110287281) 12500000000)),
    .box (0, 8, 9) true ((mkRat (-1681973139) 50000000000)),
    .box (1, 2, 8) true ((mkRat (-412180639539) 1000000000000)),
    .box (1, 2, 9) true ((mkRat (-70777978321) 500000000000)),
    .box (1, 3, 8) true ((mkRat (-274594478779) 1000000000000)),
    .box (1, 3, 9) true ((mkRat (-36389911419) 1000000000000)),
    .box (1, 6, 9) true ((mkRat (47489992391) 1000000000000)),
    .box (1, 7, 8) false ((mkRat (10624066497) 200000000000)),
    .box (2, 4, 8) false ((mkRat (-294212005377) 1000000000000)),
    .box (2, 4, 9) false ((mkRat (39134340853) 500000000000)),
    .box (2, 6, 7) false ((mkRat (-362769303) 25000000000)),
    .box (2, 6, 8) false ((mkRat (-326522367) 500000000000)),
    .box (2, 7, 9) true ((mkRat (-7818794867) 50000000000)),
    .box (2, 8, 9) true ((mkRat (-105487576173) 1000000000000)),
    .box (3, 6, 8) false ((mkRat (-97133992573) 1000000000000)),
    .box (3, 6, 9) false ((mkRat (66970711413) 1000000000000)),
    .box (4, 6, 8) true ((mkRat (-46791810991) 500000000000)),
    .box (4, 6, 9) true ((mkRat (13012606961) 250000000000)),
    .box (6, 7, 9) true ((mkRat (44801639893) 500000000000)),
    .box (6, 8, 9) true ((mkRat (42448180463) 1000000000000)),
    .capacity ⟨(0, 7, 9), [6], 8, ((0, 7, 8), false)⟩ true ((mkRat (236950482833) 500000000000)),
    .capacity ⟨(4, 6, 7), [9], 8, ((6, 7, 8), false)⟩ true ((mkRat (14917105333) 25000000000))],
   ⟨[(.cost (0, 1, 4) false [], ((mkRat (93) 1000))),
    (.cost (0, 2, 3) true [], ((mkRat (93) 1000))),
    (.floor (0, 3, 4) true, ((mkRat (18989429901) 20000000000))),
    (.floor (0, 3, 7) true, ((mkRat (657467) 1000000))),
    (.cost (0, 4, 8) false [6, 9], ((mkRat (347) 500))),
    (.cost (0, 6, 7) false [], ((mkRat (93) 1000))),
    (.cost (0, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (0, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (0, 7, 9) true [6], ((mkRat (279) 1000))),
    (.cost (0, 8, 9) true [6], ((mkRat (279) 1000))),
    (.cost (1, 3, 6) true [], ((mkRat (93) 1000))),
    (.cost (2, 3, 7) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 6) true [], ((mkRat (93) 1000))),
    (.cost (3, 4, 7) false [8, 9], ((mkRat (347) 500))),
    (.cost (3, 4, 9) false [], ((mkRat (93) 1000))),
    (.cost (3, 7, 8) true [], ((mkRat (93) 1000))),
    (.cost (4, 6, 8) true [9], ((mkRat (279) 1000))),
    (.cost (4, 6, 9) true [], ((mkRat (93) 1000))),
    (.cost (4, 8, 9) false [], ((mkRat (93) 1000))),
    (.cost (6, 7, 8) false [], ((mkRat (93) 1000))),
    (.cost (6, 8, 9) true [], ((mkRat (93) 1000))),
    (.cost (7, 8, 9) false [], ((mkRat (93) 1000))),
    (.cap (0, 3, 4) true .box, ((mkRat (98904111159) 100000000000))),
    (.cap (0, 3, 7) true .box, ((mkRat (22765272167) 25000000000))),
    (.cap (0, 3, 9) true .box, ((mkRat (778409692071) 1000000000000))),
    (.cap (0, 4, 7) false .box, ((mkRat (45253767457) 50000000000))),
    (.cap (0, 4, 8) false .box, ((mkRat (82659248133) 100000000000))),
    (.cap (3, 4, 7) false .box, ((mkRat (80149188841) 100000000000))),
    (.cap (3, 4, 8) false .box, ((mkRat (54918523061) 100000000000)))], #[⟨.relation (.fan (0, 3, 7) 8), [23, 15, 7], ⟨areaIndex (0, 3, 8), false, ((mkRat (724611) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 4, 8) 9), [26, 18, 9], ⟨areaIndex (0, 4, 9), false, ((mkRat (454593) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [14, 4, 18, 2, 30], ⟨areaIndex (3, 4, 8), true, ((mkRat (336219) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨4, 0, 3, 8, 9⟩), [14, 4, 18, 2, 28], ⟨areaIndex (0, 4, 9), true, ((mkRat (69577) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [31, 8, 18, 3, 14, 7, 25], ⟨areaIndex (3, 8, 9), true, ((mkRat (45189) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [5, 14, 8, 12, 6, 13, 22], ⟨areaIndex (6, 7, 9), true, ((mkRat (25059) 250000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [2, 21, 14, 7, 32, 15, 24], ⟨areaIndex (4, 7, 8), true, ((mkRat (157799) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 7)), [13, 2, 25], ⟨areaIndex (0, 3, 7), true, ((mkRat (184599) 250000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [31, 2, 26], ⟨areaIndex (0, 3, 8), true, ((mkRat (229549) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [14, 2, 30], ⟨areaIndex (0, 3, 9), true, ((mkRat (293939) 500000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [5, 6, 34], ⟨areaIndex (0, 7, 9), true, ((mkRat (71559) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [14, 33, 18], ⟨areaIndex (3, 4, 8), true, ((mkRat (91689) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 7), 8, 3, 4, false⟩, [23, 15, 7, 37, 2, 27], ⟨areaIndex (3, 4, 8), false, ((mkRat (135203) 250000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 3, true⟩, [41, 18, 33, 14, 22, 29], ⟨areaIndex (0, 3, 9), false, ((mkRat (77349) 100000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 4, true⟩, [41, 18, 33, 14, 2, 4], ⟨areaIndex (0, 4, 9), true, ((mkRat (282617) 1000000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 0, 7, true⟩, [41, 18, 33, 14, 36, 25, 7], ⟨areaIndex (0, 7, 9), false, ((mkRat (225413) 500000))⟩⟩,
    ⟨.barycentric ⟨(3, 8, 4), 9, 4, 7, true⟩, [41, 18, 33, 14, 13, 35], ⟨areaIndex (4, 7, 9), true, ((mkRat (73239) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 6, 7, 9⟩), [36, 6, 38, 5, 44], ⟨areaIndex (0, 3, 6), true, ((mkRat (136797) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 6 9), [12, 39, 17, 36, 14, 5, 25], ⟨areaIndex (3, 6, 9), true, ((mkRat (114841) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [40, 39, 18, 36, 14, 7, 25], ⟨areaIndex (3, 8, 9), true, ((mkRat (100709) 500000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [5, 14, 39, 12, 6, 13, 22], ⟨areaIndex (6, 7, 9), true, ((mkRat (25229) 250000))⟩⟩,
    ⟨.relation (.six 7 8 0 3 4 9), [2, 21, 14, 7, 43, 15, 42], ⟨areaIndex (4, 7, 8), true, ((mkRat (159321) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [5, 6, 49], ⟨areaIndex (0, 7, 9), true, ((mkRat (71729) 250000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [14, 48, 18], ⟨areaIndex (3, 4, 8), true, ((mkRat (193709) 500000))⟩⟩,
    ⟨.relation (.affine (4, 6, 7, 9)), [45, 17, 49], ⟨areaIndex (4, 6, 7), true, ((mkRat (170197) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 3, 9), 6, 0, 4, true⟩, [42, 47, 6, 46, 2, 43], ⟨areaIndex (0, 4, 6), true, ((mkRat (53531) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 4), 6, 0, 8, false⟩, [25, 53, 5, 54, 4, 7], ⟨areaIndex (0, 6, 8), true, ((mkRat (93313) 1000000))⟩⟩,
    ⟨.relation (.fan (0, 8, 9) 6), [55, 6, 20], ⟨areaIndex (0, 8, 9), true, ((mkRat (279313) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [52, 51, 18, 36, 14, 7, 25], ⟨areaIndex (3, 8, 9), true, ((mkRat (208243) 1000000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [5, 14, 51, 12, 6, 13, 22], ⟨areaIndex (6, 7, 9), true, ((mkRat (5049) 50000))⟩⟩,
    ⟨.relation (.affine (0, 4, 8, 9)), [18, 26, 56], ⟨areaIndex (0, 4, 9), false, ((mkRat (11357) 25000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [5, 6, 58], ⟨areaIndex (0, 7, 9), true, ((mkRat (14349) 50000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [14, 57, 18], ⟨areaIndex (3, 4, 8), true, ((mkRat (394243) 1000000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [61, 60, 18, 36, 14, 7, 25], ⟨areaIndex (3, 8, 9), true, ((mkRat (42087) 200000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [5, 14, 60, 12, 6, 13, 22], ⟨areaIndex (6, 7, 9), true, ((mkRat (50493) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [14, 2, 59], ⟨areaIndex (0, 3, 9), true, ((mkRat (588191) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [5, 6, 63], ⟨areaIndex (0, 7, 9), true, ((mkRat (143493) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [14, 62, 18], ⟨areaIndex (3, 4, 8), true, ((mkRat (79287) 200000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 0, 3, false⟩, [44, 63, 6, 5, 36, 64], ⟨areaIndex (0, 3, 6), true, ((mkRat (136829) 500000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [2, 6, 67, 43, 42], ⟨areaIndex (0, 4, 6), true, ((mkRat (214147) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 4, 6, 7, 8⟩), [4, 5, 68, 7, 25], ⟨areaIndex (0, 6, 8), true, ((mkRat (18663) 200000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [66, 65, 18, 36, 14, 7, 25], ⟨areaIndex (3, 8, 9), true, ((mkRat (52783) 250000))⟩⟩,
    ⟨.relation (.six 3 4 0 6 7 9), [5, 14, 65, 12, 6, 13, 22], ⟨areaIndex (6, 7, 9), true, ((mkRat (100987) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 7, 9)), [5, 6, 71], ⟨areaIndex (0, 7, 9), true, ((mkRat (286987) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 6, 8, 9)), [69, 6, 20], ⟨areaIndex (0, 8, 9), true, ((mkRat (55863) 200000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [14, 70, 18], ⟨areaIndex (3, 4, 8), true, ((mkRat (99283) 250000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 9, 0, 4, false⟩, [26, 18, 73, 43, 26], ⟨areaIndex (0, 4, 9), false, ((mkRat (227139) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [74, 72, 18, 36, 14, 7, 25], ⟨areaIndex (3, 8, 9), true, ((mkRat (105677) 500000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 9)), [14, 2, 75], ⟨areaIndex (0, 3, 9), true, ((mkRat (588193) 1000000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [14, 76, 18], ⟨areaIndex (3, 4, 8), true, ((mkRat (198677) 500000))⟩⟩,
    ⟨.barycentric ⟨(0, 7, 9), 6, 0, 3, false⟩, [44, 71, 6, 5, 36, 77], ⟨areaIndex (0, 3, 6), true, ((mkRat (273659) 1000000))⟩⟩,
    ⟨.relation (.plucker ⟨0, 3, 4, 6, 9⟩), [2, 6, 79, 43, 42], ⟨areaIndex (0, 4, 6), true, ((mkRat (53537) 250000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [78, 72, 18, 36, 14, 7, 25], ⟨areaIndex (3, 8, 9), true, ((mkRat (6607) 31250))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [14, 81, 18], ⟨areaIndex (3, 4, 8), true, ((mkRat (24839) 62500))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [82, 72, 18, 36, 14, 7, 25], ⟨areaIndex (3, 8, 9), true, ((mkRat (105723) 500000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [14, 83, 18], ⟨areaIndex (3, 4, 8), true, ((mkRat (198723) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [84, 72, 18, 36, 14, 7, 25], ⟨areaIndex (3, 8, 9), true, ((mkRat (211453) 1000000))⟩⟩,
    ⟨.relation (.affine (0, 3, 4, 8)), [84, 2, 26], ⟨areaIndex (0, 3, 8), true, ((mkRat (20813) 40000))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [14, 85, 18], ⟨areaIndex (3, 4, 8), true, ((mkRat (397453) 1000000))⟩⟩,
    ⟨.barycentric ⟨(0, 8, 4), 6, 3, 8, false⟩, [26, 16, 69, 80, 86, 87], ⟨areaIndex (3, 6, 8), true, ((mkRat (110247) 500000))⟩⟩,
    ⟨.relation (.fan (3, 6, 7) 8), [15, 88, 19], ⟨areaIndex (3, 6, 7), true, ((mkRat (203247) 500000))⟩⟩,
    ⟨.relation (.six 0 7 3 4 8 9), [87, 72, 18, 36, 14, 7, 25], ⟨areaIndex (3, 8, 9), true, ((mkRat (3304) 15625))⟩⟩,
    ⟨.relation (.affine (3, 4, 8, 9)), [14, 90, 18], ⟨areaIndex (3, 4, 8), true, ((mkRat (24841) 62500))⟩⟩,
    ⟨.relation (.affine (3, 7, 8, 9)), [15, 90, 21], ⟨areaIndex (3, 7, 9), true, ((mkRat (24841) 62500))⟩⟩]⟩,
   ⟨[⟨.endpoint 1 (0, 2, 3) true, [((mkRat (-93) 1000), []), (1, [1, 2])]⟩,
    ⟨.endpoint 0 (0, 1, 4) false, [((mkRat (-93) 1000), []), (1, [0, 3])]⟩,
    ⟨.endpoint 11 (2, 3, 7) true, [((mkRat (-93) 1000), []), (1, [1, 2]), (-1, [1, 9]), (-1, [2, 8]), (1, [9])]⟩,
    ⟨.endpoint 13 (3, 4, 7) false, [((mkRat (-847) 500), []), (1, [2, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩,
    ⟨.endpoint 89 (3, 6, 7) false, [((mkRat (-203247) 500000), []), (1, [2, 6]), (-1, [2, 8]), (-1, [6, 9]), (-1, [7]), (1, [7, 8]), (1, [9])]⟩,
    ⟨.endpoint 15 (3, 7, 8) true, [((mkRat (-93) 1000), []), (-1, [2, 8]), (1, [2, 10]), (1, [8, 11]), (1, [9]), (-1, [9, 10]), (-1, [11])]⟩,
    ⟨.endpoint 50 (4, 7, 8) false, [((mkRat (-159321) 1000000), []), (-1, [3, 9]), (1, [3, 11]), (1, [8]), (-1, [8, 11]), (1, [9, 10]), (-1, [10])]⟩,
    ⟨.endpoint 91 (3, 4, 8) false, [((mkRat (-87341) 62500), []), (1, [2, 3]), (-1, [2, 10]), (-1, [3, 11]), (1, [10]), (1, [11])]⟩,
    ⟨.endpoint 92 (3, 7, 9) true, [((mkRat (-24841) 62500), []), (-1, [2, 8]), (1, [2, 12]), (1, [8, 13]), (1, [9]), (-1, [9, 12]), (-1, [13])]⟩,
    ⟨.endpoint 14 (3, 4, 9) false, [((mkRat (-1093) 1000), []), (1, [2, 3]), (-1, [2, 12]), (-1, [3, 13]), (1, [12]), (1, [13])]⟩,
    ⟨.endpoint 18 (4, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [3, 11]), (1, [3, 13]), (1, [10]), (-1, [10, 13]), (1, [11, 12]), (-1, [12])]⟩,
    ⟨.endpoint 21 (7, 8, 9) false, [((mkRat (-93) 1000), []), (-1, [8, 11]), (1, [8, 13]), (1, [9, 10]), (-1, [9, 12]), (-1, [10, 13]), (1, [11, 12])]⟩,
    ⟨.endpoint 5 (0, 6, 7) false, [((mkRat (-93) 1000), []), (-1, [6, 9]), (1, [7, 8])]⟩,
    ⟨.endpoint 6 (0, 6, 9) true, [((mkRat (-93) 1000), []), (1, [6, 13]), (-1, [7, 12])]⟩,
    ⟨.endpoint 10 (1, 3, 6) true, [((mkRat (-93) 1000), []), (-1, [0]), (1, [0, 6]), (-1, [2, 6]), (1, [7])]⟩,
    ⟨.endpoint 4 (0, 4, 8) false, [((mkRat (-347) 500), []), (-1, [3, 11]), (1, [10])]⟩,
    ⟨.endpoint 16 (4, 6, 8) true, [((mkRat (-279) 1000), []), (1, [3, 7]), (-1, [3, 11]), (-1, [6]), (1, [6, 11]), (-1, [7, 10]), (1, [10])]⟩,
    ⟨.relation (.quad (1, 3, 7, 4) [6, 8, 9] false), [((mkRat (-93) 91), []), (-1, [0]), (1, [0, 3]), (-1, [2, 8]), (-1, [3, 9]), (1, [8]), (1, [9])]⟩],
    [⟨0, 1, true, ((mkRat (104713) 250000))⟩,
    ⟨0, 2, true, ((mkRat (101677) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (81733) 200000))⟩,
    ⟨1, 3, true, ((mkRat (21589) 200000))⟩,
    ⟨2, 1, false, ((mkRat (228651) 250000))⟩,
    ⟨3, 2, false, ((mkRat (111011) 500000))⟩,
    ⟨3, 3, false, ((mkRat (4549) 20000))⟩,
    ⟨3, 8, true, ((mkRat (176099) 200000))⟩,
    ⟨3, 9, true, ((mkRat (175931) 200000))⟩,
    ⟨4, 6, false, ((mkRat (547497) 1000000))⟩,
    ⟨5, 10, false, ((mkRat (448237) 500000))⟩,
    ⟨6, 11, false, ((mkRat (821401) 1000000))⟩,
    ⟨7, 11, true, ((mkRat (651481) 1000000))⟩,
    ⟨8, 12, false, ((mkRat (278779) 500000))⟩,
    ⟨9, 12, true, ((mkRat (392049) 1000000))⟩,
    ⟨9, 13, true, ((mkRat (651481) 1000000))⟩,
    ⟨10, 13, false, ((mkRat (817711) 1000000))⟩,
    ⟨11, 11, false, ((mkRat (410501) 500000))⟩,
    ⟨12, 7, true, ((mkRat (16617) 50000))⟩,
    ⟨13, 6, true, ((mkRat (273071) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (333589) 1000000))⟩,
    ⟨15, 10, true, ((mkRat (191081) 250000))⟩,
    ⟨16, 7, false, ((mkRat (608693) 1000000))⟩,
    ⟨17, 0, false, ((mkRat (430691) 500000))⟩,
    ⟨0, 1, true, ((mkRat (418877) 1000000))⟩,
    ⟨1, 0, true, ((mkRat (408881) 1000000))⟩,
    ⟨1, 3, true, ((mkRat (53983) 500000))⟩,
    ⟨2, 1, false, ((mkRat (182913) 200000))⟩,
    ⟨3, 2, false, ((mkRat (222003) 1000000))⟩,
    ⟨3, 8, true, ((mkRat (220129) 250000))⟩,
    ⟨3, 9, true, ((mkRat (439837) 500000))⟩,
    ⟨7, 11, true, ((mkRat (325747) 500000))⟩,
    ⟨9, 12, true, ((mkRat (78501) 200000))⟩,
    ⟨9, 13, true, ((mkRat (325747) 500000))⟩,
    ⟨10, 13, false, ((mkRat (817463) 1000000))⟩,
    ⟨11, 11, false, ((mkRat (820827) 1000000))⟩,
    ⟨13, 6, true, ((mkRat (273939) 1000000))⟩,
    ⟨14, 7, true, ((mkRat (333687) 1000000))⟩,
    ⟨15, 10, true, ((mkRat (764339) 1000000))⟩,
    ⟨16, 7, false, ((mkRat (304227) 500000))⟩,
    ⟨0, 1, true, ((mkRat (418913) 1000000))⟩,
    ⟨0, 2, true, ((mkRat (101687) 1000000))⟩,
    ⟨3, 9, true, ((mkRat (219921) 250000))⟩,
    ⟨9, 12, true, ((mkRat (196377) 500000))⟩,
    ⟨10, 13, false, ((mkRat (12771) 15625))⟩,
    ⟨11, 11, false, ((mkRat (12824) 15625))⟩,
    ⟨12, 7, true, ((mkRat (333979) 1000000))⟩,
    ⟨13, 6, true, ((mkRat (68567) 250000))⟩,
    ⟨16, 7, false, ((mkRat (15209) 25000))⟩,
    ⟨17, 0, false, ((mkRat (107671) 125000))⟩],
    [((mkRat (408881) 1000000), (mkRat (107671) 125000)), ((mkRat (418913) 1000000), (mkRat (182913) 200000)), ((mkRat (101687) 1000000), (mkRat (222003) 1000000)), ((mkRat (53983) 500000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (68567) 250000), (mkRat (547497) 1000000)), ((mkRat (333979) 1000000), (mkRat (15209) 25000)), ((mkRat (220129) 250000), 1), ((mkRat (219921) 250000), 1), ((mkRat (764339) 1000000), (mkRat (448237) 500000)), ((mkRat (325747) 500000), (mkRat (12824) 15625)), ((mkRat (196377) 500000), (mkRat (278779) 500000)), ((mkRat (325747) 500000), (mkRat (12771) 15625))]⟩⟩

def mmmm_node_rmmpppStage0Input : Box := [((mkRat (408507) 1000000), (mkRat (573) 625)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (11383) 50000)), ((mkRat (101433) 1000000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103489) 1000000), (mkRat (851017) 1000000)), ((mkRat (20699) 200000), (mkRat (851027) 1000000)), ((mkRat (34951) 40000), 1), ((mkRat (34951) 40000), 1), ((mkRat (9028) 15625), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (417011) 500000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))]

def mmmm_node_rmmpppStage0Facts0 : List SFact := (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))

def mmmm_node_rmmpppStage0SignData1 : List SignStep := (mmmm_node_rmmpppStage0.signs.drop 0).take 8
def mmmm_node_rmmpppStage0Facts1 : List SFact := mmmm_node_rmmpppStage0SignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rmmpppStage0Facts0
theorem mmmm_node_rmmpppStage0Signs1_checked :
    replaySigns .mmmm mmmm_node_rmmpppStage0Input mmmm_node_rmmpppStage0Facts0 mmmm_node_rmmpppStage0SignData1 = some mmmm_node_rmmpppStage0Facts1 := by
  decide +kernel

def mmmm_node_rmmpppStage0SignData2 : List SignStep := (mmmm_node_rmmpppStage0.signs.drop 8).take 8
def mmmm_node_rmmpppStage0Facts2 : List SFact := mmmm_node_rmmpppStage0SignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rmmpppStage0Facts1
theorem mmmm_node_rmmpppStage0Signs2_checked :
    replaySigns .mmmm mmmm_node_rmmpppStage0Input mmmm_node_rmmpppStage0Facts1 mmmm_node_rmmpppStage0SignData2 = some mmmm_node_rmmpppStage0Facts2 := by
  decide +kernel

def mmmm_node_rmmpppStage0SignData3 : List SignStep := (mmmm_node_rmmpppStage0.signs.drop 16).take 8
def mmmm_node_rmmpppStage0Facts3 : List SFact := mmmm_node_rmmpppStage0SignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rmmpppStage0Facts2
theorem mmmm_node_rmmpppStage0Signs3_checked :
    replaySigns .mmmm mmmm_node_rmmpppStage0Input mmmm_node_rmmpppStage0Facts2 mmmm_node_rmmpppStage0SignData3 = some mmmm_node_rmmpppStage0Facts3 := by
  decide +kernel

def mmmm_node_rmmpppStage0SignData4 : List SignStep := (mmmm_node_rmmpppStage0.signs.drop 24).take 4
def mmmm_node_rmmpppStage0Facts4 : List SFact := mmmm_node_rmmpppStage0SignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rmmpppStage0Facts3
theorem mmmm_node_rmmpppStage0Signs4_checked :
    replaySigns .mmmm mmmm_node_rmmpppStage0Input mmmm_node_rmmpppStage0Facts3 mmmm_node_rmmpppStage0SignData4 = some mmmm_node_rmmpppStage0Facts4 := by
  decide +kernel

theorem mmmm_node_rmmpppStage0Signs_checked :
    replaySigns .mmmm mmmm_node_rmmpppStage0Input mmmm_node_rmmpppStage0Facts0 mmmm_node_rmmpppStage0.signs = some mmmm_node_rmmpppStage0Facts4 := by
  let chunks := mmmm_node_rmmpppStage0SignData1 ++ (mmmm_node_rmmpppStage0SignData2 ++ (mmmm_node_rmmpppStage0SignData3 ++ (mmmm_node_rmmpppStage0SignData4)))
  have hSteps : chunks = mmmm_node_rmmpppStage0.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmmm mmmm_node_rmmpppStage0Input mmmm_node_rmmpppStage0Facts0 steps = some mmmm_node_rmmpppStage0Facts4)
    hSteps (replaySigns_compose mmmm_node_rmmpppStage0Signs1_checked (replaySigns_compose mmmm_node_rmmpppStage0Signs2_checked (replaySigns_compose mmmm_node_rmmpppStage0Signs3_checked (mmmm_node_rmmpppStage0Signs4_checked))))

theorem mmmm_node_rmmpppStage0Seeds0_checked :
    (listSlice mmmm_node_rmmpppStage0.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpppStage0Input mmmm_node_rmmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage0Seeds1_checked :
    (listSlice mmmm_node_rmmpppStage0.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpppStage0Input mmmm_node_rmmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage0Seeds2_checked :
    (listSlice mmmm_node_rmmpppStage0.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpppStage0Input mmmm_node_rmmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage0Seeds3_checked :
    (listSlice mmmm_node_rmmpppStage0.area.seeds (24,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpppStage0Input mmmm_node_rmmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage0Seeds4_checked :
    (listSlice mmmm_node_rmmpppStage0.area.seeds (32,7)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpppStage0Input mmmm_node_rmmpppStage0Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage0Seeds_checked : mmmm_node_rmmpppStage0.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpppStage0Input mmmm_node_rmmpppStage0Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 8), (32, 7)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmpppStage0Seeds0_checked, mmmm_node_rmmpppStage0Seeds1_checked, mmmm_node_rmmpppStage0Seeds2_checked, mmmm_node_rmmpppStage0Seeds3_checked, mmmm_node_rmmpppStage0Seeds4_checked]

def mmmm_node_rmmpppStage0Records : Array Endpoint := #[⟨12, true, ((mkRat (166876335021) 1000000000000))⟩,
    ⟨13, true, ((mkRat (408507) 1000000))⟩,
    ⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨24, true, ((mkRat (408503) 1000000))⟩,
    ⟨34, true, ((mkRat (23704284493) 25000000000))⟩,
    ⟨37, true, ((mkRat (129223) 200000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨49, true, ((mkRat (48003155567) 250000000000))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨68, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨134, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨149, true, ((mkRat (93) 1000))⟩,
    ⟨167, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨14, false, ((mkRat (65224017) 312500000))⟩,
    ⟨34, false, ((mkRat (197942228729) 200000000000))⟩,
    ⟨37, false, ((mkRat (7290949063) 8000000000))⟩,
    ⟨39, false, ((mkRat (7864269583) 10000000000))⟩,
    ⟨47, false, ((mkRat (36454815217) 40000000000))⟩,
    ⟨48, false, ((mkRat (33768915839) 40000000000))⟩,
    ⟨79, false, ((mkRat (986153559) 2000000000))⟩,
    ⟨137, false, ((mkRat (179713) 200000))⟩,
    ⟨347, false, ((mkRat (161484171271) 200000000000))⟩,
    ⟨348, false, ((mkRat (565280619589) 1000000000000))⟩,
    ⟨38, false, ((mkRat (725369) 1000000))⟩,
    ⟨49, false, ((mkRat (472223) 1000000))⟩,
    ⟨39, true, ((mkRat (426393) 1000000))⟩,
    ⟨36, true, ((mkRat (202287) 1000000))⟩,
    ⟨348, true, ((mkRat (32341) 100000))⟩,
    ⟨49, true, ((mkRat (27017) 100000))⟩,
    ⟨369, true, ((mkRat (25973) 250000))⟩,
    ⟨389, true, ((mkRat (43607) 250000))⟩,
    ⟨679, true, ((mkRat (12521) 125000))⟩,
    ⟨478, true, ((mkRat (77537) 500000))⟩,
    ⟨47, true, ((mkRat (365401) 500000))⟩,
    ⟨37, true, ((mkRat (1827) 2500))⟩,
    ⟨38, true, ((mkRat (213679) 500000))⟩,
    ⟨39, true, ((mkRat (142237) 250000))⟩,
    ⟨79, true, ((mkRat (35771) 125000))⟩,
    ⟨348, true, ((mkRat (90107) 250000))⟩,
    ⟨348, false, ((mkRat (13647) 25000))⟩,
    ⟨146, true, ((mkRat (22999) 200000))⟩,
    ⟨39, false, ((mkRat (388031) 500000))⟩,
    ⟨49, true, ((mkRat (279771) 1000000))⟩,
    ⟨79, false, ((mkRat (460487) 1000000))⟩,
    ⟨479, true, ((mkRat (72327) 500000))⟩,
    ⟨134, true, ((mkRat (60199) 200000))⟩,
    ⟨27, true, ((mkRat (92577) 250000))⟩,
    ⟨36, true, ((mkRat (262497) 1000000))⟩,
    ⟨369, true, ((mkRat (22653) 200000))⟩,
    ⟨389, true, ((mkRat (197237) 1000000))⟩,
    ⟨679, true, ((mkRat (50421) 500000))⟩,
    ⟨478, true, ((mkRat (19787) 125000))⟩,
    ⟨79, true, ((mkRat (143421) 500000))⟩,
    ⟨348, true, ((mkRat (383237) 1000000))⟩,
    ⟨467, true, ((mkRat (5289) 15625))⟩,
    ⟨46, true, ((mkRat (41651) 200000))⟩,
    ⟨146, true, ((mkRat (4717) 40000))⟩,
    ⟨36, true, ((mkRat (65937) 250000))⟩,
    ⟨479, true, ((mkRat (145203) 1000000))⟩,
    ⟨134, true, ((mkRat (12157) 40000))⟩,
    ⟨46, true, ((mkRat (104353) 500000))⟩,
    ⟨369, true, ((mkRat (56667) 500000))⟩,
    ⟨389, true, ((mkRat (102341) 500000))⟩,
    ⟨679, true, ((mkRat (20181) 200000))⟩,
    ⟨79, true, ((mkRat (57381) 200000))⟩,
    ⟨348, true, ((mkRat (195341) 500000))⟩,
    ⟨467, true, ((mkRat (84777) 250000))⟩,
    ⟨146, true, ((mkRat (29569) 250000))⟩,
    ⟨36, true, ((mkRat (26411) 100000))⟩,
    ⟨134, true, ((mkRat (76069) 250000))⟩,
    ⟨46, true, ((mkRat (52209) 250000))⟩,
    ⟨369, true, ((mkRat (5667) 50000))⟩,
    ⟨389, true, ((mkRat (207053) 1000000))⟩,
    ⟨679, true, ((mkRat (100911) 1000000))⟩,
    ⟨79, true, ((mkRat (286911) 1000000))⟩,
    ⟨348, true, ((mkRat (393053) 1000000))⟩,
    ⟨467, true, ((mkRat (169557) 500000))⟩,
    ⟨146, true, ((mkRat (59159) 500000))⟩,
    ⟨36, true, ((mkRat (132107) 500000))⟩,
    ⟨134, true, ((mkRat (152159) 500000))⟩,
    ⟨46, true, ((mkRat (104437) 500000))⟩,
    ⟨369, true, ((mkRat (113341) 1000000))⟩,
    ⟨389, true, ((mkRat (103901) 500000))⟩,
    ⟨348, true, ((mkRat (196901) 500000))⟩,
    ⟨146, true, ((mkRat (118323) 1000000))⟩,
    ⟨36, true, ((mkRat (66061) 250000))⟩,
    ⟨134, true, ((mkRat (304323) 1000000))⟩,
    ⟨46, true, ((mkRat (41777) 200000))⟩,
    ⟨389, true, ((mkRat (208037) 1000000))⟩,
    ⟨348, true, ((mkRat (394037) 1000000))⟩,
    ⟨146, true, ((mkRat (29581) 250000))⟩,
    ⟨36, true, ((mkRat (264253) 1000000))⟩,
    ⟨134, true, ((mkRat (76081) 250000))⟩,
    ⟨46, true, ((mkRat (26111) 125000))⟩,
    ⟨389, true, ((mkRat (208111) 1000000))⟩,
    ⟨13, false, ((mkRat (111763) 125000))⟩,
    ⟨348, true, ((mkRat (394111) 1000000))⟩,
    ⟨36, true, ((mkRat (4129) 15625))⟩,
    ⟨48, false, ((mkRat (209369) 250000))⟩,
    ⟨46, true, ((mkRat (208889) 1000000))⟩,
    ⟨389, true, ((mkRat (41627) 200000))⟩,
    ⟨38, true, ((mkRat (252403) 500000))⟩,
    ⟨348, true, ((mkRat (78827) 200000))⟩,
    ⟨36, true, ((mkRat (264257) 1000000))⟩,
    ⟨48, false, ((mkRat (418737) 500000))⟩,
    ⟨18, true, ((mkRat (166943) 500000))⟩,
    ⟨368, true, ((mkRat (211941) 1000000))⟩,
    ⟨389, true, ((mkRat (104071) 500000))⟩,
    ⟨38, true, ((mkRat (7888) 15625))⟩,
    ⟨348, true, ((mkRat (197071) 500000))⟩,
    ⟨367, true, ((mkRat (397941) 1000000))⟩,
    ⟨26, true, ((mkRat (77209) 500000))⟩,
    ⟨48, false, ((mkRat (837473) 1000000))⟩,
    ⟨19, true, ((mkRat (187791) 1000000))⟩,
    ⟨16, true, ((mkRat (56449) 500000))⟩,
    ⟨368, true, ((mkRat (211951) 1000000))⟩,
    ⟨389, true, ((mkRat (13009) 62500))⟩,
    ⟨348, true, ((mkRat (12317) 31250))⟩,
    ⟨367, true, ((mkRat (397951) 1000000))⟩,
    ⟨379, true, ((mkRat (12317) 31250))⟩]
theorem mmmm_node_rmmpppStage0Records_eq : mmmm_node_rmmpppStage0Records = mmmm_node_rmmpppStage0.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rmmpppStage0Area0_checked :
    mmmm_node_rmmpppStage0.area.checkSlice .mmmm mmmm_node_rmmpppStage0Input mmmm_node_rmmpppStage0Facts4 mmmm_node_rmmpppStage0Records (0,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage0Area1_checked :
    mmmm_node_rmmpppStage0.area.checkSlice .mmmm mmmm_node_rmmpppStage0Input mmmm_node_rmmpppStage0Facts4 mmmm_node_rmmpppStage0Records (12,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage0Area2_checked :
    mmmm_node_rmmpppStage0.area.checkSlice .mmmm mmmm_node_rmmpppStage0Input mmmm_node_rmmpppStage0Facts4 mmmm_node_rmmpppStage0Records (24,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage0Area3_checked :
    mmmm_node_rmmpppStage0.area.checkSlice .mmmm mmmm_node_rmmpppStage0Input mmmm_node_rmmpppStage0Facts4 mmmm_node_rmmpppStage0Records (36,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage0Area4_checked :
    mmmm_node_rmmpppStage0.area.checkSlice .mmmm mmmm_node_rmmpppStage0Input mmmm_node_rmmpppStage0Facts4 mmmm_node_rmmpppStage0Records (48,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage0Area5_checked :
    mmmm_node_rmmpppStage0.area.checkSlice .mmmm mmmm_node_rmmpppStage0Input mmmm_node_rmmpppStage0Facts4 mmmm_node_rmmpppStage0Records (60,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage0Area6_checked :
    mmmm_node_rmmpppStage0.area.checkSlice .mmmm mmmm_node_rmmpppStage0Input mmmm_node_rmmpppStage0Facts4 mmmm_node_rmmpppStage0Records (72,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage0Area7_checked :
    mmmm_node_rmmpppStage0.area.checkSlice .mmmm mmmm_node_rmmpppStage0Input mmmm_node_rmmpppStage0Facts4 mmmm_node_rmmpppStage0Records (84,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage0Area8_checked :
    mmmm_node_rmmpppStage0.area.checkSlice .mmmm mmmm_node_rmmpppStage0Input mmmm_node_rmmpppStage0Facts4 mmmm_node_rmmpppStage0Records (96,1) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage0Area_checked :
    mmmm_node_rmmpppStage0.area.check .mmmm mmmm_node_rmmpppStage0Input mmmm_node_rmmpppStage0Facts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rmmpppStage0Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 12), (72, 12), (84, 12), (96, 1)] mmmm_node_rmmpppStage0Records_eq (by decide +kernel) mmmm_node_rmmpppStage0Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmpppStage0Area0_checked, mmmm_node_rmmpppStage0Area1_checked, mmmm_node_rmmpppStage0Area2_checked, mmmm_node_rmmpppStage0Area3_checked, mmmm_node_rmmpppStage0Area4_checked, mmmm_node_rmmpppStage0Area5_checked, mmmm_node_rmmpppStage0Area6_checked, mmmm_node_rmmpppStage0Area7_checked, mmmm_node_rmmpppStage0Area8_checked]

theorem mmmm_node_rmmpppStage0Factors0_checked :
    (listSlice mmmm_node_rmmpppStage0.coordinate.factors (0,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmpppStage0Input mmmm_node_rmmpppStage0Facts4 mmmm_node_rmmpppStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage0Factors1_checked :
    (listSlice mmmm_node_rmmpppStage0.coordinate.factors (8,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmpppStage0Input mmmm_node_rmmpppStage0Facts4 mmmm_node_rmmpppStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage0Factors2_checked :
    (listSlice mmmm_node_rmmpppStage0.coordinate.factors (16,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmpppStage0Input mmmm_node_rmmpppStage0Facts4 mmmm_node_rmmpppStage0Records) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage0Factors_checked : mmmm_node_rmmpppStage0.coordinate.factors.all (CoordinateFactor.check .mmmm mmmm_node_rmmpppStage0Input mmmm_node_rmmpppStage0Facts4 mmmm_node_rmmpppStage0Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmpppStage0Factors0_checked, mmmm_node_rmmpppStage0Factors1_checked, mmmm_node_rmmpppStage0Factors2_checked]

def mmmm_node_rmmpppStage0CutData1 : List Cut := (mmmm_node_rmmpppStage0.coordinate.updates.drop 0).take 5
def mmmm_node_rmmpppStage0CutBox1 : Box := [((mkRat (408507) 1000000), (mkRat (111763) 125000)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (45087) 200000)), ((mkRat (52007) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (103489) 1000000), (mkRat (851017) 1000000)), ((mkRat (20699) 200000), (mkRat (851027) 1000000)), ((mkRat (219089) 250000), 1), ((mkRat (219) 250), 1), ((mkRat (9028) 15625), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (417011) 500000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))]
theorem mmmm_node_rmmpppStage0Cut1_checked : fastRefineBox (mmmm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppStage0Input mmmm_node_rmmpppStage0CutData1 = some mmmm_node_rmmpppStage0CutBox1 := by
  decide +kernel

def mmmm_node_rmmpppStage0CutData2 : List Cut := (mmmm_node_rmmpppStage0.coordinate.updates.drop 5).take 5
def mmmm_node_rmmpppStage0CutBox2 : Box := [((mkRat (408507) 1000000), (mkRat (870837) 1000000)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (45087) 200000)), ((mkRat (52007) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (129643) 1000000), (mkRat (557127) 1000000)), ((mkRat (168431) 1000000), (mkRat (77699) 125000)), ((mkRat (219089) 250000), 1), ((mkRat (219) 250), 1), ((mkRat (9028) 15625), (mkRat (112063) 125000)), ((mkRat (20617) 40000), (mkRat (417011) 500000)), ((mkRat (18991) 50000), (mkRat (86189) 125000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))]
theorem mmmm_node_rmmpppStage0Cut2_checked : fastRefineBox (mmmm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppStage0CutBox1 mmmm_node_rmmpppStage0CutData2 = some mmmm_node_rmmpppStage0CutBox2 := by
  decide +kernel

def mmmm_node_rmmpppStage0CutData3 : List Cut := (mmmm_node_rmmpppStage0.coordinate.updates.drop 10).take 5
def mmmm_node_rmmpppStage0CutBox3 : Box := [((mkRat (408507) 1000000), (mkRat (870837) 1000000)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (45087) 200000)), ((mkRat (52007) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (129643) 1000000), (mkRat (557127) 1000000)), ((mkRat (168431) 1000000), (mkRat (77699) 125000)), ((mkRat (219089) 250000), 1), ((mkRat (219) 250), 1), ((mkRat (22463) 31250), (mkRat (112063) 125000)), ((mkRat (80641) 125000), (mkRat (25729) 31250)), ((mkRat (76411) 200000), (mkRat (561363) 1000000)), ((mkRat (25771) 50000), (mkRat (412477) 500000))]
theorem mmmm_node_rmmpppStage0Cut3_checked : fastRefineBox (mmmm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppStage0CutBox2 mmmm_node_rmmpppStage0CutData3 = some mmmm_node_rmmpppStage0CutBox3 := by
  decide +kernel

def mmmm_node_rmmpppStage0CutData4 : List Cut := (mmmm_node_rmmpppStage0.coordinate.updates.drop 15).take 5
def mmmm_node_rmmpppStage0CutBox4 : Box := [((mkRat (408507) 1000000), (mkRat (870837) 1000000)), ((mkRat (408503) 1000000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (45087) 200000)), ((mkRat (52007) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (13093) 62500), (mkRat (557127) 1000000)), ((mkRat (82607) 250000), (mkRat (77699) 125000)), ((mkRat (219089) 250000), 1), ((mkRat (219) 250), 1), ((mkRat (22463) 31250), (mkRat (112063) 125000)), ((mkRat (80641) 125000), (mkRat (25729) 31250)), ((mkRat (76411) 200000), (mkRat (561363) 1000000)), ((mkRat (64513) 100000), (mkRat (102583) 125000))]
theorem mmmm_node_rmmpppStage0Cut4_checked : fastRefineBox (mmmm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppStage0CutBox3 mmmm_node_rmmpppStage0CutData4 = some mmmm_node_rmmpppStage0CutBox4 := by
  decide +kernel

def mmmm_node_rmmpppStage0CutData5 : List Cut := (mmmm_node_rmmpppStage0.coordinate.updates.drop 20).take 5
def mmmm_node_rmmpppStage0CutBox5 : Box := [((mkRat (408507) 1000000), (mkRat (862261) 1000000)), ((mkRat (82507) 200000), (mkRat (916799) 1000000)), ((mkRat (20287) 200000), (mkRat (45087) 200000)), ((mkRat (52007) 500000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (121629) 500000), (mkRat (557127) 1000000)), ((mkRat (82607) 250000), (mkRat (77113) 125000)), ((mkRat (219089) 250000), 1), ((mkRat (219) 250), 1), ((mkRat (380551) 500000), (mkRat (112063) 125000)), ((mkRat (80641) 125000), (mkRat (25729) 31250)), ((mkRat (76411) 200000), (mkRat (561363) 1000000)), ((mkRat (64513) 100000), (mkRat (102583) 125000))]
theorem mmmm_node_rmmpppStage0Cut5_checked : fastRefineBox (mmmm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppStage0CutBox4 mmmm_node_rmmpppStage0CutData5 = some mmmm_node_rmmpppStage0CutBox5 := by
  decide +kernel

def mmmm_node_rmmpppStage0CutData6 : List Cut := (mmmm_node_rmmpppStage0.coordinate.updates.drop 25).take 5
def mmmm_node_rmmpppStage0CutBox6 : Box := [((mkRat (408507) 1000000), (mkRat (862261) 1000000)), ((mkRat (82507) 200000), (mkRat (915919) 1000000)), ((mkRat (20287) 200000), (mkRat (2221) 10000)), ((mkRat (21571) 200000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (121629) 500000), (mkRat (557127) 1000000)), ((mkRat (82607) 250000), (mkRat (77113) 125000)), ((mkRat (880197) 1000000), 1), ((mkRat (175867) 200000), 1), ((mkRat (380551) 500000), (mkRat (112063) 125000)), ((mkRat (80641) 125000), (mkRat (25729) 31250)), ((mkRat (76411) 200000), (mkRat (561363) 1000000)), ((mkRat (64513) 100000), (mkRat (102583) 125000))]
theorem mmmm_node_rmmpppStage0Cut6_checked : fastRefineBox (mmmm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppStage0CutBox5 mmmm_node_rmmpppStage0CutData6 = some mmmm_node_rmmpppStage0CutBox6 := by
  decide +kernel

def mmmm_node_rmmpppStage0CutData7 : List Cut := (mmmm_node_rmmpppStage0.coordinate.updates.drop 30).take 5
def mmmm_node_rmmpppStage0CutBox7 : Box := [((mkRat (408507) 1000000), (mkRat (862261) 1000000)), ((mkRat (82507) 200000), (mkRat (915919) 1000000)), ((mkRat (20287) 200000), (mkRat (2221) 10000)), ((mkRat (21571) 200000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (121629) 500000), (mkRat (557127) 1000000)), ((mkRat (82607) 250000), (mkRat (77113) 125000)), ((mkRat (880197) 1000000), 1), ((mkRat (175867) 200000), 1), ((mkRat (380551) 500000), (mkRat (112063) 125000)), ((mkRat (647469) 1000000), (mkRat (822567) 1000000)), ((mkRat (12169) 31250), (mkRat (561363) 1000000)), ((mkRat (647471) 1000000), (mkRat (818733) 1000000))]
theorem mmmm_node_rmmpppStage0Cut7_checked : fastRefineBox (mmmm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppStage0CutBox6 mmmm_node_rmmpppStage0CutData7 = some mmmm_node_rmmpppStage0CutBox7 := by
  decide +kernel

def mmmm_node_rmmpppStage0CutData8 : List Cut := (mmmm_node_rmmpppStage0.coordinate.updates.drop 35).take 5
def mmmm_node_rmmpppStage0CutBox8 : Box := [((mkRat (408507) 1000000), (mkRat (215417) 250000)), ((mkRat (82507) 200000), (mkRat (915919) 1000000)), ((mkRat (20287) 200000), (mkRat (2221) 10000)), ((mkRat (21571) 200000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (270749) 1000000), (mkRat (557127) 1000000)), ((mkRat (82607) 250000), (mkRat (609511) 1000000)), ((mkRat (880197) 1000000), 1), ((mkRat (175867) 200000), 1), ((mkRat (95479) 125000), (mkRat (112063) 125000)), ((mkRat (647469) 1000000), (mkRat (822223) 1000000)), ((mkRat (12169) 31250), (mkRat (561363) 1000000)), ((mkRat (647471) 1000000), (mkRat (818733) 1000000))]
theorem mmmm_node_rmmpppStage0Cut8_checked : fastRefineBox (mmmm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppStage0CutBox7 mmmm_node_rmmpppStage0CutData8 = some mmmm_node_rmmpppStage0CutBox8 := by
  decide +kernel

def mmmm_node_rmmpppStage0CutData9 : List Cut := (mmmm_node_rmmpppStage0.coordinate.updates.drop 40).take 5
def mmmm_node_rmmpppStage0CutBox9 : Box := [((mkRat (408507) 1000000), (mkRat (215417) 250000)), ((mkRat (41873) 100000), (mkRat (914653) 1000000)), ((mkRat (101537) 1000000), (mkRat (44407) 200000)), ((mkRat (10793) 100000), (mkRat (113829) 500000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (270749) 1000000), (mkRat (557127) 1000000)), ((mkRat (82607) 250000), (mkRat (609511) 1000000)), ((mkRat (880197) 1000000), 1), ((mkRat (175867) 200000), 1), ((mkRat (95479) 125000), (mkRat (112063) 125000)), ((mkRat (647469) 1000000), (mkRat (822223) 1000000)), ((mkRat (12169) 31250), (mkRat (561363) 1000000)), ((mkRat (647471) 1000000), (mkRat (818733) 1000000))]
theorem mmmm_node_rmmpppStage0Cut9_checked : fastRefineBox (mmmm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppStage0CutBox8 mmmm_node_rmmpppStage0CutData9 = some mmmm_node_rmmpppStage0CutBox9 := by
  decide +kernel

def mmmm_node_rmmpppStage0CutData10 : List Cut := (mmmm_node_rmmpppStage0.coordinate.updates.drop 45).take 5
def mmmm_node_rmmpppStage0CutBox10 : Box := [((mkRat (408507) 1000000), (mkRat (215417) 250000)), ((mkRat (41873) 100000), (mkRat (914653) 1000000)), ((mkRat (101537) 1000000), (mkRat (44407) 200000)), ((mkRat (10793) 100000), (mkRat (22757) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (270749) 1000000), (mkRat (139269) 250000)), ((mkRat (82607) 250000), (mkRat (609511) 1000000)), ((mkRat (22009) 25000), 1), ((mkRat (439751) 500000), 1), ((mkRat (95479) 125000), (mkRat (89649) 100000)), ((mkRat (647469) 1000000), (mkRat (822223) 1000000)), ((mkRat (12169) 31250), (mkRat (561363) 1000000)), ((mkRat (647471) 1000000), (mkRat (818733) 1000000))]
theorem mmmm_node_rmmpppStage0Cut10_checked : fastRefineBox (mmmm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppStage0CutBox9 mmmm_node_rmmpppStage0CutData10 = some mmmm_node_rmmpppStage0CutBox10 := by
  decide +kernel

def mmmm_node_rmmpppStage0CutData11 : List Cut := (mmmm_node_rmmpppStage0.coordinate.updates.drop 50).take 5
def mmmm_node_rmmpppStage0CutBox11 : Box := [((mkRat (408507) 1000000), (mkRat (215417) 250000)), ((mkRat (41873) 100000), (mkRat (914653) 1000000)), ((mkRat (101537) 1000000), (mkRat (44407) 200000)), ((mkRat (10793) 100000), (mkRat (22757) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (270749) 1000000), (mkRat (139269) 250000)), ((mkRat (82607) 250000), (mkRat (609511) 1000000)), ((mkRat (22009) 25000), 1), ((mkRat (439751) 500000), 1), ((mkRat (95479) 125000), (mkRat (89649) 100000)), ((mkRat (647619) 1000000), (mkRat (822223) 1000000)), ((mkRat (391417) 1000000), (mkRat (280657) 500000)), ((mkRat (323809) 500000), (mkRat (818153) 1000000))]
theorem mmmm_node_rmmpppStage0Cut11_checked : fastRefineBox (mmmm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppStage0CutBox10 mmmm_node_rmmpppStage0CutData11 = some mmmm_node_rmmpppStage0CutBox11 := by
  decide +kernel

def mmmm_node_rmmpppStage0CutData12 : List Cut := (mmmm_node_rmmpppStage0.coordinate.updates.drop 55).take 5
def mmmm_node_rmmpppStage0CutBox12 : Box := [((mkRat (408507) 1000000), (mkRat (215417) 250000)), ((mkRat (41873) 100000), (mkRat (914653) 1000000)), ((mkRat (101537) 1000000), (mkRat (44407) 200000)), ((mkRat (10793) 100000), (mkRat (22757) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (54417) 200000), (mkRat (139269) 250000)), ((mkRat (82781) 250000), (mkRat (76127) 125000)), ((mkRat (22009) 25000), 1), ((mkRat (439751) 500000), 1), ((mkRat (763897) 1000000), (mkRat (89649) 100000)), ((mkRat (647619) 1000000), (mkRat (821419) 1000000)), ((mkRat (391417) 1000000), (mkRat (280657) 500000)), ((mkRat (323809) 500000), (mkRat (818153) 1000000))]
theorem mmmm_node_rmmpppStage0Cut12_checked : fastRefineBox (mmmm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppStage0CutBox11 mmmm_node_rmmpppStage0CutData12 = some mmmm_node_rmmpppStage0CutBox12 := by
  decide +kernel

def mmmm_node_rmmpppStage0CutData13 : List Cut := (mmmm_node_rmmpppStage0.coordinate.updates.drop 60).take 1
def mmmm_node_rmmpppStage0CutBox13 : Box := [((mkRat (408507) 1000000), (mkRat (430771) 500000)), ((mkRat (41873) 100000), (mkRat (914653) 1000000)), ((mkRat (101537) 1000000), (mkRat (44407) 200000)), ((mkRat (10793) 100000), (mkRat (22757) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (54417) 200000), (mkRat (139269) 250000)), ((mkRat (82781) 250000), (mkRat (76127) 125000)), ((mkRat (22009) 25000), 1), ((mkRat (439751) 500000), 1), ((mkRat (763897) 1000000), (mkRat (89649) 100000)), ((mkRat (647619) 1000000), (mkRat (821419) 1000000)), ((mkRat (391417) 1000000), (mkRat (280657) 500000)), ((mkRat (323809) 500000), (mkRat (818153) 1000000))]
theorem mmmm_node_rmmpppStage0Cut13_checked : fastRefineBox (mmmm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppStage0CutBox12 mmmm_node_rmmpppStage0CutData13 = some mmmm_node_rmmpppStage0CutBox13 := by
  decide +kernel

theorem mmmm_node_rmmpppStage0Cuts_checked :
    fastRefineBox (mmmm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppStage0Input mmmm_node_rmmpppStage0.coordinate.updates = some mmmm_node_rmmpppStage0.coordinate.final := by
  let chunks := mmmm_node_rmmpppStage0CutData1 ++ (mmmm_node_rmmpppStage0CutData2 ++ (mmmm_node_rmmpppStage0CutData3 ++ (mmmm_node_rmmpppStage0CutData4 ++ (mmmm_node_rmmpppStage0CutData5 ++ (mmmm_node_rmmpppStage0CutData6 ++ (mmmm_node_rmmpppStage0CutData7 ++ (mmmm_node_rmmpppStage0CutData8 ++ (mmmm_node_rmmpppStage0CutData9 ++ (mmmm_node_rmmpppStage0CutData10 ++ (mmmm_node_rmmpppStage0CutData11 ++ (mmmm_node_rmmpppStage0CutData12 ++ (mmmm_node_rmmpppStage0CutData13))))))))))))
  have hUpdates : chunks = mmmm_node_rmmpppStage0.coordinate.updates := by rfl
  have hFinal : mmmm_node_rmmpppStage0CutBox13 = mmmm_node_rmmpppStage0.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmmm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppStage0Input updates = some mmmm_node_rmmpppStage0.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmmm_node_rmmpppStage0.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppStage0Input chunks = some final)
      hFinal (fastRefineBox_compose mmmm_node_rmmpppStage0Cut1_checked (fastRefineBox_compose mmmm_node_rmmpppStage0Cut2_checked (fastRefineBox_compose mmmm_node_rmmpppStage0Cut3_checked (fastRefineBox_compose mmmm_node_rmmpppStage0Cut4_checked (fastRefineBox_compose mmmm_node_rmmpppStage0Cut5_checked (fastRefineBox_compose mmmm_node_rmmpppStage0Cut6_checked (fastRefineBox_compose mmmm_node_rmmpppStage0Cut7_checked (fastRefineBox_compose mmmm_node_rmmpppStage0Cut8_checked (fastRefineBox_compose mmmm_node_rmmpppStage0Cut9_checked (fastRefineBox_compose mmmm_node_rmmpppStage0Cut10_checked (fastRefineBox_compose mmmm_node_rmmpppStage0Cut11_checked (fastRefineBox_compose mmmm_node_rmmpppStage0Cut12_checked (mmmm_node_rmmpppStage0Cut13_checked))))))))))))))

theorem mmmm_node_rmmpppStage0Coordinate_checked :
    mmmm_node_rmmpppStage0.coordinate.check .mmmm mmmm_node_rmmpppStage0Input mmmm_node_rmmpppStage0Facts4 mmmm_node_rmmpppStage0Records = true := by
  exact CoordinateStage.check_of_parts mmmm_node_rmmpppStage0Factors_checked mmmm_node_rmmpppStage0Cuts_checked

theorem mmmm_node_rmmpppStage0_checked : mmmm_node_rmmpppStage0.check .mmmm mmmm_node_rmmpppStage0Input (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))) = true := by
  exact Stage.check_of_parts mmmm_node_rmmpppStage0Signs_checked mmmm_node_rmmpppStage0Area_checked (mmmm_node_rmmpppStage0Records_eq ▸ mmmm_node_rmmpppStage0Coordinate_checked)

def mmmm_node_rmmpppStage1Input : Box := [((mkRat (408507) 1000000), (mkRat (430771) 500000)), ((mkRat (41873) 100000), (mkRat (914653) 1000000)), ((mkRat (101537) 1000000), (mkRat (44407) 200000)), ((mkRat (10793) 100000), (mkRat (22757) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (54417) 200000), (mkRat (139269) 250000)), ((mkRat (82781) 250000), (mkRat (76127) 125000)), ((mkRat (22009) 25000), 1), ((mkRat (439751) 500000), 1), ((mkRat (763897) 1000000), (mkRat (89649) 100000)), ((mkRat (647619) 1000000), (mkRat (821419) 1000000)), ((mkRat (391417) 1000000), (mkRat (280657) 500000)), ((mkRat (323809) 500000), (mkRat (818153) 1000000))]

def mmmm_node_rmmpppStage1Facts0 : List SFact := (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm))))))

def mmmm_node_rmmpppStage1SignData1 : List SignStep := (mmmm_node_rmmpppStage1.signs.drop 0).take 8
def mmmm_node_rmmpppStage1Facts1 : List SFact := mmmm_node_rmmpppStage1SignData1.reverse.flatMap SignStep.facts ++ mmmm_node_rmmpppStage1Facts0
theorem mmmm_node_rmmpppStage1Signs1_checked :
    replaySigns .mmmm mmmm_node_rmmpppStage1Input mmmm_node_rmmpppStage1Facts0 mmmm_node_rmmpppStage1SignData1 = some mmmm_node_rmmpppStage1Facts1 := by
  decide +kernel

def mmmm_node_rmmpppStage1SignData2 : List SignStep := (mmmm_node_rmmpppStage1.signs.drop 8).take 8
def mmmm_node_rmmpppStage1Facts2 : List SFact := mmmm_node_rmmpppStage1SignData2.reverse.flatMap SignStep.facts ++ mmmm_node_rmmpppStage1Facts1
theorem mmmm_node_rmmpppStage1Signs2_checked :
    replaySigns .mmmm mmmm_node_rmmpppStage1Input mmmm_node_rmmpppStage1Facts1 mmmm_node_rmmpppStage1SignData2 = some mmmm_node_rmmpppStage1Facts2 := by
  decide +kernel

def mmmm_node_rmmpppStage1SignData3 : List SignStep := (mmmm_node_rmmpppStage1.signs.drop 16).take 8
def mmmm_node_rmmpppStage1Facts3 : List SFact := mmmm_node_rmmpppStage1SignData3.reverse.flatMap SignStep.facts ++ mmmm_node_rmmpppStage1Facts2
theorem mmmm_node_rmmpppStage1Signs3_checked :
    replaySigns .mmmm mmmm_node_rmmpppStage1Input mmmm_node_rmmpppStage1Facts2 mmmm_node_rmmpppStage1SignData3 = some mmmm_node_rmmpppStage1Facts3 := by
  decide +kernel

def mmmm_node_rmmpppStage1SignData4 : List SignStep := (mmmm_node_rmmpppStage1.signs.drop 24).take 4
def mmmm_node_rmmpppStage1Facts4 : List SFact := mmmm_node_rmmpppStage1SignData4.reverse.flatMap SignStep.facts ++ mmmm_node_rmmpppStage1Facts3
theorem mmmm_node_rmmpppStage1Signs4_checked :
    replaySigns .mmmm mmmm_node_rmmpppStage1Input mmmm_node_rmmpppStage1Facts3 mmmm_node_rmmpppStage1SignData4 = some mmmm_node_rmmpppStage1Facts4 := by
  decide +kernel

theorem mmmm_node_rmmpppStage1Signs_checked :
    replaySigns .mmmm mmmm_node_rmmpppStage1Input mmmm_node_rmmpppStage1Facts0 mmmm_node_rmmpppStage1.signs = some mmmm_node_rmmpppStage1Facts4 := by
  let chunks := mmmm_node_rmmpppStage1SignData1 ++ (mmmm_node_rmmpppStage1SignData2 ++ (mmmm_node_rmmpppStage1SignData3 ++ (mmmm_node_rmmpppStage1SignData4)))
  have hSteps : chunks = mmmm_node_rmmpppStage1.signs := by rfl
  exact Eq.subst (motive := fun steps => replaySigns .mmmm mmmm_node_rmmpppStage1Input mmmm_node_rmmpppStage1Facts0 steps = some mmmm_node_rmmpppStage1Facts4)
    hSteps (replaySigns_compose mmmm_node_rmmpppStage1Signs1_checked (replaySigns_compose mmmm_node_rmmpppStage1Signs2_checked (replaySigns_compose mmmm_node_rmmpppStage1Signs3_checked (mmmm_node_rmmpppStage1Signs4_checked))))

theorem mmmm_node_rmmpppStage1Seeds0_checked :
    (listSlice mmmm_node_rmmpppStage1.area.seeds (0,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpppStage1Input mmmm_node_rmmpppStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage1Seeds1_checked :
    (listSlice mmmm_node_rmmpppStage1.area.seeds (8,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpppStage1Input mmmm_node_rmmpppStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage1Seeds2_checked :
    (listSlice mmmm_node_rmmpppStage1.area.seeds (16,8)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpppStage1Input mmmm_node_rmmpppStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage1Seeds3_checked :
    (listSlice mmmm_node_rmmpppStage1.area.seeds (24,5)).all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpppStage1Input mmmm_node_rmmpppStage1Facts4 v kind) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage1Seeds_checked : mmmm_node_rmmpppStage1.area.seeds.all (fun (kind,v) => seedCheck .mmmm mmmm_node_rmmpppStage1Input mmmm_node_rmmpppStage1Facts4 v kind) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 8), (24, 5)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmpppStage1Seeds0_checked, mmmm_node_rmmpppStage1Seeds1_checked, mmmm_node_rmmpppStage1Seeds2_checked, mmmm_node_rmmpppStage1Seeds3_checked]

def mmmm_node_rmmpppStage1Records : Array Endpoint := #[⟨14, true, ((mkRat (93) 1000))⟩,
    ⟨23, true, ((mkRat (93) 1000))⟩,
    ⟨34, true, ((mkRat (18989429901) 20000000000))⟩,
    ⟨37, true, ((mkRat (657467) 1000000))⟩,
    ⟨48, true, ((mkRat (347) 500))⟩,
    ⟨67, true, ((mkRat (93) 1000))⟩,
    ⟨69, true, ((mkRat (93) 1000))⟩,
    ⟨78, true, ((mkRat (93) 1000))⟩,
    ⟨79, true, ((mkRat (279) 1000))⟩,
    ⟨89, true, ((mkRat (279) 1000))⟩,
    ⟨136, true, ((mkRat (93) 1000))⟩,
    ⟨237, true, ((mkRat (93) 1000))⟩,
    ⟨346, true, ((mkRat (93) 1000))⟩,
    ⟨347, true, ((mkRat (347) 500))⟩,
    ⟨349, true, ((mkRat (93) 1000))⟩,
    ⟨378, true, ((mkRat (93) 1000))⟩,
    ⟨468, true, ((mkRat (279) 1000))⟩,
    ⟨469, true, ((mkRat (93) 1000))⟩,
    ⟨489, true, ((mkRat (93) 1000))⟩,
    ⟨678, true, ((mkRat (93) 1000))⟩,
    ⟨689, true, ((mkRat (93) 1000))⟩,
    ⟨789, true, ((mkRat (93) 1000))⟩,
    ⟨34, false, ((mkRat (98904111159) 100000000000))⟩,
    ⟨37, false, ((mkRat (22765272167) 25000000000))⟩,
    ⟨39, false, ((mkRat (778409692071) 1000000000000))⟩,
    ⟨47, false, ((mkRat (45253767457) 50000000000))⟩,
    ⟨48, false, ((mkRat (82659248133) 100000000000))⟩,
    ⟨347, false, ((mkRat (80149188841) 100000000000))⟩,
    ⟨348, false, ((mkRat (54918523061) 100000000000))⟩,
    ⟨38, false, ((mkRat (724611) 1000000))⟩,
    ⟨49, false, ((mkRat (454593) 1000000))⟩,
    ⟨348, true, ((mkRat (336219) 1000000))⟩,
    ⟨49, true, ((mkRat (69577) 250000))⟩,
    ⟨389, true, ((mkRat (45189) 250000))⟩,
    ⟨679, true, ((mkRat (25059) 250000))⟩,
    ⟨478, true, ((mkRat (157799) 1000000))⟩,
    ⟨37, true, ((mkRat (184599) 250000))⟩,
    ⟨38, true, ((mkRat (229549) 500000))⟩,
    ⟨39, true, ((mkRat (293939) 500000))⟩,
    ⟨79, true, ((mkRat (71559) 250000))⟩,
    ⟨348, true, ((mkRat (91689) 250000))⟩,
    ⟨348, false, ((mkRat (135203) 250000))⟩,
    ⟨39, false, ((mkRat (77349) 100000))⟩,
    ⟨49, true, ((mkRat (282617) 1000000))⟩,
    ⟨79, false, ((mkRat (225413) 500000))⟩,
    ⟨479, true, ((mkRat (73239) 500000))⟩,
    ⟨36, true, ((mkRat (136797) 500000))⟩,
    ⟨369, true, ((mkRat (114841) 1000000))⟩,
    ⟨389, true, ((mkRat (100709) 500000))⟩,
    ⟨679, true, ((mkRat (25229) 250000))⟩,
    ⟨478, true, ((mkRat (159321) 1000000))⟩,
    ⟨79, true, ((mkRat (71729) 250000))⟩,
    ⟨348, true, ((mkRat (193709) 500000))⟩,
    ⟨467, true, ((mkRat (170197) 500000))⟩,
    ⟨46, true, ((mkRat (53531) 250000))⟩,
    ⟨68, true, ((mkRat (93313) 1000000))⟩,
    ⟨89, true, ((mkRat (279313) 1000000))⟩,
    ⟨389, true, ((mkRat (208243) 1000000))⟩,
    ⟨679, true, ((mkRat (5049) 50000))⟩,
    ⟨49, false, ((mkRat (11357) 25000))⟩,
    ⟨79, true, ((mkRat (14349) 50000))⟩,
    ⟨348, true, ((mkRat (394243) 1000000))⟩,
    ⟨389, true, ((mkRat (42087) 200000))⟩,
    ⟨679, true, ((mkRat (50493) 500000))⟩,
    ⟨39, true, ((mkRat (588191) 1000000))⟩,
    ⟨79, true, ((mkRat (143493) 500000))⟩,
    ⟨348, true, ((mkRat (79287) 200000))⟩,
    ⟨36, true, ((mkRat (136829) 500000))⟩,
    ⟨46, true, ((mkRat (214147) 1000000))⟩,
    ⟨68, true, ((mkRat (18663) 200000))⟩,
    ⟨389, true, ((mkRat (52783) 250000))⟩,
    ⟨679, true, ((mkRat (100987) 1000000))⟩,
    ⟨79, true, ((mkRat (286987) 1000000))⟩,
    ⟨89, true, ((mkRat (55863) 200000))⟩,
    ⟨348, true, ((mkRat (99283) 250000))⟩,
    ⟨49, false, ((mkRat (227139) 500000))⟩,
    ⟨389, true, ((mkRat (105677) 500000))⟩,
    ⟨39, true, ((mkRat (588193) 1000000))⟩,
    ⟨348, true, ((mkRat (198677) 500000))⟩,
    ⟨36, true, ((mkRat (273659) 1000000))⟩,
    ⟨46, true, ((mkRat (53537) 250000))⟩,
    ⟨389, true, ((mkRat (6607) 31250))⟩,
    ⟨348, true, ((mkRat (24839) 62500))⟩,
    ⟨389, true, ((mkRat (105723) 500000))⟩,
    ⟨348, true, ((mkRat (198723) 500000))⟩,
    ⟨389, true, ((mkRat (211453) 1000000))⟩,
    ⟨38, true, ((mkRat (20813) 40000))⟩,
    ⟨348, true, ((mkRat (397453) 1000000))⟩,
    ⟨368, true, ((mkRat (110247) 500000))⟩,
    ⟨367, true, ((mkRat (203247) 500000))⟩,
    ⟨389, true, ((mkRat (3304) 15625))⟩,
    ⟨348, true, ((mkRat (24841) 62500))⟩,
    ⟨379, true, ((mkRat (24841) 62500))⟩]
theorem mmmm_node_rmmpppStage1Records_eq : mmmm_node_rmmpppStage1Records = mmmm_node_rmmpppStage1.area.records := by
  apply Array.toList_inj.mp
  simp only [AreaStage.records, Array.toList_append, Array.toList_map]
  rfl

theorem mmmm_node_rmmpppStage1Area0_checked :
    mmmm_node_rmmpppStage1.area.checkSlice .mmmm mmmm_node_rmmpppStage1Input mmmm_node_rmmpppStage1Facts4 mmmm_node_rmmpppStage1Records (0,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage1Area1_checked :
    mmmm_node_rmmpppStage1.area.checkSlice .mmmm mmmm_node_rmmpppStage1Input mmmm_node_rmmpppStage1Facts4 mmmm_node_rmmpppStage1Records (12,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage1Area2_checked :
    mmmm_node_rmmpppStage1.area.checkSlice .mmmm mmmm_node_rmmpppStage1Input mmmm_node_rmmpppStage1Facts4 mmmm_node_rmmpppStage1Records (24,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage1Area3_checked :
    mmmm_node_rmmpppStage1.area.checkSlice .mmmm mmmm_node_rmmpppStage1Input mmmm_node_rmmpppStage1Facts4 mmmm_node_rmmpppStage1Records (36,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage1Area4_checked :
    mmmm_node_rmmpppStage1.area.checkSlice .mmmm mmmm_node_rmmpppStage1Input mmmm_node_rmmpppStage1Facts4 mmmm_node_rmmpppStage1Records (48,12) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage1Area5_checked :
    mmmm_node_rmmpppStage1.area.checkSlice .mmmm mmmm_node_rmmpppStage1Input mmmm_node_rmmpppStage1Facts4 mmmm_node_rmmpppStage1Records (60,4) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage1Area_checked :
    mmmm_node_rmmpppStage1.area.check .mmmm mmmm_node_rmmpppStage1Input mmmm_node_rmmpppStage1Facts4 = true := by
  apply AreaStage.check_of_slices mmmm_node_rmmpppStage1Records [(0, 12), (12, 12), (24, 12), (36, 12), (48, 12), (60, 4)] mmmm_node_rmmpppStage1Records_eq (by decide +kernel) mmmm_node_rmmpppStage1Seeds_checked
  simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmpppStage1Area0_checked, mmmm_node_rmmpppStage1Area1_checked, mmmm_node_rmmpppStage1Area2_checked, mmmm_node_rmmpppStage1Area3_checked, mmmm_node_rmmpppStage1Area4_checked, mmmm_node_rmmpppStage1Area5_checked]

theorem mmmm_node_rmmpppStage1Factors0_checked :
    (listSlice mmmm_node_rmmpppStage1.coordinate.factors (0,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmpppStage1Input mmmm_node_rmmpppStage1Facts4 mmmm_node_rmmpppStage1Records) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage1Factors1_checked :
    (listSlice mmmm_node_rmmpppStage1.coordinate.factors (8,8)).all (CoordinateFactor.check .mmmm mmmm_node_rmmpppStage1Input mmmm_node_rmmpppStage1Facts4 mmmm_node_rmmpppStage1Records) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage1Factors2_checked :
    (listSlice mmmm_node_rmmpppStage1.coordinate.factors (16,2)).all (CoordinateFactor.check .mmmm mmmm_node_rmmpppStage1Input mmmm_node_rmmpppStage1Facts4 mmmm_node_rmmpppStage1Records) = true := by
  decide +kernel

theorem mmmm_node_rmmpppStage1Factors_checked : mmmm_node_rmmpppStage1.coordinate.factors.all (CoordinateFactor.check .mmmm mmmm_node_rmmpppStage1Input mmmm_node_rmmpppStage1Facts4 mmmm_node_rmmpppStage1Records) = true := by
  apply list_all_of_slices [(0, 8), (8, 8), (16, 2)]
  · rfl
  · simp only [List.all_cons, List.all_nil, Bool.true_and, mmmm_node_rmmpppStage1Factors0_checked, mmmm_node_rmmpppStage1Factors1_checked, mmmm_node_rmmpppStage1Factors2_checked]

def mmmm_node_rmmpppStage1CutData1 : List Cut := (mmmm_node_rmmpppStage1.coordinate.updates.drop 0).take 5
def mmmm_node_rmmpppStage1CutBox1 : Box := [((mkRat (81733) 200000), (mkRat (430771) 500000)), ((mkRat (104713) 250000), (mkRat (228651) 250000)), ((mkRat (101677) 1000000), (mkRat (44407) 200000)), ((mkRat (21589) 200000), (mkRat (22757) 100000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (54417) 200000), (mkRat (139269) 250000)), ((mkRat (82781) 250000), (mkRat (76127) 125000)), ((mkRat (22009) 25000), 1), ((mkRat (439751) 500000), 1), ((mkRat (763897) 1000000), (mkRat (89649) 100000)), ((mkRat (647619) 1000000), (mkRat (821419) 1000000)), ((mkRat (391417) 1000000), (mkRat (280657) 500000)), ((mkRat (323809) 500000), (mkRat (818153) 1000000))]
theorem mmmm_node_rmmpppStage1Cut1_checked : fastRefineBox (mmmm_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppStage1Input mmmm_node_rmmpppStage1CutData1 = some mmmm_node_rmmpppStage1CutBox1 := by
  decide +kernel

def mmmm_node_rmmpppStage1CutData2 : List Cut := (mmmm_node_rmmpppStage1.coordinate.updates.drop 5).take 5
def mmmm_node_rmmpppStage1CutBox2 : Box := [((mkRat (81733) 200000), (mkRat (430771) 500000)), ((mkRat (104713) 250000), (mkRat (228651) 250000)), ((mkRat (101677) 1000000), (mkRat (111011) 500000)), ((mkRat (21589) 200000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (54417) 200000), (mkRat (547497) 1000000)), ((mkRat (82781) 250000), (mkRat (76127) 125000)), ((mkRat (176099) 200000), 1), ((mkRat (175931) 200000), 1), ((mkRat (763897) 1000000), (mkRat (89649) 100000)), ((mkRat (647619) 1000000), (mkRat (821419) 1000000)), ((mkRat (391417) 1000000), (mkRat (280657) 500000)), ((mkRat (323809) 500000), (mkRat (818153) 1000000))]
theorem mmmm_node_rmmpppStage1Cut2_checked : fastRefineBox (mmmm_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppStage1CutBox1 mmmm_node_rmmpppStage1CutData2 = some mmmm_node_rmmpppStage1CutBox2 := by
  decide +kernel

def mmmm_node_rmmpppStage1CutData3 : List Cut := (mmmm_node_rmmpppStage1.coordinate.updates.drop 10).take 5
def mmmm_node_rmmpppStage1CutBox3 : Box := [((mkRat (81733) 200000), (mkRat (430771) 500000)), ((mkRat (104713) 250000), (mkRat (228651) 250000)), ((mkRat (101677) 1000000), (mkRat (111011) 500000)), ((mkRat (21589) 200000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (54417) 200000), (mkRat (547497) 1000000)), ((mkRat (82781) 250000), (mkRat (76127) 125000)), ((mkRat (176099) 200000), 1), ((mkRat (175931) 200000), 1), ((mkRat (763897) 1000000), (mkRat (448237) 500000)), ((mkRat (651481) 1000000), (mkRat (821401) 1000000)), ((mkRat (392049) 1000000), (mkRat (278779) 500000)), ((mkRat (323809) 500000), (mkRat (818153) 1000000))]
theorem mmmm_node_rmmpppStage1Cut3_checked : fastRefineBox (mmmm_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppStage1CutBox2 mmmm_node_rmmpppStage1CutData3 = some mmmm_node_rmmpppStage1CutBox3 := by
  decide +kernel

def mmmm_node_rmmpppStage1CutData4 : List Cut := (mmmm_node_rmmpppStage1.coordinate.updates.drop 15).take 5
def mmmm_node_rmmpppStage1CutBox4 : Box := [((mkRat (81733) 200000), (mkRat (430771) 500000)), ((mkRat (104713) 250000), (mkRat (228651) 250000)), ((mkRat (101677) 1000000), (mkRat (111011) 500000)), ((mkRat (21589) 200000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (273071) 1000000), (mkRat (547497) 1000000)), ((mkRat (16617) 50000), (mkRat (76127) 125000)), ((mkRat (176099) 200000), 1), ((mkRat (175931) 200000), 1), ((mkRat (763897) 1000000), (mkRat (448237) 500000)), ((mkRat (651481) 1000000), (mkRat (410501) 500000)), ((mkRat (392049) 1000000), (mkRat (278779) 500000)), ((mkRat (651481) 1000000), (mkRat (817711) 1000000))]
theorem mmmm_node_rmmpppStage1Cut4_checked : fastRefineBox (mmmm_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppStage1CutBox3 mmmm_node_rmmpppStage1CutData4 = some mmmm_node_rmmpppStage1CutBox4 := by
  decide +kernel

def mmmm_node_rmmpppStage1CutData5 : List Cut := (mmmm_node_rmmpppStage1.coordinate.updates.drop 20).take 5
def mmmm_node_rmmpppStage1CutBox5 : Box := [((mkRat (81733) 200000), (mkRat (430691) 500000)), ((mkRat (418877) 1000000), (mkRat (228651) 250000)), ((mkRat (101677) 1000000), (mkRat (111011) 500000)), ((mkRat (21589) 200000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (273071) 1000000), (mkRat (547497) 1000000)), ((mkRat (333589) 1000000), (mkRat (608693) 1000000)), ((mkRat (176099) 200000), 1), ((mkRat (175931) 200000), 1), ((mkRat (191081) 250000), (mkRat (448237) 500000)), ((mkRat (651481) 1000000), (mkRat (410501) 500000)), ((mkRat (392049) 1000000), (mkRat (278779) 500000)), ((mkRat (651481) 1000000), (mkRat (817711) 1000000))]
theorem mmmm_node_rmmpppStage1Cut5_checked : fastRefineBox (mmmm_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppStage1CutBox4 mmmm_node_rmmpppStage1CutData5 = some mmmm_node_rmmpppStage1CutBox5 := by
  decide +kernel

def mmmm_node_rmmpppStage1CutData6 : List Cut := (mmmm_node_rmmpppStage1.coordinate.updates.drop 25).take 5
def mmmm_node_rmmpppStage1CutBox6 : Box := [((mkRat (408881) 1000000), (mkRat (430691) 500000)), ((mkRat (418877) 1000000), (mkRat (182913) 200000)), ((mkRat (101677) 1000000), (mkRat (222003) 1000000)), ((mkRat (53983) 500000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (273071) 1000000), (mkRat (547497) 1000000)), ((mkRat (333589) 1000000), (mkRat (608693) 1000000)), ((mkRat (220129) 250000), 1), ((mkRat (175931) 200000), 1), ((mkRat (191081) 250000), (mkRat (448237) 500000)), ((mkRat (651481) 1000000), (mkRat (410501) 500000)), ((mkRat (392049) 1000000), (mkRat (278779) 500000)), ((mkRat (651481) 1000000), (mkRat (817711) 1000000))]
theorem mmmm_node_rmmpppStage1Cut6_checked : fastRefineBox (mmmm_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppStage1CutBox5 mmmm_node_rmmpppStage1CutData6 = some mmmm_node_rmmpppStage1CutBox6 := by
  decide +kernel

def mmmm_node_rmmpppStage1CutData7 : List Cut := (mmmm_node_rmmpppStage1.coordinate.updates.drop 30).take 5
def mmmm_node_rmmpppStage1CutBox7 : Box := [((mkRat (408881) 1000000), (mkRat (430691) 500000)), ((mkRat (418877) 1000000), (mkRat (182913) 200000)), ((mkRat (101677) 1000000), (mkRat (222003) 1000000)), ((mkRat (53983) 500000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (273071) 1000000), (mkRat (547497) 1000000)), ((mkRat (333589) 1000000), (mkRat (608693) 1000000)), ((mkRat (220129) 250000), 1), ((mkRat (439837) 500000), 1), ((mkRat (191081) 250000), (mkRat (448237) 500000)), ((mkRat (325747) 500000), (mkRat (410501) 500000)), ((mkRat (78501) 200000), (mkRat (278779) 500000)), ((mkRat (325747) 500000), (mkRat (817463) 1000000))]
theorem mmmm_node_rmmpppStage1Cut7_checked : fastRefineBox (mmmm_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppStage1CutBox6 mmmm_node_rmmpppStage1CutData7 = some mmmm_node_rmmpppStage1CutBox7 := by
  decide +kernel

def mmmm_node_rmmpppStage1CutData8 : List Cut := (mmmm_node_rmmpppStage1.coordinate.updates.drop 35).take 5
def mmmm_node_rmmpppStage1CutBox8 : Box := [((mkRat (408881) 1000000), (mkRat (430691) 500000)), ((mkRat (418877) 1000000), (mkRat (182913) 200000)), ((mkRat (101677) 1000000), (mkRat (222003) 1000000)), ((mkRat (53983) 500000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (273939) 1000000), (mkRat (547497) 1000000)), ((mkRat (333687) 1000000), (mkRat (304227) 500000)), ((mkRat (220129) 250000), 1), ((mkRat (439837) 500000), 1), ((mkRat (764339) 1000000), (mkRat (448237) 500000)), ((mkRat (325747) 500000), (mkRat (820827) 1000000)), ((mkRat (78501) 200000), (mkRat (278779) 500000)), ((mkRat (325747) 500000), (mkRat (817463) 1000000))]
theorem mmmm_node_rmmpppStage1Cut8_checked : fastRefineBox (mmmm_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppStage1CutBox7 mmmm_node_rmmpppStage1CutData8 = some mmmm_node_rmmpppStage1CutBox8 := by
  decide +kernel

def mmmm_node_rmmpppStage1CutData9 : List Cut := (mmmm_node_rmmpppStage1.coordinate.updates.drop 40).take 5
def mmmm_node_rmmpppStage1CutBox9 : Box := [((mkRat (408881) 1000000), (mkRat (430691) 500000)), ((mkRat (418913) 1000000), (mkRat (182913) 200000)), ((mkRat (101687) 1000000), (mkRat (222003) 1000000)), ((mkRat (53983) 500000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (273939) 1000000), (mkRat (547497) 1000000)), ((mkRat (333687) 1000000), (mkRat (304227) 500000)), ((mkRat (220129) 250000), 1), ((mkRat (219921) 250000), 1), ((mkRat (764339) 1000000), (mkRat (448237) 500000)), ((mkRat (325747) 500000), (mkRat (820827) 1000000)), ((mkRat (196377) 500000), (mkRat (278779) 500000)), ((mkRat (325747) 500000), (mkRat (12771) 15625))]
theorem mmmm_node_rmmpppStage1Cut9_checked : fastRefineBox (mmmm_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppStage1CutBox8 mmmm_node_rmmpppStage1CutData9 = some mmmm_node_rmmpppStage1CutBox9 := by
  decide +kernel

def mmmm_node_rmmpppStage1CutData10 : List Cut := (mmmm_node_rmmpppStage1.coordinate.updates.drop 45).take 5
def mmmm_node_rmmpppStage1CutBox10 : Box := [((mkRat (408881) 1000000), (mkRat (107671) 125000)), ((mkRat (418913) 1000000), (mkRat (182913) 200000)), ((mkRat (101687) 1000000), (mkRat (222003) 1000000)), ((mkRat (53983) 500000), (mkRat (4549) 20000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (93) 1000), (mkRat (907) 1000)), ((mkRat (68567) 250000), (mkRat (547497) 1000000)), ((mkRat (333979) 1000000), (mkRat (15209) 25000)), ((mkRat (220129) 250000), 1), ((mkRat (219921) 250000), 1), ((mkRat (764339) 1000000), (mkRat (448237) 500000)), ((mkRat (325747) 500000), (mkRat (12824) 15625)), ((mkRat (196377) 500000), (mkRat (278779) 500000)), ((mkRat (325747) 500000), (mkRat (12771) 15625))]
theorem mmmm_node_rmmpppStage1Cut10_checked : fastRefineBox (mmmm_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppStage1CutBox9 mmmm_node_rmmpppStage1CutData10 = some mmmm_node_rmmpppStage1CutBox10 := by
  decide +kernel

theorem mmmm_node_rmmpppStage1Cuts_checked :
    fastRefineBox (mmmm_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppStage1Input mmmm_node_rmmpppStage1.coordinate.updates = some mmmm_node_rmmpppStage1.coordinate.final := by
  let chunks := mmmm_node_rmmpppStage1CutData1 ++ (mmmm_node_rmmpppStage1CutData2 ++ (mmmm_node_rmmpppStage1CutData3 ++ (mmmm_node_rmmpppStage1CutData4 ++ (mmmm_node_rmmpppStage1CutData5 ++ (mmmm_node_rmmpppStage1CutData6 ++ (mmmm_node_rmmpppStage1CutData7 ++ (mmmm_node_rmmpppStage1CutData8 ++ (mmmm_node_rmmpppStage1CutData9 ++ (mmmm_node_rmmpppStage1CutData10)))))))))
  have hUpdates : chunks = mmmm_node_rmmpppStage1.coordinate.updates := by rfl
  have hFinal : mmmm_node_rmmpppStage1CutBox10 = mmmm_node_rmmpppStage1.coordinate.final := by rfl
  exact Eq.subst (motive := fun updates => fastRefineBox (mmmm_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppStage1Input updates = some mmmm_node_rmmpppStage1.coordinate.final)
    hUpdates (Eq.subst (motive := fun final => fastRefineBox (mmmm_node_rmmpppStage1.coordinate.factors.map CoordinateFactor.polynomial) mmmm_node_rmmpppStage1Input chunks = some final)
      hFinal (fastRefineBox_compose mmmm_node_rmmpppStage1Cut1_checked (fastRefineBox_compose mmmm_node_rmmpppStage1Cut2_checked (fastRefineBox_compose mmmm_node_rmmpppStage1Cut3_checked (fastRefineBox_compose mmmm_node_rmmpppStage1Cut4_checked (fastRefineBox_compose mmmm_node_rmmpppStage1Cut5_checked (fastRefineBox_compose mmmm_node_rmmpppStage1Cut6_checked (fastRefineBox_compose mmmm_node_rmmpppStage1Cut7_checked (fastRefineBox_compose mmmm_node_rmmpppStage1Cut8_checked (fastRefineBox_compose mmmm_node_rmmpppStage1Cut9_checked (mmmm_node_rmmpppStage1Cut10_checked)))))))))))

theorem mmmm_node_rmmpppStage1Coordinate_checked :
    mmmm_node_rmmpppStage1.coordinate.check .mmmm mmmm_node_rmmpppStage1Input mmmm_node_rmmpppStage1Facts4 mmmm_node_rmmpppStage1Records = true := by
  exact CoordinateStage.check_of_parts mmmm_node_rmmpppStage1Factors_checked mmmm_node_rmmpppStage1Cuts_checked

theorem mmmm_node_rmmpppStage1_checked : mmmm_node_rmmpppStage1.check .mmmm mmmm_node_rmmpppStage1Input (Bracket.fact (1, 6, 7) true :: (Bracket.fact (1, 3, 6) true :: (Bracket.fact (0, 6, 9) true :: (Bracket.fact (0, 6, 8) false :: (Bracket.fact (0, 6, 7) false :: (initial .mmmm)))))) = true := by
  exact Stage.check_of_parts mmmm_node_rmmpppStage1Signs_checked mmmm_node_rmmpppStage1Area_checked (mmmm_node_rmmpppStage1Records_eq ▸ mmmm_node_rmmpppStage1Coordinate_checked)

end Heilbronn.Ten.OneCorner.TopTriple
